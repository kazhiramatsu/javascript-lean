import Test262ProxyUpdateRealm

/-!
A partial implementation of the three receiver methods and Set. Both
reflection callbacks receive the real target. They record the property
key before forwarding with the original descriptor fields. The trace
is reversed once per comparison. A new child is allocated before the
lookup so its identity can be retained by the setter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyUpdate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open ProxyForward (trapId)
open ProxyQuery (getterId setterId regexp box extras sibling)
open Proxies.Forward

def method : Method → Lookup Memory
  | .own => ProxyForward.lookup "getOwnPropertyDescriptor"
  | .define => ordinaryLookup ProxyForward.inert (fun _ f => decide (f = setterId))
      (key "defineProperty")
  | .write => ProxyForward.lookup "set"
  | _ => fun _ _ => none

def report (m : Model) (h : StoreM) (f owner target : ObjectId) (k : Key) :
    Option (Outcome Memory (Option Descriptor)) := do
  let .log .. := m | none
  guard (f = trapId ∧ owner = handlerId ∧ target = targetId)
  Integrity.ordinary.own {h with extra.own := k :: h.extra.own} target k

def edit (m : Model) (h : StoreM) (f owner target : ObjectId) (k : Key) (d : Properties.Fields) :
    Option (Outcome Memory Bool) := do
  let .log .. := m | none
  guard (f = setterId ∧ owner = handlerId ∧ target = targetId)
  Integrity.ordinary.define {h with extra.defined := k :: h.extra.defined} target k d

def trap (m : Model) (h : StoreM) (f : ObjectId) (self : V) (args : List V) :
    Option (Outcome Memory V) := do
  let .count test := m | none
  let [target,k,_,_] := args | none
  guard (f = trapId ∧ self = .object handlerId ∧ target = .object targetId)
  return (.normal (flag (Properties.same k (Presence.keyValue test))),{h with extra.calls := h.extra.calls + 1})

def ops (m : Model) (path : Links Memory) : Mutations.API Memory :=
  ⟨path,method,ProxyForward.lookup "deleteProperty",setter m,trap m,report m,edit m,direct m⟩

structure View where
  api : Mutations.API Memory
  base : ObjectId
  self : ObjectId
  h : StoreM

def descendant (m : Model) (path : Links Memory) (h : StoreM) (base : ObjectId) : View :=
  let (i,t) := Forward.child h base
  ⟨ops m path,base,i,{t with extra.child := some i}⟩

def view (s : Section) (h : StoreM) : Origin → View
  | .direct => ⟨ops s.model links,s.exposed,s.exposed,h⟩
  | .child => descendant s.model links h s.exposed
  | .siblingChild => descendant s.model sibling h outerId

def write (w : View) (k : Key) (v : V) :=
  Mutations.write w.api 3 3 w.self k v w.h w.base

def Observation.status : Observation → Bool
  | .normal => true
  | .strictError => false
  | .reflect b => b

def assign (w : View) (k : Key) (v : V) (want : Observation) : Option StoreM :=
  match write w k v with
  | some (.normal b,t) => if b = want.status then some t else none
  | _ => none

def Assigned (w : View) (k : Key) (v : V) (want : Observation) (t : StoreM) : Prop :=
  Mutations.Written w.api 3 3 w.self k v w.h w.base (.normal want.status,t) ∧
    match want with
    | .normal => strictResult v (.normal want.status,t) = (.normal v,t)
    | .strictError => strictResult v (.normal want.status,t) = (.typeError,t)
    | .reflect ok => want.status = ok

theorem assigned {w k v want t} (ok : assign w k v want = some t) :
    Assigned w k v want t := by
  rw [assign] at ok
  split at ok
  next b u run =>
    split at ok
    next eq =>
      subst b
      cases ok
      refine ⟨Mutations.write_iff.mp run,?_⟩
      cases want <;> rfl
    · cases ok
  · cases ok

end JsProof.Test262.ProxyUpdate
