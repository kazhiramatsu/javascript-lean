import ObjectProxyMutationProof
import Test262ProxyUpdateRun

/-!
Descriptor creation and observation across one or two Proxy layers.
Fields represent literal passive descriptor objects. The virtual
handler exposes an accessor descriptor without adding a key to the
ordinary target. Its delete trap can invalidate that shared binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyInspect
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
open ProxyUpdate (StoreM Memory)
open Objects.Properties (Fields)

inductive Model where
  | plain
  | nullProto (getterValue : Nat)
  | forward
  | count (test : Key)
  | virtual (reportKey deleteKey : Key) (enumerable configurable : Bool)
  | number (k : Key) (n : Nat)
  | string (s : Text)
  | array (items : List Nat)
  | function (named : Bool)
  | regex
  deriving Lean.ToExpr, Repr

def Model.object : Model → Object
  | .plain | .forward | .count .. | .virtual .. => ProxyForward.plain
  | .nullProto _ => {}
  | .number k n => ProxyForward.plain.put k (.fresh (num n))
  | .string s => box s
  | .array ns => (ProxyUpdate.Model.array ns).object
  | .function named => fn functionProto (if named then "func" else "") 0
    [hidden "prototype" (.object otherId) true false]
  | .regex => regexp

def Model.report : Model → Option Descriptor
  | .virtual _ _ e c => some (.accessor (some getterId) (some setterId) e c)
  | _ => none

inductive Expect where
  | standard
  | throws
  | reflect (value : Bool)
  deriving Lean.ToExpr, Repr

inductive Probe where
  | literal (fields : Fields)
  | missing
  | binding
  deriving Lean.ToExpr, Repr

inductive Action where
  | define (proxy : Bool) (k : Key) (fields : Fields) (how : Expect)
  | observe (k : Key)
  | verify (proxy : Bool) (k : Key) (expected : Probe)
  | read (k : Key) (v : V)
  | equalTo (proxy : Bool) (k : Key) (v : V)
  | notWritable (k : Key)
  | array (expected : List V)
  | prevent
  | calls (count : Nat)
  deriving Lean.ToExpr, Repr

structure Section where
  model : Model
  entry : Entry
  actions : List Action
  nested : Bool := true
  deriving Lean.ToExpr, Repr

abbrev Program := List Section

def Section.inner (s : Section) : Entry :=
  match s.model with
  | .count _ | .forward => .trap "defineProperty"
  | .virtual .. => .trap "getOwnPropertyDescriptor"
  | _ => if s.nested then .absent else s.entry

def Section.outer (s : Section) := if s.nested then s.entry else Entry.absent

def Section.exposed (s : Section) := if s.nested then outerId else innerId

def Section.holder (s : Section) (proxy : Bool) :=
  if proxy then s.exposed else targetId

def Section.initial (s : Section) : StoreM :=
  let h := ProxyForward.initial ({} : Memory) s.model.object s.inner s.outer plain
    (match s.model with | .virtual .. => fn functionProto "deleteProperty" 2 | _ => plain) plain extras
  match s.model with
  | .virtual .. =>
    let handler := (ProxyForward.handler s.inner).put (key "deleteProperty") (.fresh (.object otherId))
    {(h.setNode handlerId handler) with extra.seen := .object contextId}
  | _ => h

def Expect.status : Expect → Bool
  | .standard => true
  | .throws => false
  | .reflect b => b

def current (m : Model) (h : StoreM) :=
  if h.extra.seen = .object contextId then m.report else none

def access (m : Model) : Calls Memory := fun f _ args h =>
  if f = getterId ∧ args = [] then
    match m with
    | .nullProto n => (.normal (num n),h)
    | _ => (.normal .undef,h)
  else (.typeError,h)

def report (m : Model) (h : StoreM) (f owner target : ObjectId) (k : Key) :
    Option (Outcome Memory (Option Descriptor)) := do
  let .virtual test _ _ _ := m | none
  guard (f = trapId ∧ owner = handlerId ∧ target = targetId)
  return (.normal (if k = test then current m h else none),h)

def delivered (test : Key) (k : V) (h : StoreM) :=
  if Properties.same k (Presence.keyValue test) then {h with extra.seen := Objects.Value.undef} else h

def trap (m : Model) (h : StoreM) (f : ObjectId) (self : V) (args : List V) :
    Option (Outcome Memory V) := do
  let .virtual _ test _ _ := m | none
  let [target,k] := args | none
  guard (f = otherId ∧ self = .object handlerId ∧ target = .object targetId)
  return (.normal (flag true),delivered test k h)

def direct (m : Model) (h : StoreM) (i : ObjectId) (k : Key) (d : Fields) :=
  match m with
  | .array _ => if i = targetId then ProxyUpdate.defineArray h i k d else Integrity.ordinary.define h i k d
  | _ => Integrity.ordinary.define h i k d

def edit (m : Model) (h : StoreM) (f owner target : ObjectId) (k : Key) (d : Fields) :
    Option (Outcome Memory Bool) := do
  guard (f = trapId ∧ owner = handlerId ∧ target = targetId)
  match m with
  | .forward =>
    let (.normal success,t) ← Integrity.ordinary.define h target k d | none
    if success then return (.normal (Objects.Properties.truthy (.object target)),t)
    return (.typeError,t)
  | .count test =>
    return (.normal (decide (k = test)),{h with extra.calls := h.extra.calls + 1})
  | _ => none

def method : Method → Lookup Memory
  | .define => ProxyForward.lookup "defineProperty"
  | op => ProxyUpdate.method op

def erase : Lookup Memory :=
  ordinaryLookup ProxyForward.inert (fun _ f => decide (f = otherId)) (key "deleteProperty")

def ops (m : Model) : Mutations.API Memory :=
  ⟨links,method,erase,access m,trap m,report m,edit m,direct m⟩

theorem clears (k : Key) (h : StoreM) :
    delivered k (Presence.keyValue k) h = {h with extra.seen := .undef} := by
  rw [delivered,(Properties.same_iff _ _).mpr rfl]
  rfl

end JsProof.Test262.ProxyInspect
