import Test262ProxyUpdateRun

/-!
Deletion on a direct proxy or through a second handler. Only the
selected deleteProperty trap runs user code. Its return value depends
on the requested key and the counter advances before validation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyRemove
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

inductive Model where
  | number (n : Nat)
  | ordinary
  | function
  | regex
  | string (s : Text)
  | array (items : List Nat)
  | counted (test : Key)
  deriving Lean.ToExpr, Repr

def Model.object : Model → Object
  | .number n => (ProxyUpdate.Model.number n).object
  | .ordinary => plain.put (key "foo") (.accessor (some getterId) none true true)
  | .function => ProxyUpdate.Model.function.object
  | .regex => regexp
  | .string s => box s
  | .array ns => (ProxyUpdate.Model.array ns).object
  | .counted _ => plain

inductive Expect where
  | operator (result : Bool)
  | reflect (result : Bool)
  | strictError
  deriving Lean.ToExpr, Repr

inductive Action where
  | delete (k : Key) (want : Expect)
  | define (k : Key) (fields : Properties.Fields)
  | own (k : Key) (expected : Bool)
  | length (size : Nat)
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
  | .counted _ => .trap "deleteProperty"
  | _ => if s.nested then .absent else s.entry

def Section.outer (s : Section) := if s.nested then s.entry else Entry.absent

def Section.exposed (s : Section) := if s.nested then outerId else innerId

def Section.initial (s : Section) : StoreM :=
  ProxyForward.initial {} s.model.object s.inner s.outer plain plain plain extras

def trap (m : Model) (h : StoreM) (f : ObjectId) (self : V) (args : List V) :
    Option (Outcome Memory V) := do
  let .counted test := m | none
  let [target,k] := args | none
  guard (f = trapId ∧ self = .object handlerId ∧ target = .object targetId)
  return (.normal (flag (Properties.same k (Presence.keyValue test))),{h with extra.calls := h.extra.calls + 1})

def ops (m : Model) : Mutations.API Memory :=
  {ProxyUpdate.ops .pair links with call := trap m}

def remove (s : Section) (k : Key) (h : StoreM) : Option (Outcome Memory Bool) :=
  Mutations.remove (ops s.model) 3 k h s.exposed

def Removed (s : Section) (k : Key) (h : StoreM) (out : Outcome Memory Bool) : Prop :=
  Dispatched links (ops s.model).erase (fun u i => Deletion.remove u i k)
    (Mutations.removeTrap (ops s.model) k) 3 h s.exposed out

theorem remove_iff {s k h out} :
    remove s k h = some out ↔ Removed s k h out := through_iff

theorem fallback {s : Section} {k h t u out} (pair : s.nested = true)
    (first : (ops s.model).erase h outerOwner = some (.normal none,t))
    (second : (ops s.model).erase t handlerId = some (.normal none,u)) :
    remove s k h = some out ↔ Deletion.Removed u targetId k out := by
  rw [remove,Section.exposed,pair]
  change Mutations.remove (ops s.model) 3 k h outerId = some out ↔ _
  rw [Mutations.remove_forwards (target := innerId) (owner := outerOwner) rfl first,
    Mutations.remove_forwards (target := targetId) (owner := handlerId) rfl second]
  exact Mutations.removed_iff rfl

end JsProof.Test262.ProxyRemove
