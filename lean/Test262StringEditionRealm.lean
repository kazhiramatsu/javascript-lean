import ObjectStringDispatchLaws
import ObjectBoxingLaws
import ObjectDefineProperty
import Test262StringReplace

/-! Fresh-realm projection of the primitive-protocol tests. Allocate
the descriptor before its getter, then define the own symbol accessor
through ordinary ToPropertyDescriptor and Object.defineProperty.
The getter body ignores this, so it has the same observable effects in
both Script modes. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringEdition
open Objects
open Strings.Protocol (Hook Method Input)
open Values (Datum Text)
open StringScripts (State World proto wrapperPrototype)
open PrimitiveHome (key)

def identifierOf : Hook → Symbols.Constant
  | .matching => .matching
  | .matchAll => .matchAll
  | .replace => .replace
  | .search => .search
  | .split => .split

def symbol (hk : Hook) := (identifierOf hk).id

def methodName : Method → String
  | .matching => "match"
  | .matchAll => "matchAll"
  | .replace => "replace"
  | .replaceAll => "replaceAll"
  | .search => "search"
  | .split => "split"

def arity : Method → Nat
  | .matching | .matchAll | .search => 1
  | .replace | .replaceAll | .split => 2

def Listed (m : Method) :=
  Properties.Method.mk ["String","prototype"] (methodName m) (methodName m) (arity m) ∈
    Properties.standard "String"

theorem listed (m : Method) : Listed m := by
  cases m with
  | matching => exact StringPosition.listed 25 rfl
  | matchAll => exact StringPosition.listed 26 rfl
  | replace => exact StringPosition.listed 32 rfl
  | replaceAll => exact StringPosition.listed 33 rfl
  | search => exact StringPosition.listed 30 rfl
  | split => exact StringPosition.listed 35 rfl

inductive Family where
  | boolean | number | string | big
  deriving Repr, Lean.ToExpr, DecidableEq

def Family.proto : Family → ObjectId
  | .boolean => 7
  | .number => 10
  | .string => 13
  | .big => 16

def Family.accepts : Family → Datum → Bool
  | .boolean,.flag _ | .number,.number _ | .string,.text _ | .big,.big _ => true
  | _,_ => false

theorem family (ok : Family.accepts f d = true) :
    wrapperPrototype (.primitive d) = some f.proto ∧ Strings.nullish (.primitive d) = false := by
  cases f <;> cases d <;> first | exact ⟨rfl,rfl⟩ | cases ok

structure Setup where
  target : Family
  selector : Symbols.Constant
  message : Text
  deriving Repr, Lean.ToExpr

def Setup.property (p : Setup) := Key.symbol p.selector.id

def descriptorId : ObjectId := StringScripts.initial.nodes.length
def getterId : ObjectId := descriptorId + 1

def ready : World :=
  let (a,t) := StringScripts.initial.allocate (proto 0)
  let (g,u) := t.allocate {}
  u.setNode a (proto 0 [(key "get",.fresh (.object g))])

def error (message : Text) : Object :=
  proto 6 [(key "message",.fresh (.primitive (.text message)))]

def raise (message : Text) (h : World) : Outcome State Objects.Value :=
  let (i,t) := h.allocate (error message)
  (.throwValue (.object i),t)

def getter (message : Text) : Calls State := fun j _ args h =>
  if j = getterId ∧ args = [] then raise message h else (.typeError,h)

def hooks (p : Setup) : Objects.Properties.Hooks State :=
  ⟨getter p.message,fun _ j => decide (j = getterId)⟩

def install (p : Setup) :=
  Objects.Properties.defineProperty .object (hooks p) ready 3 (.object p.target.proto)
    p.property (.object descriptorId)

def Installed (p : Setup) (h : World) : Prop :=
  ∃ d t before after,
    Objects.Properties.toDescriptor (hooks p) ready 3 (.object descriptorId) = some (.normal d,t) ∧
    d.valid = true ∧ t.node p.target.proto = some before ∧
    Objects.Properties.Applied before p.property d after ∧ h.node p.target.proto = some after ∧
    h = t.setNode p.target.proto after ∧ after.prototype = before.prototype ∧
    ∀ k, k ≠ p.property → after.own k = before.own k

theorem installed (ok : install p = some (.normal (.object p.target.proto),h)) :
    Installed p h := by
  obtain ⟨d,t,before,after,desc,valid,hit,applied,node,eq⟩ :=
    Objects.Properties.successful_definition (hooks:=hooks p) (h:=ready)
      (fuel:=3) (v:=.object descriptorId) (k:=p.property) ok
  exact ⟨d,t,before,after,desc,valid,hit,applied,node,eq,applied.frame.1,applied.frame.2.2⟩

def accessor := Descriptor.accessor (some getterId) none false false

def Own (p : Setup) (h : World) :=
  ∃ o, h.node p.target.proto = some o ∧ o.own p.property = some accessor

def prepare (p : Setup) : Option World := do
  let (.normal (.object i),h) ← install p | none
  let o ← h.node i
  if i = p.target.proto ∧ o.own p.property = some accessor then return h else none

theorem prepared (yes : prepare p = some h) : Installed p h ∧ Own p h := by
  obtain ⟨⟨c,t⟩,step,rest⟩ := Assign.bind_some_iff.mp yes
  cases c with
  | normal v =>
    cases v with
    | object i =>
      obtain ⟨o,node,done⟩ := Assign.bind_some_iff.mp rest
      split at done
      next eq =>
        cases done
        obtain ⟨rfl,found⟩ := eq
        exact ⟨installed step,o,node,found⟩
      next => cases done
    | _ => cases rest
  | _ => cases rest

end JsProof.Test262.StringEdition
