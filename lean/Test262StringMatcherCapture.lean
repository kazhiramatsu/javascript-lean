import ObjectStringDispatchReturn
import Test262StringFlags

/-! Install a recording user method by ordinary assignment on the
RegExp prototype. The original literal becomes its receiver. Keep the
actual argument object and all counter updates in the final heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringMatcher
open Objects
open Strings.Protocol (Input)
open StringScripts (State World proto)
open StringFlags (prototype initial getter)

def start : World :=
  {initial.heap with nodes := initial.heap.nodes ++ [proto 0,proto 0,{}]}

def result := Objects.Value.object 37
def closure := Objects.Value.object 38

theorem bindings :
    start.node 36 = some (proto 0) ∧ start.node 37 = some (proto 0) ∧
    start.node 38 = some {} ∧ result ≠ closure :=
  ⟨rfl,rfl,rfl,by decide⟩

def call (h : World) (f this : Objects.Value) (vs : List Objects.Value) :
    Option (Outcome State Objects.Value) :=
  if f = closure then some (.normal result,StringHook.save h this vs) else none

def ops (scope : StringFlags.Scope) : Strings.Protocol.Ops State :=
  let base := StringFlags.ops scope
  {base with strings.conversion := {base.strings.conversion with
    callable := fun h f => decide (f = closure) || StringFlags.callable h f
    call := call}}

structure Script where
  rx : StringFlags.Literal
  method : Strings.Protocol.Method
  subject : Values.Text
  extra : Values.Datum
  observations : StringHook.Observation
  deriving Repr, Lean.ToExpr

def Script.input (p : Script) (i : ObjectId) : Input :=
  ⟨p.method,.primitive (.text p.subject),.object i,.primitive p.extra⟩

def prepare (p : Script) : Option (ObjectId × StringFlags.Realm) := do
  let (.normal true,h) ← Objects.set (getter {}) start prototype
      (StringHook.property p.method) closure (.object prototype) 3 | none
  return StringFlags.create ⟨h,{}⟩ p.rx.codes

def Prepared (p : Script) (i : ObjectId) (r : StringFlags.Realm) :=
  ∃ h, Objects.Set (getter {}) start prototype (StringHook.property p.method)
      closure (.object prototype) 3 (.normal true,h) ∧
    StringFlags.Allocated ⟨h,{}⟩ p.rx i r

theorem prepared (ok : prepare p = some (i,r)) : Prepared p i r := by
  obtain ⟨_,installed,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next h =>
    have alloc := StringFlags.allocated ⟨h,{}⟩ p.rx
    rw [Option.some.inj rest] at alloc
    exact ⟨_,set_iff.mpr installed,alloc⟩
  next => cases rest

theorem capture {a : Input}
    (ran : Strings.Protocol.Executed ed (ops scope) a h (.normal (some v),t)) :
    v = result ∧ ∃ before u, Strings.Protocol.getV (ops scope) before a =
      some (.normal closure,u) ∧ StringHook.Captured u a.pattern a.actuals t := by
  obtain ⟨before,f,u,read,_,_,called⟩ := ran.returned
  change call u f a.pattern a.actuals = _ at called
  rw [call] at called
  split at called
  next eq =>
    subst f
    cases called
    exact ⟨rfl,before,u,read,StringHook.captured u a.pattern (StringHook.small a)⟩
  next => cases called

end JsProof.Test262.StringMatcher
