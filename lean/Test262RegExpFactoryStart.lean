import Test262RegExpBirthFlags
import Test262RegExpFunctionBind

/-! A single nullary function returns a literal. The function,
array and counter live in distinct global Script bindings. Both
var declarations are instantiated before the first invocation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFactory
open Objects
open StringFlags (Realm)
open StringScripts (getter)
open RegExpIterator (globalId)
open RegExpFunction (prepared fn functionNode linked)
open PrimitiveHome (key)
open RegExpModifier (Source)

structure Program where
  name : String
  body : Source
  sameCall : Bool
  array : String
  counter : String
  count : Nat
  rhs : Source
  left : Nat
  right : Nat
  sameSlot : Bool
  deriving Lean.ToExpr

def start (p : Program) : Option Realm := do
  let t ← GlobalVar.bindFunction globalId prepared (key p.name) fn
  let u ← GlobalVar.introduce globalId t (key p.array)
  let h ← GlobalVar.introduce globalId u (key p.counter)
  return ⟨h,{}⟩

def Ready (p : Program) (r : Realm) :=
  prepared.node fn = some functionNode ∧ r.scope = {} ∧
  ∃ t u, GlobalVar.FunctionBound globalId getter prepared (key p.name) fn t ∧
    (∀ strict, GlobalVar.Introduced globalId strict t (key p.array) u) ∧
    ∀ strict, GlobalVar.Introduced globalId strict u (key p.counter) r.heap

theorem ready (ok : start p = some r) : Ready p r := by
  obtain ⟨t,f,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,a,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨h,i,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨linked.2.2.1,rfl,t,u,GlobalVar.functionBound getter f,GlobalVar.introduced a,
    GlobalVar.introduced i⟩

end JsProof.Test262.RegExpFactory
