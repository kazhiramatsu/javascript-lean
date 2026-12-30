import Test262StringMethodArityRealm

/-! Read the arity through the same method reference as the one
found by inherited lookup. The numeric expectation is compared
with the standard row after resolving the property spelling. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.StringMethodArity
open Objects
open Values (Datum Text)
open JsProof.Test262.Properties (Method)
open PrimitiveHome (key)
open MethodFacts (fn functionBase desc value lengthKey)

def entry (m : StringCalls.Method) : Method :=
  ⟨["String","prototype"],m.name,m.name,m.arity⟩

structure Program where
  input : Text
  method : StringCalls.Method
  expected : Nat
  deriving Lean.ToExpr

def check (p : Program) : Bool :=
  match Assign.wrapper origin (.primitive (.text p.input)) with
  | none => false
  | some _ =>
    let m := entry p.method
    decide (StringIndex.own p.input (StringIndex.base (some 3) p.input) (key m.key) = none) &&
      decide (m.length = p.expected)

def Verified (p : Program) :=
  let m := entry p.method
  m ∈ Properties.standard "String" ∧ m.length = p.expected ∧ ∃ o,
    Assign.wrapper origin (.primitive (.text p.input)) = some o ∧
    (∀ k, o.own k = StringIndex.own p.input (StringIndex.base (some 3) p.input) k) ∧
    ∀ call : Calls Unit,
      Get call (realm m o) 6 (key m.key) (.primitive (.text p.input)) 2
        (.normal (.object 2),realm m o) ∧
      Get call (realm m o) 2 lengthKey (.object 2) 1
        (.normal (.primitive (.number (.ofNat p.expected))),realm m o)

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next => cases ok
  next o build =>
    change (_ && _) = true at ok
    rw [Bool.and_eq_true] at ok
    have eq : (entry p.method).length = p.expected := of_decide_eq_true ok.2
    refine ⟨StringCalls.specified _,eq,o,build,StringIndex.wrapper build,fun call =>
      ⟨inherited _ build (of_decide_eq_true ok.1) call,?_⟩⟩
    rw [← eq]
    exact arity _ _ call

end JsProof.Test262.StringMethodArity
