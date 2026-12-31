import Test262FunctionBodyConversionRead

/-! A failed SameValue check still yields the exact observed abrupt value, including its sign for either zero. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBodyConversion
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

theorem wrong {p} (bad : check p = false) :
    p.thrown ≠ p.expected ∧
    ∀ host t, let v := Scalar.literal p.thrown
              construct host t (builder p.form p.params v) = some (.thrown v,after t v) := by
  refine ⟨?_,fun host t => host_independent host t _ _ _⟩
  intro eq
  have yes : check p = true := (Harness.same_iff _ _).mpr eq
  rw [bad] at yes
  cases yes

end JsProof.Test262.FunctionBodyConversion
