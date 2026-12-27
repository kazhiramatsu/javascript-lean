import Test262LexFacts
import Test262DecimalEquiv

set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Decimal.Tests
open Values

theorem different_spellings :
    ofParts false 11 (-1) = ofParts false 110 (-2) :=
  ofParts_congr false (by decide) (by decide) (by decide)

theorem decimal_rational :
    ofRatio true 675 100 = ofRatio true 27 4 :=
  ofRatio_congr true (by decide) (by decide) (by decide)

theorem negative_zero :
    ofRatio true 0 scale = some Number.negZero :=
  finite_roundtrip (x := Number.negZero) rfl

theorem dyadic_roundtrip (n : Number) (finite : n.isFinite = true) :
    ∃ s u, n.finiteUnits = some (s,u) ∧ ofRatio s u scale = some n := by
  have existsValue := (Number.finiteUnits_iff _).mpr finite
  cases read : n.finiteUnits with
  | none => rw [read] at existsValue; cases existsValue
  | some payload =>
    obtain ⟨s,u⟩ := payload
    exact ⟨s,u,rfl,finite_roundtrip read⟩

end JsProof.Test262.Decimal.Tests

#print axioms JsProof.Test262.Decimal.error_scale
#print axioms JsProof.Test262.Decimal.Nearest.scale_congr
#print axioms JsProof.Test262.Decimal.error_cross
#print axioms JsProof.Test262.Decimal.Nearest.equivalent
#print axioms JsProof.Test262.Decimal.Rounded.equivalent
#print axioms JsProof.Test262.Decimal.ofRatio_congr
#print axioms JsProof.Test262.Decimal.ofParts_congr
#print axioms JsProof.Test262.Decimal.Nearest.opposite
#print axioms JsProof.Test262.Decimal.Rounded.all_candidates
#print axioms JsProof.Test262.Decimal.rank_exact
#print axioms JsProof.Test262.Decimal.finite_roundtrip
#print axioms JsProof.Test262.Decimal.Tests.different_spellings
#print axioms JsProof.Test262.Decimal.Tests.decimal_rational
#print axioms JsProof.Test262.Decimal.Tests.negative_zero
#print axioms JsProof.Test262.Decimal.Tests.dyadic_roundtrip
