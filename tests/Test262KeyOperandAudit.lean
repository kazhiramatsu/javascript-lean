import Test262Reflexivity
import Test262KeyOperand


namespace JsProof.Test262.Decimal.Options
#print axioms JsProof.Test262.Decimal.Options.significant
#print axioms JsProof.Test262.Decimal.Options.not_lower
#print axioms JsProof.Test262.Decimal.Options.unique
#print axioms JsProof.Test262.Decimal.Options.exact_coefficient
#print axioms JsProof.Test262.Decimal.Options.stable
#print axioms JsProof.Test262.Decimal.Options.Stable.deterministic
#print axioms JsProof.Test262.Decimal.Options.different
end JsProof.Test262.Decimal.Options


namespace JsProof.Test262.KeyOperand
#print axioms JsProof.Test262.KeyOperand.scanned
#print axioms JsProof.Test262.KeyOperand.invocation
#print axioms JsProof.Test262.KeyOperand.written
#print axioms JsProof.Test262.KeyOperand.constructed
#print axioms JsProof.Test262.KeyOperand.numeral
#print axioms JsProof.Test262.KeyOperand.access_iff
#print axioms JsProof.Test262.KeyOperand.execute_iff
#print axioms JsProof.Test262.KeyOperand.failed
#print axioms JsProof.Test262.KeyOperand.holds
#print axioms JsProof.Test262.KeyOperand.observed
#print axioms JsProof.Test262.KeyOperand.verified
#print axioms JsProof.Test262.KeyOperand.deterministic
#print axioms JsProof.Test262.KeyOperand.well_scoped
#print axioms JsProof.Test262.KeyOperand.pass
end JsProof.Test262.KeyOperand


namespace JsProof.Objects.Conversion.StringKey
#print axioms JsProof.Objects.Conversion.StringKey.run_iff
#print axioms JsProof.Objects.Conversion.StringKey.deterministic
#print axioms JsProof.Objects.Conversion.StringKey.symbol
#print axioms JsProof.Objects.Conversion.StringKey.type_error
#print axioms JsProof.Objects.Conversion.StringKey.thrown
end JsProof.Objects.Conversion.StringKey
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Decimal.Options

-- The twentieth position of 9007199254740993.00001 is 10^-4.
-- Truncation selects a tie, carrying first lies beyond that tie.
theorem ambiguous (n : Values.Number) :
    ¬ Stable false 900719925474099300001 5 n := by
  apply different (b := 1) (lo := .ofNat 9007199254740992) (hi := .ofNat 9007199254740994)
  · decide +kernel
  · kernel_rfl
  · kernel_rfl
  · decide +kernel

theorem stable_at_power :
    Stable false 100000000000000000001 1 (.ofNat 10000000000000000000) := by
  apply stable
  kernel_rfl

#print axioms JsProof.Test262.Decimal.Options.ambiguous
#print axioms JsProof.Test262.Decimal.Options.stable_at_power
end JsProof.Test262.Decimal.Options
