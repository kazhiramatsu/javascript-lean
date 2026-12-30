import Test262Reflexivity
import Test262IntlDurationPrecision

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDurationPrecision.Checks
open Objects Values

open Intl.Options (ascii)
open Intl.Duration.Render

example : clock unrounded = ascii "0:00:10000000.000000001" := by kernel_rfl
example : clock adjacent = ascii "0:00:10000000.000000002" := by kernel_rfl
example : clock unrounded ≠ clock adjacent := by decide +kernel
example : NumberText.render rounded = some adjacent := nearest
example : RoundMV.convert ⟨false,10000000000000001,-9⟩ 10000000000000001 = some rounded :=
  RoundMV.convert_iff.mpr bridge.1.2.1
example : Helper.parsed unrounded ≠ Helper.parsed adjacent := by
  rw [operand.2.2.2.1,operand.2.2.2.2,operand.2.1];decide

#print axioms JsProof.Test262.IntlDurationPrecision.contrast
#print axioms JsProof.Test262.IntlDurationPrecision.public_helper
end JsProof.Test262.IntlDurationPrecision.Checks
