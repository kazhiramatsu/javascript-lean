import ObjectIntlRoundFormat
import Test262NumberTextWitness
import Test262Reflexivity

/-!
Only the two calibration arguments are binary64 Numbers. Check their literal encodings and shortest decimal spellings independently. Actual comparison rows pass the original string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDecimalRound
open Values Objects


open Intl.Round (sample)
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

def number (negative : Bool) : Number :=
  .signed negative ⟨0x3ff199999999999a,by decide⟩

theorem displayed (negative : Bool) :
    NumericText.toNumber (sample negative) = some (number negative) ∧
    NumberText.spelling (number negative) = sample negative := by
  have checked : NumberText.Witness.accepts (number negative) (sample negative) = true := by
    cases negative <;> kernel_rfl
  have result := NumberText.render_iff.mp (NumberText.Witness.rendered checked)
  exact ⟨result.2,result.1⟩

end JsProof.Test262.IntlDecimalRound
