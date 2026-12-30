import Test262NumberTextWitness
import Test262RoundMV
import Test262Reflexivity
import ObjectIntlOptions

/-!
Counterfactual conversion through a binary64 temporary. The exact input and a neighboring decimal both convert to the same bits. The repository's nearest shortest spelling chooses the latter. ECMA-402 does not specify this temporary for seconds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationPrecision
open Values Objects


open Intl.Options (ascii)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000

def rounded : Number := Number.ofBits 0x416312d000000001
def unrounded : Text := ascii "10000000.000000001"
def adjacent : Text := ascii "10000000.000000002"

theorem bridge :
    RoundMV.Stable ⟨false,10000000000000001,-9⟩ rounded ∧
    RoundMV.Stable ⟨false,10000000000000002,-9⟩ rounded := by
  constructor <;> apply RoundMV.evaluate_iff.mp <;> kernel_rfl

theorem oneUlp : rounded.finiteUnits = some (false,(10000000*2^29+1)*2^(1074-29)) := by
  kernel_rfl

theorem nearest : NumberText.render rounded = some adjacent := by
  apply NumberText.Witness.rendered
  kernel_rfl

theorem distinct : unrounded ≠ adjacent := by decide +kernel
end JsProof.Test262.IntlDurationPrecision
