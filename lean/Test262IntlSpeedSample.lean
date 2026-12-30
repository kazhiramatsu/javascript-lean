import Test262IntlPlainNumberInput
import ObjectIntlSpeedInput

/-!
The actual numeric literal and unary operator are evaluated in
binary64 before the exact decimal input to NumberFormat is recovered.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSpeed
open Values Objects


open Intl.Speed
open IntlPlainNumber (Literal FromLiteral literal converted)
set_option exponentiation.threshold 4096

def source (x : Sample) : IntlPlainNumber.Literal := ⟨x.sign,x.text⟩

theorem input (x : Sample) : FromLiteral (source x) x.decimal ∧ Rounded x := by
  refine ⟨converted ?_,rounded x⟩
  cases x <;> kernel_rfl

theorem signed_zero : (source .minusZero).signed .posZero = .negZero ∧
    Sample.zero.decimal.negative = false ∧ Sample.minusZero.decimal.negative = true :=
  ⟨rfl,rfl,rfl⟩
end JsProof.Test262.IntlSpeed
