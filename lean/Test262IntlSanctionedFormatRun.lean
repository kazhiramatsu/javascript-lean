import Test262IntlSanctionedFormatRead
import Test262NumberTextWitness
import Test262IntlDisplayRealm
import ObjectIntlSanctionedFormatLocale

/-!
Both invocations use the primitive receiver decoded from the same literal. The locale precondition is explicit for the entire product.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSanctionedFormat
open Values Objects


open Intl.SanctionedFormat
open Intl.Options (ascii)
open Intl.Sanctioned (Covered)
open Values (Number)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 800000

def numberValue := Number.ofNat 123

structure Input : Prop where
  decoded : NumericText.toNumber (ascii "123") = some numberValue
  nonzero : numberValue ≠ .negZero
  exact : NumberText.spelling numberValue = spelling

theorem input : Input := by
  have ok : NumberText.Witness.accepts numberValue spelling = true := by kernel_rfl
  exact ⟨by kernel_rfl,by decide,(NumberText.render_iff.mp (NumberText.Witness.rendered ok)).1⟩

def verify (_p : Program) := IntlDisplay.available .number

structure Passed (_p : Program) : Prop where
  initialized : IntlDisplay.Instance .number
  receiver : Input
  result : ∀ d : Data, Available d → Covered (Formatted d)

theorem verified {p : Program} (ok : verify p = true) : Passed p :=
  ⟨IntlDisplay.instanceOf ok,input,fun _ profile => Intl.SanctionedFormat.all profile⟩

end JsProof.Test262.IntlSanctionedFormat
