import ObjectStringConversion
import Test262BigIntWidthInputs
import Test262Reflexivity
import Test262NumberSurfaceConstants

/-!
Decimal strings of the supported numerical options come from the
round-trip checked NumberText renderer and the exact BigInt decimal
printer. The two non-integer inputs have explicit representations.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleRange
open Values Objects


open BigIntWidth (decimal)
open NumberText (render)

def minimum : Number := .ofBits 1
def half : Number := .ofBits 0x3fe0000000000000
def ascii (s : String) := (bytes s).map Char.toNat

theorem minimum_text : render minimum = some (ascii "5e-324") := by kernel_rfl
theorem half_text : render half = some (ascii "0.5") := by kernel_rfl
theorem minimum_exact : minimum = NumberSurface.Constant.minimum.value := rfl
theorem half_exact : Decimal.ofParts false 5 (-1) = some half := by kernel_rfl

def codec : Strings.Codec := ⟨render,decimal,NumericText.toNumber⟩

theorem number_read {x s} (ok : codec.number x = some s) :
    s = NumberText.spelling x ∧ NumericText.toNumber s = some (NumberText.canonical x) :=
  ⟨(NumberText.render_iff.mp ok).1.symm,NumberText.roundtrip ok⟩

theorem big_read {x s} (ok : codec.big x = some s) :
    BigIntText.Literal s x := BigIntWidth.decimal_read ok

end JsProof.Test262.IntlLocaleRange
