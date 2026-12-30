import Test262IntlLocaleRangeNumbers
import ObjectIntlWeekdayRead
import Test262IntlFirstDayScalar

/-!
Pre-certify the supported decimal spellings against the
NumberText and BigInt printers. The upper-case branch of the program
receives the unnormalized ToString result, including the conversion of
negative zero to "0".
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFirstDay
open Values Objects


set_option exponentiation.threshold 4096

open Intl.Options (ascii)
open IntlLocaleRange (codec)

def Input.raw : Input → Text
  | .text s => s
  | .number n | .big n => n.raw
  | .flag b => ascii (if b then "true" else "false")
  | .null => ascii "null"
  | .nan => ascii "NaN"
  | .infinity => ascii "Infinity"
  | .negativeZero => [48]

theorem Input.rendered (i : Input) : codec.render i.datum = some i.raw := by
  cases i with
  | number n => cases n <;> kernel_rfl
  | big n => cases n <;> kernel_rfl
  | flag b => cases b <;> rfl
  | text _ => rfl
  | _ => kernel_rfl

theorem Input.converted {i : Input} (ok : Strings.allowed i.raw = true) :
    Intl.Weekday.OptionRead codec i.datum i.raw := by
  refine Intl.Weekday.option_read ?_ ?_
  · cases i <;> intro h <;> cases h
  · rw [Strings.Codec.asText,i.rendered]
    dsimp only [Bind.bind, Option.bind]
    rw [ok]; rfl

end JsProof.Test262.IntlFirstDay
