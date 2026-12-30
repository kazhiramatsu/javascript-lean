import Test262Reflexivity
import Test262IntlNumeral

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlNumeral.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.Numeral

def check (base opt locale system : String) :=
  match input (ascii base) (some (ascii opt)) with
  | some q => verify (.resolutions .number [⟨q,some (ascii locale),ascii system⟩])
  | none => false

example : check "en-u-nu-deva" "invalid" "en-u-nu-deva" "deva" = true := by kernel_rfl
example : check "en-u-nu-deva" "invalid" "en" "latn" = false := by kernel_rfl
example : check "en-u-nu-deva" "hanidec" "en" "hanidec" = true := by kernel_rfl
example : check "en-u-nu-deva" "hanidec" "en-u-nu-hanidec" "hanidec" = false := by kernel_rfl
example : check "en-u-nu-deva" "deva" "en-u-nu-deva" "deva" = true := by kernel_rfl
example : check "en-u-nu-deva" "deva" "en" "deva" = false := by kernel_rfl
example : check "en-u-nu-invalid" "invalid2" "en" "latn" = true := by kernel_rfl
example : input (ascii "en-u-nu-arab") (some (ascii "ab")) = none := by kernel_rfl
example : input (ascii "en-xyz-arab") none = none := by kernel_rfl
example : input (ascii "en-u-nu-arab-nu-latn") none = none := by kernel_rfl
example : verify (.resolutions .locale []) = false := by kernel_rfl
example : verify (.included [⟨ascii "en-US",none,none⟩] 1) = true := by kernel_rfl
example : verify (.included [⟨ascii "en-US",none,some (ascii "latn")⟩] 1) = false := by kernel_rfl
example : verify (.included [] 2) = false := by kernel_rfl

def one (s : String) :=
  match lexAll s with
  | .ok ts => match Read.singleton ts with
    | some (q,[]) => verify (.included [q] 9)
    | _ => false
  | _ => false

example : one "['en-US-u-nu-arab']" = true := by kernel_rfl
example : one "['en-US-u-nu-arab','en']" = false := by kernel_rfl
example : one "['en-US']; let a = 1" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlNumeral.Checks.stable
#print axioms JsProof.Test262.IntlNumeral.Checks.option_iff
#print axioms JsProof.Test262.IntlNumeral.Checks.includes
#print axioms JsProof.Test262.IntlNumeral.passBoth
end JsProof.Test262.IntlNumeral.Checks
