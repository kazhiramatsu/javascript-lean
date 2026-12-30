import Test262IntlLocaleDirection

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.IntlLocaleDirection.Tests
open Objects
open Intl.LocaleDirection (Data Tag direction)

example : verify false .metadata = false := by kernel_rfl
example : verify true .present = false := by kernel_rfl
example (d : Data) : direction d (literal "en" (some "Arab")) = d.rtl "Arab" := rfl
example (d : Data) : direction d (literal "ar" (some "Latn")) = d.rtl "Latn" := rfl
example : (literal "xyz" (some "bad!!")).accepted = false := by kernel_rfl
example : direction sample (literal "en" (some "Brai")) = none := rfl
example : direction sample (literal "qfz") = none := rfl
example : (Program.missing.rows.flatMap fun r => r.assertions sample false).length = 9 := by kernel_rfl
example : failed [true,false,true,false] = some 1 := rfl
example : failed [] = none := rfl
example : parse [⟨.word "const",false⟩] = none := by kernel_rfl
example : (lexAll "`${language.toString()}-${script}`").toOption = none := by kernel_rfl
example : Passed false .present := verified (by kernel_rfl)
example : Passed false .max := verified (by kernel_rfl)
example : Passed true .long := verified (by kernel_rfl)
example : Passed true .metadata := verified (by kernel_rfl)
example : Passed true .privateUse := verified (by kernel_rfl)
example : Passed true .missing := verified (by kernel_rfl)
example : Passed true .unlisted := verified (by kernel_rfl)

end JsProof.Test262.IntlLocaleDirection.Tests

#print axioms JsProof.Test262.IntlLocaleDirection.passBoth
#print axioms JsProof.Test262.IntlLocaleDirection.verified
#print axioms JsProof.Test262.IntlLocaleDirection.first
#print axioms JsProof.Test262.IntlLocaleDirection.satisfied
