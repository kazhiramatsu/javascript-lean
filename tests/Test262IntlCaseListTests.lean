import Test262IntlCaseList

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.IntlCaseList.Tests
open Objects.Intl.Options (ascii)

example : Passed ⟨ascii "en",ascii "not valid",ascii "LETTER",.lower⟩ := verified rfl
example : Passed ⟨ascii "en-US",ascii "not valid",[],.upper⟩ := verified rfl
example : verify ⟨ascii "en",ascii "de",[],.upper⟩ = false := rfl
example : verify ⟨ascii "en",ascii "zz",[],.lower⟩ = false := rfl
example : verify ⟨ascii "invalid tag",ascii "bad tag",[],.upper⟩ = false := rfl

def demo (error : String) := "var locales=['de','bad value',];assert.throws(" ++ error ++
  ",function(){'x'.toLocaleUpperCase(locales);});"

def checked (s : String) := match lexAll s with
  | .ok ts => ((parse ts).map verify).getD false
  | _ => false

example : checked (demo "RangeError") = true := by kernel_rfl
example : checked (demo "TypeError") = false := by kernel_rfl

end JsProof.Test262.IntlCaseList.Tests

#print axioms JsProof.Test262.IntlCaseList.passBoth
#print axioms JsProof.Test262.IntlCaseList.verified
