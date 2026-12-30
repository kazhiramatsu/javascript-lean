import Test262Reflexivity
import Test262IntlSupportedOptions

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlSupportedOptions.Checks
open Objects Values



open Intl.Options (ascii)
def sample : Program :=
  ⟨ascii "best fit",ascii "lookup",ascii "best fit",
   [.primitive .null,.primitive (.flag false),.primitive (.number .nan),
    .primitive (.number (.ofNat 6)),.primitive (.text (ascii "other"))]⟩

example : Passed sample := verified (by kernel_rfl)
example : verify {sample with result:=ascii "best-fit"} = false := by kernel_rfl
example : verify {sample with invalid:=[.undef]} = false := by kernel_rfl
example : verify {sample with invalid:=[Intl.Locales.text (ascii "lookup")]} = false := by kernel_rfl

def accepts (statement name : String) : Bool :=
  let call := "var supported=Constructor.supportedLocalesOf([defaultLocale],{localeMatcher:"++name++"});"
  let code := "testWithIntlConstructors(function(Constructor){var defaultLocale=new Constructor().resolvedOptions().locale;"++
    "var validValues=[undefined,'best fit','lookup',{toString:function(){"++statement++";}}];"++
    "validValues.forEach(function(value){"++call++"});var invalidValues=['hi',false];"++
    "invalidValues.forEach(function(value){assert.throws(RangeError,function(){"++call++
    "},'input: '+value+' rejected');});});"
  match lexAll code with
  | .ok ts => match parse ts with
    | some p => verify p
    | none => false
  | _ => false

example : accepts "return 'best fit'" "value" = true := by kernel_rfl
example : accepts "return\n'lookup'" "value" = false := by kernel_rfl
example : accepts "return 'lookup'" "defaultLocale" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlSupportedOptions.passBoth
end JsProof.Test262.IntlSupportedOptions.Checks
