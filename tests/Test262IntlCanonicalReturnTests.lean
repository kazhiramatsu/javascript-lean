import Test262Reflexivity
import Test262IntlCanonicalReturn

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlCanonicalReturn.Checks
open Objects Values



open Intl.Options (ascii)
def a := ascii "fr-ca"
def b := ascii "PT"
def x := ascii "fr-CA"
def y := ascii "pt"

example : Checks a b x y := checks (by kernel_rfl)
example : verify .plain (.fresh a a x) = true := by kernel_rfl
example : verify .property (.descriptor a a x x) = false := by kernel_rfl
example : verify .property (.descriptor a b y x) = false := by kernel_rfl
example : verify .array (.fresh a a x) = false := by kernel_rfl
example : verify .array (.poison a a) = false := by kernel_rfl

def accepts (gap : String) :=
  let code := "Array.prototype.push=function(){throw" ++ gap ++ "42;};" ++
      "var arr=Intl.getCanonicalLocales(['fr-ca']);assert.compareArray(arr,['fr-CA']);"
  match lexAll code with
  | .ok ts => match parse ts with
    | some p => verify .array p
    | none => false
  | _ => false

example : accepts " " = true := by kernel_rfl
example : accepts "\n" = false := by kernel_rfl
example : accepts "/*\n*/" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlCanonicalReturn.passBoth
end JsProof.Test262.IntlCanonicalReturn.Checks
