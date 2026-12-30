import Test262Reflexivity
import Test262IntlSupportedLists

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlSupportedLists.Checks
open Objects Values



open Intl.Options (ascii)
open Intl.Filter (Choice Applied filter)
open ArrayCallback (indexValue)

example : verify (.matchers [ascii "lookup",ascii "best fit"]) = true := by kernel_rfl
example : verify (.matchers [ascii "LOOKUP"]) = false := by kernel_rfl
example : verify (.matchers []) = false := by kernel_rfl
example : verify (.elements [.undef,.primitive .null,.primitive (.number .nan),
    .primitive (.flag false),indexValue 5,.primitive (.number (Number.ofNat 5).negate)]) = true :=
  by kernel_rfl
example : verify (.elements [.symbol 7]) = false := by kernel_rfl
example : verify (.elements [.primitive (.text [])]) = false := by kernel_rfl

def accepts (x : String) :=
  let code := "var notStringOrObject=[" ++ x ++
    "];testWithIntlConstructors(function(Constructor){notStringOrObject.forEach(function(value){" ++
    "assert.throws(TypeError,function(){var supported=Constructor.supportedLocalesOf([value]);}," ++
    "'expected failure: '+value+'!');});});"
  match lexAll code with
  | .ok ts => match parse ts with
    | some p => verify p
    | none => false
  | _ => false

example : accepts "-5,null" = true := by kernel_rfl
example : accepts "'fr',null" = false := by kernel_rfl
example : accepts "undefined,{}" = false := by kernel_rfl
example (m : Intl.Filter.Match) (h : Intl.Filter.Memory) :
    Applied h .lookup [ascii "en",ascii "fr"] m :=
  Intl.Filter.applied _ _ _ (by decide)

#print axioms JsProof.Test262.IntlSupportedLists.passBoth
end JsProof.Test262.IntlSupportedLists.Checks
