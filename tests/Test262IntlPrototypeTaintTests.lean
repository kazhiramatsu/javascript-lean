import Test262Reflexivity
import Test262IntlPrototypeTaint

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlPrototypeTaint.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.PrototypeTaint

example : accepted (ascii "en") = true := by kernel_rfl
example : accepted (ascii "en-US") = true := by kernel_rfl
example : accepted (ascii "af-CA") = true := by kernel_rfl
example : accepted (ascii "en-us") = false := by kernel_rfl
example : accepted (ascii "en-u-kn") = false := by kernel_rfl
example : accepted (ascii "iw") = false := by kernel_rfl
example : index (ascii "de-u-co-phonebk") = 2 := by kernel_rfl

example : verify .components = true := by kernel_rfl
example : verify .omitted = true := by kernel_rfl
example : verify .data = true := by kernel_rfl

def parseOne (s : String) : Option Program :=
  match lexAll s with
  | .ok ts => parse ts
  | _ => none
example : parseOne "taintProperties(['dayPeriod']);" = none := by kernel_rfl
example : parseOne "testWithIntlConstructors(function(Constructor){new Constructor();});" = none := by kernel_rfl

example : DefinedOwn ["locale"] localeKey (Intl.Locales.text (ascii "en")) :=
  definedOwn ..

example (v : Objects.Value) :
    set thrower (child ["locale"]) 1 localeKey v (.object 1) 2 =
      some (.throwValue (.object (child ["locale"]).nodes.length),
        ((child ["locale"]).allocate {prototype:=some 2}).2) :=
  wouldThrow (original (.head _)) v

#print axioms JsProof.Test262.IntlPrototypeTaint.passBoth
#print axioms JsProof.Objects.Intl.PrototypeTaint.wouldThrow
#print axioms JsProof.Objects.Intl.PrototypeTaint.recognized
end JsProof.Test262.IntlPrototypeTaint.Checks
