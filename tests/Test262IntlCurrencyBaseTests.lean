import Test262Reflexivity
import Test262IntlCurrencyBase

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlCurrencyBase.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.CurrencyBase (tag system accepts)

example : accepts (ascii "en-US") = true := by kernel_rfl
example : accepts (ascii "fr") = true := by kernel_rfl
example : accepts (ascii "en-us") = false := by kernel_rfl
example : accepts (ascii "en-US-u-cu-krw") = false := by kernel_rfl
example : tag (ascii "en-US") true = ascii "en-US-u-cu-krw" := by kernel_rfl
example : system true = none := rfl
example : verify (.values [.object (some (ascii "cad")),.direct (ascii "USD")]
    [.object none,.direct [223,80]]) = true := by kernel_rfl
example : verify (.values [.object none] [.direct [223,80]]) = false := by kernel_rfl
example : verify (.values [.direct (ascii "USD")] [.object (some (ascii "CAD"))]) = false := by kernel_rfl

def item (src : String) :=
  match lexAll src with
  | .ok ts => (Read.value ts).map (fun (v : Intl.CurrencyBase.Cell × Tokens) => (v.1.spelling,v.2.isEmpty))
  | _ => none
example : item "'ßP'" = some ([223,80],true) := by kernel_rfl
example : item "{toString:function(){return;}}" = some (ascii "undefined",true) := by kernel_rfl
example : item "{toString:function(){return 'EUR';}}" = some (ascii "EUR",true) := by kernel_rfl
example : item "{toString:function(){return\n'EUR';}}" = none := by kernel_rfl

#print axioms JsProof.Objects.Intl.CurrencyBase.tested
#print axioms JsProof.Objects.Intl.CurrencyBase.accepted
#print axioms JsProof.Test262.IntlCurrencyBase.passBoth
end JsProof.Test262.IntlCurrencyBase.Checks
