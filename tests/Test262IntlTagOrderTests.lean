import Test262Reflexivity
import Test262IntlTagOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlTagOrder.Checks
open Objects Values
open Intl.Options (ascii)

open Intl.TagOrder (canonical rules ordinary)
def ok (s expected : String) := matchesRow (ascii s,ascii expected)
example : ok "en-u-nu-thai-nu-latn" "en-u-nu-thai" = true := by kernel_rfl
example : ok "en-u-nu-thai-nu-latn" "en-u-nu-latn" = false := by kernel_rfl
example : ok "en-u-attr2-attr1-attr1" "en-u-attr1-attr2" = true := by kernel_rfl
example : ok "en-u-nu-thai-a-foo-x-a-a-u" "en-a-foo-u-nu-thai-x-a-a-u" = true := by kernel_rfl
example : ok "en-x-u-foo-a-baz" "en-x-u-foo-a-baz" = true := by kernel_rfl
example : ok "en-u-0c" "en-u-0c" = true := by kernel_rfl
example : canonical rules (ascii "en-u-c0") = none := by kernel_rfl
example : canonical rules (ascii "en-u-nu-u-ca") = none := by kernel_rfl
example : Intl.Language.rejected (ascii "en-u-c0") = false := by kernel_rfl
example : ok "sh-Cyrl-DD" "sr-Cyrl-DE" = true := by kernel_rfl
example : ok "en-1901-1901" "en-1901" = false := by kernel_rfl
example : ok "zh-Hani-x-MIXED" "zh-Hani-x-mixed" = true := by kernel_rfl
example : ok "cel-gaulish-x-A" "xtg-x-a" = true := by kernel_rfl
example : ok "fr-CA-u-cu-eur-nu" "fr-CA-u-cu-eur-nu" = true := by kernel_rfl
example : ordinary (fields [(ascii "__proto__",[])]) = false := by kernel_rfl
example : ordinary (fields [(ascii "2",[])]) = false := by kernel_rfl
example : ordinary (fields [(ascii "key",[]),(ascii "key",[])]) = false := by kernel_rfl
example : ordinary (fields [(ascii "key",[]),(ascii "KEY",[])]) = true := by kernel_rfl
def negative (line : String) : Option (List Text) := do
  let .ok ts := lexAll ("const invalidLanguageTags=['3x'];for(const langtag of invalidLanguageTags){" ++
     "assert.throws(RangeError, ()" ++ line ++ "=>new Intl.Locale(langtag));}") | none
  Read.negative ts
example : negative " " = some [ascii "3x"] := by kernel_rfl
example : negative "\n" = none := by kernel_rfl
example : negative "/*\n*/" = none := by kernel_rfl
#print axioms JsProof.Objects.Intl.TagOrder.first
#print axioms JsProof.Objects.Intl.TagOrder.idempotent
#print axioms JsProof.Objects.Intl.TagOrder.entries
#print axioms JsProof.Test262.IntlTagOrder.passBoth
end JsProof.Test262.IntlTagOrder.Checks
