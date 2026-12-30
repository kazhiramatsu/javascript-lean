import Test262Reflexivity
import Test262IntlTagAlias

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlTagAlias.Checks
open Objects Values
open Intl.Options (ascii)

open Intl.TagAlias
def pair (k : Field) (a b : String) := row k (ascii a,ascii b)
example : pair .zone "est" "papty" = true := by kernel_rfl
example : pair .zone "est" "utcw05" = false := by kernel_rfl
example : pair .zone "papty" "papty" = false := by kernel_rfl
example : pair .subdivision "fra" "frges" = true := by kernel_rfl
example : pair .subdivision "lud" "ludi" = false := by kernel_rfl
example : pair .region "lud" "lucl" = true := by kernel_rfl
example : pair .region "no23" "no50" = true := by kernel_rfl
example : pair .calendar "islamicc" "islamic-civil" = true := by kernel_rfl
example : pair .calendar "ethiopic-amete-alem" "ethioaa" = true := by kernel_rfl
example : pair .strength "primary" "level3" = false := by kernel_rfl
example : pair .measure "imperial" "uksystem" = true := by kernel_rfl
example : removes (ascii "kb") = true := by kernel_rfl
example : keeps (ascii "kf") = true := by kernel_rfl
example : removes (ascii "kf") = false := by kernel_rfl
example : malformed (ascii "sl-u-99") = true := by kernel_rfl
example : malformed (ascii "sl-u-az") = false := by kernel_rfl
example : malformed (ascii "sl-u:not") = false := by kernel_rfl
example : malformed (ascii "sl-x-u-a0") = false := by kernel_rfl
example : applied (ascii "sl-u-9g") = some (.name (ascii "sl-u-9g")) := by kernel_rfl
example : verify .common (.digits [ascii "de-u-b2",ascii "en-u-92"] [ascii "en-u-9y"]) = true :=
  by kernel_rfl
example : verify .yes (.digits [ascii "de-u-b2",ascii "en-u-92"] [ascii "en-u-9y"]) = false :=
  by kernel_rfl
def ok (s : String) : Bool :=
  match lexAll s with
  | .ok ts => ((Read.fails "s" ts).map List.isEmpty).getD false
  | _ => false
example : ok "assert.throws(RangeError, () => Intl.getCanonicalLocales(s)" = true := by kernel_rfl
example : ok "assert.throws(RangeError, ()\n=> Intl.getCanonicalLocales(s)" = false := by kernel_rfl
example : ok "assert.throws(TypeError, () => Intl.getCanonicalLocales(s)" = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.TagAlias.differing
#print axioms JsProof.Objects.Intl.TagAlias.impossible
#print axioms JsProof.Objects.Intl.TagAlias.invoked
#print axioms JsProof.Test262.IntlTagAlias.passBoth
end JsProof.Test262.IntlTagAlias.Checks
