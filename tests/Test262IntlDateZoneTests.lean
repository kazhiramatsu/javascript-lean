import Test262Reflexivity
import Test262IntlDateZone

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDateZone.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.DateZone

example : normalize (ascii "-0000") = some (ascii "+00:00") := by kernel_rfl
example : normalize (ascii "-00:01") = some (ascii "-00:01") := by kernel_rfl
example : normalize (ascii "+2222") = some (ascii "+22:22") := by kernel_rfl
example : normalize (ascii "-24") = none := by kernel_rfl
example : normalize [8722,48,48] = none := by kernel_rfl
example : verify (.basic [ascii "+19",ascii "-02:08"]) = true := by kernel_rfl
example : verify (.basic [ascii "-00"]) = false := by kernel_rfl
example : verify (.table [(ascii "-00",ascii "+00:00")]) = true := by kernel_rfl
example : verify (.table [(ascii "+22",ascii "+22:00"),(ascii "+22",ascii "+22:00")]) = false :=
  by kernel_rfl
example : verify (.table [(ascii "+09",ascii "+08:00")]) = false := by kernel_rfl

def clause (s : String) :=
  match lexAll s with
  | .ok ts => (PromiseMethod.take Read.compute ts).isSome
  | _ => false
example : clause "timeZone;if(expected.length==3){expected+=':00';}" = true := by kernel_rfl
example : clause "timeZone;if(expected.length===3){expected+=':00';}" = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.ResultTable.Good.visible
#print axioms JsProof.Objects.Intl.DateZone.same_iff
#print axioms JsProof.Objects.Intl.DateZone.stable
#print axioms JsProof.Test262.IntlDateZone.passBoth
end JsProof.Test262.IntlDateZone.Checks
