import Test262Reflexivity
import Test262IntlDateMirror

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDateMirror.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.DateMirror

example : verify .attempts = true := by kernel_rfl
example : schedule.length = 24 := rfl
example : ∀ h : Registry, ¬h.has (ascii "invalid") → Early h (.options .zone) .range :=
  fun _ missing => early missing (.options .zone)
example : malformed (ascii "invalid") = false := by kernel_rfl
example : malformed (ascii "+04:00:00") = true := by kernel_rfl
example : malformed (ascii "-12:01") = false := by kernel_rfl

def piece (s : String) :=
  match lexAll s with
  | .ok ts => (PromiseMethod.take Read.route.invoke ts).isSome
  | _ => false
example : piece "f.call(new Date()," = true := by kernel_rfl
example : piece "f.call(new Date(42)," = false := by kernel_rfl
example : piece "f.call(Date()," = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.DateMirror.offset_iff
#print axioms JsProof.Objects.Intl.DateMirror.complete
#print axioms JsProof.Test262.IntlDateMirror.passBoth
end JsProof.Test262.IntlDateMirror.Checks
