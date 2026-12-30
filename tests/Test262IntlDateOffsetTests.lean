import Test262Reflexivity
import Test262IntlDateOffset

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDateOffset.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.DateMirror

def full (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

def checkSample (s : String) := full ("const invalidIDs = ['" ++ s ++
  "'];invalidIDs.forEach((id)=>{assert.throws(RangeError,()=>new Intl.DateTimeFormat('en',{timeZone:id}));});")
example : checkSample "−02:37" = true := by kernel_rfl
example : checkSample "-02:37" = false := by kernel_rfl
example : checkSample "Europe/Paris" = false := by kernel_rfl

example : full "let invalidOffsetTimeZones=['+32:04',];invalidOffsetTimeZones.forEach((timeZone)=>{assert.throws(RangeError,function(){new Intl.DateTimeFormat(undefined,{timeZone});},timeZone+':');});" = true := by kernel_rfl
example : verify ⟨true,[]⟩ = false := by kernel_rfl
example : malformed (ascii "+24") = true := by kernel_rfl
example : malformed (ascii "-2359") = false := by kernel_rfl
example : malformed (ascii "-2360") = true := by kernel_rfl
example : malformed (ascii "+00:00:00") = true := by kernel_rfl
example : Read.arrow [⟨.arrow,true⟩] = none := rfl

#print axioms JsProof.Objects.Intl.DateMirror.universal
#print axioms JsProof.Objects.Intl.DateOffset.all
#print axioms JsProof.Test262.IntlDateOffset.passBoth
end JsProof.Test262.IntlDateOffset.Checks
