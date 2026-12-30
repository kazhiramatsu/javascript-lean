import Test262Reflexivity
import Test262IntlDisplayCode

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDisplayCode.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.DisplayCode

example : wellFormed .calendar (ascii "abc-DEF-567") = true := by kernel_rfl
example : wellFormed .calendar (ascii "ABC_DEF") = false := by kernel_rfl
example : wellFormed .language (ascii "xy-Latn-US-1999-abcdu") = true := by kernel_rfl
example : wellFormed .language (ascii "xy-Latn-US-1999-1999") = false := by kernel_rfl
example : wellFormed .language (ascii "xy-abcdu-AbCdU") = false := by kernel_rfl
example : wellFormed .language (ascii "xy-u-kk") = false := by kernel_rfl
example : wellFormed .region (ascii "fR") = true := by kernel_rfl
example : wellFormed .region (ascii "007") = true := by kernel_rfl
example : wellFormed .region (ascii "7a7") = false := by kernel_rfl
example : wellFormed .dateTimeField (ascii "dayPeriod") = true := by kernel_rfl
example : wellFormed .dateTimeField (ascii "DayPeriod") = false := by kernel_rfl

def check (suffix : String) : Bool :=
  match lexAll ("var displayNames=new Intl.DisplayNames(undefined,{type:'region'});" ++ suffix) with
  | .ok tokens => (parse tokens).any verify
  | _ => false

example : check "assert.sameValue(typeof displayNames.of('gB'),'string','ordinary');assert.throws(RangeError,function(){ displayNames.of('XX_');},'syntax');" = true := by kernel_rfl
example : check "assert.sameValue(typeof displayNames.of('gB '),'string','typo');" = false := by kernel_rfl
example : check "assert.throws(TypeError,function(){ displayNames.of('X');},'wrong class');" = false := by kernel_rfl
example : check "assert.throws(RangeError,function(){ displayNames.of('JP');},'valid');" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlDisplayCode.passBoth
#print axioms JsProof.Objects.Intl.DisplayCode.returned
#print axioms JsProof.Objects.Intl.DisplayCode.raised
#print axioms JsProof.Objects.Intl.DisplayCode.unbranded
end JsProof.Test262.IntlDisplayCode.Checks
