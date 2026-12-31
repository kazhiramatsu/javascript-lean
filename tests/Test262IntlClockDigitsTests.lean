import Test262IntlClockDigits

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Objects
namespace ClockDigitsExamples
open Intl.ClockDigits
open Intl.Options (ascii)
example : time .latn .fractional 3723004 = ascii "1:02:03.004 AM" := by kernel_rfl
example : time .arab .two 3723004 =
    [0x660,0x661,58,0x660,0x662,58,0x660,0x663,32,65,77] := by kernel_rfl
example : time .deva .seconds 3723004 = [0x969] := by kernel_rfl
example : time .han .seconds 3723004 = [0x4E09] := by kernel_rfl
example : time .latn .plain (-1) = ascii "11:59:59 PM" := by kernel_rfl

def row : Row := ⟨ascii "en-US",ascii "1:02:03",ascii ".004",ascii "01:02:03",ascii "3"⟩
example : Executed row .latn 3723004 := checked (by kernel_rfl)
example : row.valid .arab 3723004 = false := by kernel_rfl
example : ({row with solo:=[]} : Row).valid .latn 3723004 = false := by kernel_rfl
example : IntlClockDigits.endTable [⟨.word "const",false⟩] = none := by kernel_rfl
end ClockDigitsExamples

#print axioms JsProof.Test262.IntlClockDigits.passBoth
#print axioms JsProof.Test262.IntlClockDigits.verified
#print axioms JsProof.Objects.Intl.BindFields.pull
#print axioms JsProof.Objects.Intl.BindFields.pulls
#print axioms JsProof.Objects.Intl.BindFields.bind
#print axioms JsProof.Objects.Intl.ClockDigits.known
#print axioms JsProof.Objects.Intl.ClockDigits.listed
#print axioms JsProof.Objects.Intl.ClockDigits.wellFormed
#print axioms JsProof.Objects.Intl.ClockDigits.resolved
#print axioms JsProof.Objects.Intl.ClockDigits.found
#print axioms JsProof.Objects.Intl.ClockDigits.bounded
#print axioms JsProof.Objects.Intl.ClockDigits.checked
#print axioms JsProof.Objects.Intl.ClockDigits.loop
#print axioms JsProof.Objects.Intl.ClockDigits.passed
