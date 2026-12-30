import Test262Reflexivity
import Test262IntlExponent

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlExponent.Checks
open Objects Values
open Intl.Options (ascii)
open Objects.Intl.Exponent
open Objects.Intl.Sign (profile)
example : engineering (-5) = -6 := by kernel_rfl
example : engineering (-3) = -3 := by kernel_rfl
example : magnitude 12 4 = some (-3) := by kernel_rfl
example : magnitude 0 1 = none := by kernel_rfl
example : exponent engineering slots ⟨false,0,6⟩ = some 0 := by kernel_rfl
-- Carry the scaled mantissa across a power-of-ten boundary.
example : exponent scientific slots ⟨false,99995,4⟩ = some 1 := by kernel_rfl
example : exponent scientific slots ⟨false,99994,4⟩ = some 0 := by kernel_rfl
example : exponent engineering slots ⟨false,9999996,10⟩ = some (-3) := by kernel_rfl
example : exponent engineering slots ⟨false,9999994,10⟩ = some (-6) := by kernel_rfl
example : exponent scientific slots ⟨false,987999999,3⟩ = some 5 := by kernel_rfl
example : IntlExponent.answer false (finish (profile .de) .single (.finite .tenths)) =
    .string (ascii "3,45E1") := by kernel_rfl
example : IntlExponent.answer false (finish (profile .en) .triple (.finite .thousandths)) =
    .string (ascii "345E-3") := by kernel_rfl
example : IntlExponent.answer false (finish (profile .ko) .triple .nan) =
    .string (ascii "NaN") := by kernel_rfl

def literal (s : String) (x : Input) := Id.run do
  let .ok ts := lexAll s | return false
  return match PromiseMethod.take (Read.words x) ts with | some [] => true | _ => false

example : literal "3.45" (.finite .hundredths) = true := by kernel_rfl
example : literal "3 .45" (.finite .hundredths) = false := by kernel_rfl
example : literal "3.45n" (.finite .hundredths) = false := by kernel_rfl
example : literal "0.345e2" (.finite .thousandths) = false := by kernel_rfl
example : literal "543211.1" (.finite .mixed) = true := by kernel_rfl
example : verify ⟨true,.de,[]⟩ = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.Exponent.floorMultiple
#print axioms JsProof.Objects.Intl.Exponent.calculated
#print axioms JsProof.Objects.Intl.Exponent.formatted
#print axioms JsProof.Test262.IntlExponent.received
#print axioms JsProof.Test262.IntlExponent.passBoth
end JsProof.Test262.IntlExponent.Checks
