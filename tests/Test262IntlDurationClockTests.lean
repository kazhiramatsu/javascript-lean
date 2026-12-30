import Test262Reflexivity
import Test262IntlDurationClock

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDurationClock.Checks
open Objects Values

open Intl.Duration Intl.Duration.Render

def sample (v : Nat) : Fields :=
  [(.hours,.decimal v),(.minutes,.decimal 0),(.seconds,.decimal 0),(.nanoseconds,.decimal (v+2))]

example : verify ⟨.hour true true,[sample 4,sample 1]⟩ = true := by kernel_rfl
example : verify ⟨.hour true false,[sample 0]⟩ = true := by kernel_rfl
example : verify ⟨.precise,[[⟨.nanoseconds,.safe⟩],[(.milliseconds,.decimal 4503599627370496001)]]⟩ =
    true := by kernel_rfl
example : verify ⟨.hour false false,[]⟩ = false := by kernel_rfl
example : verify ⟨.precise,[[⟨.seconds,.decimal (2^53)⟩]]⟩ = false := by kernel_rfl
example : decode (.decimal (2^53+1)) = some (2^53) := by kernel_rfl
example : decode (.decimal 4503599627370497000) = some 4503599627370497024 := by kernel_rfl
example : decode (.decimal 4503599627370495000000) = some 4503599627370494951424 := by kernel_rfl
example : numeric '1' ['_', '2', '_', '3', ','] = some (123,[',']) := by kernel_rfl
example : numeric '0' ['_', '7'] = none := by kernel_rfl
example : numeric '1' ['_', '_', '7'] = none := by kernel_rfl
example : numeric '1' ['7','_'] = none := by kernel_rfl
example : numeric '2' ['2','.','0'] = none := by kernel_rfl
example : numeric '2' ['e','0'] = none := by kernel_rfl

-- Decimal coefficients and decoded values straddle Temporal's strict bound.
def pair (ms us : Int) : Record := {milliseconds:=ms,microseconds:=us}
example : (pair 4503599627370497000 4503599627370495000000).valid = false := by kernel_rfl
example : (pair 4503599627370497024 4503599627370494951424).valid = true := by kernel_rfl
example : Helper.aggregate (pair 4503599627370497024 4503599627370494951424) =
    billion * 2^53 - 24576000 := by kernel_rfl
example : Helper.decimal billion (billion * 2^53 - 24576000) =
    Intl.Options.ascii "9007199254740991.975424" := by kernel_rfl

#print axioms JsProof.Test262.IntlDurationClock.passBoth
end JsProof.Test262.IntlDurationClock.Checks
