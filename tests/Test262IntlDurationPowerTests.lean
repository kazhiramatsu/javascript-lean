import Test262Reflexivity
import Test262IntlDurationPower

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDurationPower.Checks
open Objects Values
open Intl.Duration (Axis)
open Objects.Compound.Power (ExactAt)
example : verify ⟨[.weeks],[.above,.maximum],[.below]⟩ = true := by kernel_rfl
example : verify ⟨[.years],[.below],[.below]⟩ = false := by kernel_rfl
example : verify ⟨[.months],[.pow],[.pow]⟩ = false := by kernel_rfl
example : Axis.days.below 4294967296 = true := by kernel_rfl
example : Axis.microseconds.below (1000000*2^53) = false := by kernel_rfl
example : Axis.nanoseconds.below (1000000000*2^53-1) = true := by kernel_rfl
example : Axis.nanoseconds.below (1000000000*2^53) = false := by kernel_rfl

def expression (s : String) :=
  match lexAll s with
  | .ok ts => (Read.expr ts).isSome
  | .error _ => false

example : expression "2 ** 32 - 1" = true := by kernel_rfl
example : expression "2* *32" = false := by kernel_rfl
example : expression "2**31" = false := by kernel_rfl
example : ¬ ExactAt vary 2 32 := exclusion
example : verify ⟨[],[.safe],[.below]⟩ = false := by kernel_rfl

#print axioms JsProof.Test262.IntlDurationPower.passBoth
end JsProof.Test262.IntlDurationPower.Checks
