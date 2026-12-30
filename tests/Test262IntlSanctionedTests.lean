import Test262Reflexivity
import Test262IntlSanctioned

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlSanctioned.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.Sanctioned

example : Covered Configured := accepted
example : checks.length = 4095 := count
example : verify ⟨[ascii "METER",ascii "foot-per-gram-per-yard"]⟩ = true := by kernel_rfl
example : verify ⟨[ascii "day-per-day"]⟩ = false := by kernel_rfl
example : verify ⟨[]⟩ = false := by kernel_rfl
example : Intl.NumberUnit.run ⟨.money,none,some (ascii "METER")⟩ = .noCurrency := rfl
example : Intl.NumberUnit.run ⟨.money,some (ascii "USD"),some (ascii "METER")⟩ =
    .malformedUnit := by kernel_rfl

def two (src : String) :=
  match lexAll src with
  | .ok ts => (PromiseMethod.take (Read.visit "b" "a") ts).map List.isEmpty
  | _ => none

example : two "check(b + '-per-' + a);" = some true := by kernel_rfl
example : two "check(a + '-per-' + b);" = none := by kernel_rfl
example : two "check(b + '-PER-' + a);" = none := by kernel_rfl

#print axioms JsProof.Objects.Intl.Sanctioned.configured
#print axioms JsProof.Objects.Intl.Sanctioned.accepted
#print axioms JsProof.Test262.IntlSanctioned.passBoth
end JsProof.Test262.IntlSanctioned.Checks
