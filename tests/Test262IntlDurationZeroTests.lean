import Test262Reflexivity
import Test262IntlDurationZero

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDurationZero.Checks
open Objects Values

open Intl.Duration Intl.Duration.Render

example : verify ⟨Styles.ordered⟩ = true := by kernel_rfl
example : verify ⟨[.seconds,.minutes]⟩ = false := by kernel_rfl
example : number false = Number.posZero := by kernel_rfl
example : number true = Number.negZero := by kernel_rfl
example : (number true).sameValue (number false) = false := different
example : Invocation .nanoseconds := invocation _
example : Invocation .hours := invocation _
example : Read.assign false ≠ Read.assign true := by decide
example (e : Environment) : render (Spec.parts e (Spec.build colon alternate {})) ≠ [] :=
  contrast e
example (e : Environment) (s : Separators) :
    render (Spec.parts e (Spec.build s (slots .years false) {})) = [] := hidden ..
example : clocked alternate Styles.ordered = true := by kernel_rfl
example : (Spec.build colon (slots .minutes true) {}).blocks =
    [[.number ⟨Intl.Options.ascii "minute",.short,0,false,false,none⟩]] := by kernel_rfl

#print axioms JsProof.Test262.IntlDurationZero.passBoth
end JsProof.Test262.IntlDurationZero.Checks
