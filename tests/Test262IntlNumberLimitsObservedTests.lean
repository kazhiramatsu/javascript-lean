import Test262IntlNumberLimitsObserved

set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.IntlNumberLimits.ObservedTests
open Objects.Intl.NumberLimits
def sample : Program := ⟨limits,limits,limits,limits⟩
theorem checkedSample : Passed sample := verified (by kernel_rfl)

example {d} (diff : Distinct d) : FirstFailure sample d := firstFailure checkedSample diff
example {d} (diff : Distinct d) : ¬Line sample d effectiveChoices .octal .boundary :=
  fun ok => (by decide : ¬(Spelling.octal = .decimal ∨ Spelling.octal = .negative ∨
    Side.boundary = .below)) ((each checkedSample diff ..).mp ok)
example {d} (diff : Distinct d) : Line sample d effectiveChoices .hex .below :=
  (each checkedSample diff ..).mpr (.inr (.inr rfl))
example : effectiveChoices ≠ forMagnitude exactEdge := spellingMatters _
end JsProof.Test262.IntlNumberLimits.ObservedTests

#print axioms JsProof.Test262.IntlNumberLimits.spellingMatters
#print axioms JsProof.Test262.IntlNumberLimits.firstFailure
#print axioms JsProof.Test262.IntlNumberLimits.each
#print axioms JsProof.Test262.IntlNumberLimits.observedBoth
