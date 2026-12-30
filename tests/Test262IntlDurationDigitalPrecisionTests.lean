import Test262IntlDurationPrecision
import ObjectIntlDurationLatin

/-!
Apply the native digital partition and decimal renderer to the exact seconds control. The counterfactual value uses one extra binary64 conversion and the selected nearest shortest decimal spelling.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationDigital
open Values Objects


open Intl.Duration.Render
open Intl.Options (ascii)
open IntlDurationPrecision (slots values unrounded adjacent clock plan)

theorem exactClock : Latin.Formatted Latin.english colon slots values (clock unrounded) :=
  Latin.formatted (by kernel_rfl)

theorem counterfactual :
    Latin.observed Latin.english (plan 10000000000000002) = clock adjacent := by kernel_rfl

theorem incompatible : ¬Latin.Formatted Latin.english colon slots values (clock adjacent) := by
  intro alternate
  exact IntlDurationPrecision.contrast.2.2.2.2.2.2.2 (Latin.unique exactClock alternate)

#print axioms JsProof.Test262.IntlDurationDigital.incompatible
end JsProof.Test262.IntlDurationDigital
