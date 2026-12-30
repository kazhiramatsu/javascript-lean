import Test262IntlDurationComponentsRead
import Test262IntlDurationComponentsBatch
import Test262IntlDurationComponentsBases

/-!
Use independent arithmetic and option sources for the expected and actual strings. Locale assumptions occur in Related.assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationComponents
open Values Objects


def verify : Program → Bool
  | .clock d => checkClock d
  | .split d => checkSplit d
  | .varied d styles => checkVaried d styles
  | .truncate rows => checkRows rows

def Passed : Program → Prop
  | .clock d => ExactFields d clockFields ∧ PassedTrial (clockTrial d)
  | .split d => ExactFields d fractionFields ∧ Fraction d true ∧ Fraction d false
  | .varied d styles => Varied d styles
  | .truncate rows => Batch rows

theorem verified {p} (ok : verify p = true) : Passed p := by
  cases p with
  | clock _ => exact clockedInput ok
  | split _ => exact splitInput ok
  | varied _ _ => exact varied ok
  | truncate _ => exact batch ok

end JsProof.Test262.IntlDurationComponents
