import ObjectIntlResultInput
import Test262Reflexivity

/-!
Verify static table shape and input obligations separately from
source replay. Includes complete tables even when some rows are skipped.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlResultOrder
open Values Objects


open Intl.ResultTable

theorem correct (f : Form) : Admissible f := by
  apply admittedForm
  cases f <;> kernel_rfl

theorem layout (f : Form) : Good f.layout := by
  apply admitted
  cases f <;> kernel_rfl

end JsProof.Test262.IntlResultOrder
