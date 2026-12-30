import Test262IntlSegmentOffsetCheck

/-!
Check the fixed 11-element operand table independently of the script reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentOffset
open Values Objects


theorem tableOne : table true = true := by kernel_rfl
theorem convertedOne : ∃ vs, Rows true vs := rows tableOne
end JsProof.Test262.IntlSegmentOffset
