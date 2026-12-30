import Test262IntlSegmentOffsetCheck

/-!
Check the fixed 27-element operand table independently of the script reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentOffset
open Values Objects


theorem tableZero : table false = true := by kernel_rfl
theorem convertedZero : ∃ vs, Rows false vs := rows tableZero
end JsProof.Test262.IntlSegmentOffset
