import Test262DateWrappedText
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateWrappedText.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateWrappedText.lexAll s | return false
  return (DateWrappedText.parse ts).isSome

theorem excluded_neg_zero : admitted r#"assert.sameValue(new Date(new String('1970-01-01T00:00:00.000Z')).valueOf(), -0, 'UTC');"# = false := by kernel_rfl
theorem excluded_no_box : admitted r#"assert.sameValue(new Date(String('1970-01-01T00:00:00.000Z')).valueOf(), 0, 'UTC');"# = false := by kernel_rfl
theorem excluded_altered : admitted r#"assert.sameValue(new Date(new String('1970-01-01T00:00:00.000Z')).getTime(), 0, 'UTC');"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"assert.sameValue(new Date(new String('1970-01-01T00:00:00.000Z')).valueOf(), 0, 'UTC');new Date();"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateWrappedText.Boundary.excluded_neg_zero
#print axioms JsProof.Test262.DateWrappedText.Boundary.excluded_no_box
#print axioms JsProof.Test262.DateWrappedText.Boundary.excluded_altered
#print axioms JsProof.Test262.DateWrappedText.Boundary.excluded_extra

end JsProof.Test262.DateWrappedText.Boundary
