import Test262RegExpTestCursor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpTestCursor.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpTestCursor.lexAll s | return false
  return (RegExpTestCursor.parse ts).isSome

theorem excluded_no_flag : admitted r#"var rx=/.*f?/;rx.test("M");assert.sameValue(rx.lastIndex,1);"# = false := by kernel_rfl
theorem excluded_other : admitted r#"var rx=/.*f?/g;y.test("M");assert.sameValue(rx.lastIndex,1);"# = false := by kernel_rfl
theorem excluded_wrong_read : admitted r#"var rx=/.*f?/g;rx.test("M");assert.sameValue(y.lastIndex,1);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var assert=/.*f?/g;assert.test("M");assert.sameValue(assert.lastIndex,1);"# = false := by kernel_rfl
theorem excluded_late : admitted r#"var rx=/.*f?/g;rx.test("M");assert.sameValue(rx.lastIndex,1);rx.d=3;"# = false := by kernel_rfl
theorem excluded_escape : admitted r#"var rx=/.*\w?/g;rx.test("M");assert.sameValue(rx.lastIndex,1);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpTestCursor.Boundary.excluded_no_flag
#print axioms JsProof.Test262.RegExpTestCursor.Boundary.excluded_other
#print axioms JsProof.Test262.RegExpTestCursor.Boundary.excluded_wrong_read
#print axioms JsProof.Test262.RegExpTestCursor.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpTestCursor.Boundary.excluded_late
#print axioms JsProof.Test262.RegExpTestCursor.Boundary.excluded_escape

end JsProof.Test262.RegExpTestCursor.Boundary
