import Test262StringCasePoint
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCasePoint.Boundary

private def admitted (s : String) : Bool := (parse s).isSome

theorem excluded_second : admitted r#"assert.sameValue(String.fromCodePoint(0x73).toUpperCase().codePointAt(0), 0x53);
assert.sameValue(String.fromCodePoint(0x73).toUpperCase().codePointAt(0), 0x53);"# = false := by kernel_rfl
theorem excluded_hidden : admitted r#"assert.sameValue(String.fromCodePoint(0x73).toUpperCase().codePointAt(0), 0x53); // go
assert(false);"# = false := by kernel_rfl
theorem excluded_escaped : admitted r#"assert.sameValue(String.fromCodePoint(0x73).toUpperCase().codePointAt(0), 0x53); // a throw 1;"# = false := by kernel_rfl
theorem excluded_open_block : admitted r#"/* unclosed
assert.sameValue(String.fromCodePoint(0x41).toLowerCase().codePointAt(0), 0x61);"# = false := by kernel_rfl
theorem excluded_after_block : admitted r#"/*a*/ throw 1; /*x*/
assert.sameValue(String.fromCodePoint(0x41).toLowerCase().codePointAt(0), 0x61);"# = false := by kernel_rfl
theorem excluded_outside : admitted r#"assert.sameValue(String.fromCodePoint(0x110000).toUpperCase().codePointAt(0), 0x0);"# = false := by kernel_rfl
theorem excluded_nil : admitted r#"assert.sameValue(String.fromCodePoint(0x).toUpperCase().codePointAt(0), 0x41);"# = false := by kernel_rfl
theorem excluded_sub : admitted r#"assert.sameValue(String.fromCodePoint(0x41).toLowerCase().codePointAt(1), 0x61);"# = false := by kernel_rfl
theorem excluded_hole : admitted r#"assert.sameValue(String.fromCodePoint(0x41, 0x42).toLowerCase().codePointAt(0), 0x61);"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringCasePoint.Boundary.excluded_second
#print axioms JsProof.Test262.StringCasePoint.Boundary.excluded_hidden
#print axioms JsProof.Test262.StringCasePoint.Boundary.excluded_escaped
#print axioms JsProof.Test262.StringCasePoint.Boundary.excluded_open_block
#print axioms JsProof.Test262.StringCasePoint.Boundary.excluded_after_block
#print axioms JsProof.Test262.StringCasePoint.Boundary.excluded_outside
#print axioms JsProof.Test262.StringCasePoint.Boundary.excluded_nil
#print axioms JsProof.Test262.StringCasePoint.Boundary.excluded_sub
#print axioms JsProof.Test262.StringCasePoint.Boundary.excluded_hole

end JsProof.Test262.StringCasePoint.Boundary
