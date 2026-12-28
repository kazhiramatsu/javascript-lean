import Test262RegExpSpace
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSpace.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_different : accepted "var ch = String.fromCharCode(0xFEFF);\nassert.sameValue(cx.replace(/\\S+/g, \"Q\"), \"\\uFEFF\", \"checked\");" = false := by kernel_rfl

theorem excluded_shadow : accepted "var String = String.fromCharCode(0xFEFF);\nassert.sameValue(String.replace(/\\S+/g, \"Q\"), \"\\uFEFF\", \"checked\");" = false := by kernel_rfl

theorem excluded_assertion : accepted "var assert = String.fromCharCode(0xFEFF);\nassert.sameValue(assert.replace(/\\S+/g, \"Q\"), \"\\uFEFF\", \"checked\");" = false := by kernel_rfl

theorem excluded_overflow : accepted "var ch = String.fromCharCode(0x10000);\nassert.sameValue(ch.replace(/\\S+/g, \"Q\"), \"\\uFEFF\", \"checked\");" = false := by kernel_rfl

theorem excluded_big : accepted "var ch = String.fromCharCode(0x01n);\nassert.sameValue(ch.replace(/\\S+/g, \"Q\"), \"\\uFEFF\", \"checked\");" = false := by kernel_rfl

theorem excluded_point : accepted "var ch = String.fromCodePoint(0xFEFF);\nassert.sameValue(ch.replace(/\\S+/g, \"Q\"), \"\\uFEFF\", \"checked\");" = false := by kernel_rfl

theorem excluded_flags : accepted "assert.sameValue(\"\\u2003x\\u2028 \".replace(/\\s+/gm, \"-\"), \"-x-\");" = false := by kernel_rfl

theorem excluded_nonglobal : accepted "assert.sameValue(\"\\u2003x\\u2028 \".replace(/\\s+/, \"-\"), \"-x-\");" = false := by kernel_rfl

theorem excluded_star : accepted "assert.sameValue(\"\\u2003x\\u2028 \".replace(/\\s*/g, \"-\"), \"-x-\");" = false := by kernel_rfl

theorem excluded_escaped : accepted "assert.sameValue(\"\\u2003x\\u2028 \".replace(/\\\\s+/g, \"-\"), \"-x-\");" = false := by kernel_rfl

theorem excluded_all : accepted "assert.sameValue(\"\\u2003x\\u2028 \".replaceAll(/\\s+/g, \"-\"), \"-x-\");" = false := by kernel_rfl

theorem excluded_message : accepted "var ch = String.fromCharCode(0xFEFF);\nassert.sameValue(ch.replace(/\\S+/g, \"Q\"), \"\\uFEFF\", f());" = false := by kernel_rfl

theorem excluded_tail : accepted "assert.sameValue(\"\\u2003x\\u2028 \".replace(/\\s+/g, \"-\"), \"-x-\");\nthis.x = 1;" = false := by kernel_rfl

theorem excluded_empty : accepted "var k=String.fromCharCode(9);" = false := by kernel_rfl

end JsProof.Test262.RegExpSpace.Boundary

#print axioms JsProof.Test262.RegExpSpace.Boundary.excluded_different
#print axioms JsProof.Test262.RegExpSpace.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSpace.Boundary.excluded_assertion
#print axioms JsProof.Test262.RegExpSpace.Boundary.excluded_overflow
#print axioms JsProof.Test262.RegExpSpace.Boundary.excluded_big
#print axioms JsProof.Test262.RegExpSpace.Boundary.excluded_point
#print axioms JsProof.Test262.RegExpSpace.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpSpace.Boundary.excluded_nonglobal
#print axioms JsProof.Test262.RegExpSpace.Boundary.excluded_star
#print axioms JsProof.Test262.RegExpSpace.Boundary.excluded_escaped
#print axioms JsProof.Test262.RegExpSpace.Boundary.excluded_all
#print axioms JsProof.Test262.RegExpSpace.Boundary.excluded_message
#print axioms JsProof.Test262.RegExpSpace.Boundary.excluded_tail
#print axioms JsProof.Test262.RegExpSpace.Boundary.excluded_empty
