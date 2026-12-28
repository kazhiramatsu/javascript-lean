import Test262RegExpLegacyArray
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLegacyArray.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_side : accepted "var actual = /[\\141-\\143]+/.exec(\"Zbc\");\nvar expected = [\"bc\"]; expected.index = 1; expected.input = \"Zbc\";\nassert.sameValue(actual.length, expected.length); assert.sameValue(actual.index, expected.index); assert.sameValue(actual.input, expected.input);\nfor(var i=0; i < expected.length; i++) { assert.sameValue(actual[i], expected[i], \"item \" + call()); }" = false := by kernel_rfl

theorem excluded_shadow : accepted "var actual = /[\\141-\\143]+/.exec(\"Zbc\");\nvar expected = [\"bc\"]; expected.index = 1; expected.input = \"Zbc\";\nassert.sameValue(actual.length, expected.length); assert.sameValue(actual.index, expected.index); assert.sameValue(actual.input, expected.input);\nfor(var expected=0; i < expected.length; i++) { assert.sameValue(actual[i], expected[i], \"item \" + i); }" = false := by kernel_rfl

theorem excluded_reference : accepted "var actual = /[\\141-\\143]+/.exec(\"Zbc\");\nvar expected = [\"bc\"]; expected.index = 1; expected.input = \"Zbc\";\nassert.sameValue(actual.length, expected.length); assert.sameValue(actual.index, expected.index); assert.sameValue(actual.input, expected.input);\nfor(var i=0; i < expected.length; i++) { assert.sameValue(actual[i], expected[i], \"item \" + actual); }" = false := by kernel_rfl

theorem excluded_increment : accepted "var actual = /[\\141-\\143]+/.exec(\"Zbc\");\nvar expected = [\"bc\"]; expected.index = 1; expected.input = \"Zbc\";\nassert.sameValue(actual.length, expected.length); assert.sameValue(actual.index, expected.index); assert.sameValue(actual.input, expected.input);\nfor(var i=0; i < expected.length; i\n++) { assert.sameValue(actual[i], expected[i], \"item \" + i); }" = false := by kernel_rfl

theorem excluded_reversed : accepted "var actual = /[\\145-\\143]+/.exec(\"Zbc\");\nvar expected = [\"bc\"]; expected.index = 1; expected.input = \"Zbc\";\nassert.sameValue(actual.length, expected.length); assert.sameValue(actual.index, expected.index); assert.sameValue(actual.input, expected.input);\nfor(var i=0; i < expected.length; i++) { assert.sameValue(actual[i], expected[i], \"item \" + i); }" = false := by kernel_rfl

theorem excluded_column : accepted "var actual = /[\\141-\\143]+/.exec(\"Zbc\");\nvar expected = [\"bc\"]; expected.index = 1; expected.input = \"Zbc\";\nassert.sameValue(actual.length, expected.length); assert.sameValue(actual.index, expected.index); assert.sameValue(actual.input, expected.input);\nfor(var i=0; i < expected.length; i++) { assert.sameValue(actual[i], actual[i], \"item \" + i); }" = false := by kernel_rfl

end JsProof.Test262.RegExpLegacyArray.Boundary

#print axioms JsProof.Test262.RegExpLegacyArray.Boundary.excluded_side
#print axioms JsProof.Test262.RegExpLegacyArray.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpLegacyArray.Boundary.excluded_reference
#print axioms JsProof.Test262.RegExpLegacyArray.Boundary.excluded_increment
#print axioms JsProof.Test262.RegExpLegacyArray.Boundary.excluded_reversed
#print axioms JsProof.Test262.RegExpLegacyArray.Boundary.excluded_column
