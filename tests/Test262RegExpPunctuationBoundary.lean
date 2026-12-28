import Test262RegExpPunctuation
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpPunctuation.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_digit : accepted "var bag = \"1\";\nfor (var index = 0; index < bag.length; ++index) {\n  var result = new RegExp(\"\\\\\" + bag[index], \"g\").exec(bag);\n  assert.notSameValue(result, null, \"wanted \" + bag[index]);\n  assert.sameValue(result[0], bag[index]);\n}" = false := by kernel_rfl

theorem excluded_identifier : accepted "var bag = \"_\";\nfor (var index = 0; index < bag.length; ++index) {\n  var result = new RegExp(\"\\\\\" + bag[index], \"g\").exec(bag);\n  assert.notSameValue(result, null, \"wanted \" + bag[index]);\n  assert.sameValue(result[0], bag[index]);\n}" = false := by kernel_rfl

theorem excluded_letter : accepted "var bag = \"x\";\nfor (var index = 0; index < bag.length; ++index) {\n  var result = new RegExp(\"\\\\\" + bag[index], \"g\").exec(bag);\n  assert.notSameValue(result, null, \"wanted \" + bag[index]);\n  assert.sameValue(result[0], bag[index]);\n}" = false := by kernel_rfl

theorem excluded_not_ascii : accepted "var bag = \"ç\";\nfor (var index = 0; index < bag.length; ++index) {\n  var result = new RegExp(\"\\\\\" + bag[index], \"g\").exec(bag);\n  assert.notSameValue(result, null, \"wanted \" + bag[index]);\n  assert.sameValue(result[0], bag[index]);\n}" = false := by kernel_rfl

theorem excluded_line : accepted "var bag = \"\\n\";\nfor (var index = 0; index < bag.length; ++index) {\n  var result = new RegExp(\"\\\\\" + bag[index], \"g\").exec(bag);\n  assert.notSameValue(result, null, \"wanted \" + bag[index]);\n  assert.sameValue(result[0], bag[index]);\n}" = false := by kernel_rfl

theorem excluded_flags : accepted "var bag = \"*.?\";\nfor (var index = 0; index < bag.length; ++index) {\n  var result = new RegExp(\"\\\\\" + bag[index], \"gu\").exec(bag);\n  assert.notSameValue(result, null, \"wanted \" + bag[index]);\n  assert.sameValue(result[0], bag[index]);\n}" = false := by kernel_rfl

theorem excluded_prefix : accepted "var bag = \"*.?\";\nfor (var index = 0; index < bag.length; ++index) {\n  var result = new RegExp(\"\" + bag[index], \"g\").exec(bag);\n  assert.notSameValue(result, null, \"wanted \" + bag[index]);\n  assert.sameValue(result[0], bag[index]);\n}" = false := by kernel_rfl

theorem excluded_same : accepted "var bag = \"*.?\";\nfor (var index = 0; index < bag.length; ++index) {\n  var result = new RegExp(\"\\\\\" + bag[index], \"g\").exec(bag);\n  assert.sameValue(result, null, \"wanted \" + bag[index]);\n  assert.sameValue(result[0], bag[index]);\n}" = false := by kernel_rfl

theorem excluded_supplied : accepted "var bag = \"*.?\";\nfor (var index = 0; index < bag.length; ++index) {\n  var result = new RegExp(\"\\\\\" + bag[index], \"g\").exec(bag);\n  assert.notSameValue(result, null, \"wanted \" + bag[index]);\n  assert.sameValue(result[1], bag[index]);\n}" = false := by kernel_rfl

theorem excluded_array : accepted "var bag = \"*.?\";\nfor (var index = 0; index < bag.length; ++index) {\n  var bag = new RegExp(\"\\\\\" + bag[index], \"g\").exec(bag);\n  assert.notSameValue(bag, null, \"wanted \" + bag[index]);\n  assert.sameValue(bag[0], bag[index]);\n}" = false := by kernel_rfl

theorem excluded_shadow : accepted "var bag = \"*.?\";\nfor (var index = 0; index < bag.length; ++index) {\n  var RegExp = new RegExp(\"\\\\\" + bag[index], \"g\").exec(bag);\n  assert.notSameValue(RegExp, null, \"wanted \" + bag[index]);\n  assert.sameValue(RegExp[0], bag[index]);\n}" = false := by kernel_rfl

theorem excluded_different : accepted "var bag = \"*.?\";\nfor (var index = 0; index < bag.length; ++index) {\n  var result = new RegExp(\"\\\\\" + bag[index], \"g\").exec(result);\n  assert.notSameValue(result, null, \"wanted \" + bag[index]);\n  assert.sameValue(result[0], bag[index]);\n}" = false := by kernel_rfl

theorem excluded_message : accepted "var bag = \"*.?\";\nfor (var index = 0; index < bag.length; ++index) {\n  var result = new RegExp(\"\\\\\" + bag[index], \"g\").exec(bag);\n  assert.notSameValue(result, null, \"wanted \" + bag[0]);\n  assert.sameValue(result[0], bag[index]);\n}" = false := by kernel_rfl

theorem excluded_suffix : accepted "var bag = \"*.?\";\nfor (var index = 0; index < bag.length; ++index) {\n  var result = new RegExp(\"\\\\\" + bag[index], \"g\").exec(bag);\n  assert.notSameValue(result, null, \"wanted \" + bag[index]);\n  assert.sameValue(result[0], bag[index]);\n};" = false := by kernel_rfl

end JsProof.Test262.RegExpPunctuation.Boundary

#print axioms JsProof.Test262.RegExpPunctuation.Boundary.excluded_digit
#print axioms JsProof.Test262.RegExpPunctuation.Boundary.excluded_identifier
#print axioms JsProof.Test262.RegExpPunctuation.Boundary.excluded_letter
#print axioms JsProof.Test262.RegExpPunctuation.Boundary.excluded_not_ascii
#print axioms JsProof.Test262.RegExpPunctuation.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpPunctuation.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpPunctuation.Boundary.excluded_prefix
#print axioms JsProof.Test262.RegExpPunctuation.Boundary.excluded_same
#print axioms JsProof.Test262.RegExpPunctuation.Boundary.excluded_supplied
#print axioms JsProof.Test262.RegExpPunctuation.Boundary.excluded_array
#print axioms JsProof.Test262.RegExpPunctuation.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpPunctuation.Boundary.excluded_different
#print axioms JsProof.Test262.RegExpPunctuation.Boundary.excluded_message
#print axioms JsProof.Test262.RegExpPunctuation.Boundary.excluded_suffix
