import Test262RegExpGrid
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpGrid.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_target : accepted "var rows = [[\"\\r\",\"cr\"]];\nfor (var k=0; k<rows.length; x++) {\n var x=rows[k][0], y=rows[k][1];\n assert(!new RegExp(\"\\\\Z\").test(\"_\"+x));\n}" = false := by kernel_rfl

theorem excluded_postfix : accepted "var rows = [[\"\\r\",\"cr\"]];\nfor (var k=0; k<rows.length; k\n++) {\n var x=rows[k][0], y=rows[k][1];\n assert(!new RegExp(\"\\\\Z\").test(\"_\"+x));\n}" = false := by kernel_rfl

theorem excluded_comment : accepted "var rows = [[\"\\r\",\"cr\"]];\nfor (var k=0; k<rows.length; k/*\n*/++) {\n var x=rows[k][0], y=rows[k][1];\n assert(!new RegExp(\"\\\\Z\").test(\"_\"+x));\n}" = false := by kernel_rfl

theorem excluded_position : accepted "var rows = [[\"\\r\",\"cr\"]];\nfor (var k=0; k<rows.length; k++) {\n var x=rows[k][1], y=rows[k][1];\n assert(!new RegExp(\"\\\\Z\").test(\"_\"+x));\n}" = false := by kernel_rfl

theorem excluded_same : accepted "var rows = [[\"\\r\",\"cr\"]];\nfor (var k=0; k<rows.length; k++) {\n var x=rows[k][0], x=rows[k][1];\n assert(!new RegExp(\"\\\\Z\").test(\"_\"+x));\n}" = false := by kernel_rfl

theorem excluded_host : accepted "var RegExp = [[\"\\r\",\"cr\"]];\nfor (var k=0; k<RegExp.length; k++) {\n var x=RegExp[k][0], y=RegExp[k][1];\n assert(!new RegExp(\"\\\\Z\").test(\"_\"+x));\n}" = false := by kernel_rfl

theorem excluded_unbound : accepted "var rows = [[\"\\r\",\"cr\"]];\nfor (var k=0; k<rows.length; k++) {\n var x=rows[k][0], y=rows[k][1];\n assert(!new RegExp(\"\\\\Z\").test(\"_\"+bad));\n}" = false := by kernel_rfl

theorem excluded_upper : accepted "var rows = [[\"\\r\",\"cr\"]];\nfor (var k=0; k<=rows.length; k++) {\n var x=rows[k][0], y=rows[k][1];\n assert(!new RegExp(\"\\\\Z\").test(\"_\"+x));\n}" = false := by kernel_rfl

theorem excluded_suffix : accepted "var rows = [[\"\\r\",\"cr\"]];\nfor (var k=0; k<rows.length; k++) {\n var x=rows[k][0], y=rows[k][1];\n assert(!new RegExp(\"\\\\Z\").test(\"_\"+x));\n} var k=0;" = false := by kernel_rfl

theorem excluded_unicode : accepted "var rows = [[\"\\r\",\"cr\"]];\nfor (var k=0; k<rows.length; k++) {\n var x=rows[k][0], y=rows[k][1];\n assert(!new RegExp(\"\\\\Z\",\"u\").test(\"_\"+x));\n}" = false := by kernel_rfl

end JsProof.Test262.RegExpGrid.Boundary

#print axioms JsProof.Test262.RegExpGrid.Boundary.excluded_target
#print axioms JsProof.Test262.RegExpGrid.Boundary.excluded_postfix
#print axioms JsProof.Test262.RegExpGrid.Boundary.excluded_comment
#print axioms JsProof.Test262.RegExpGrid.Boundary.excluded_position
#print axioms JsProof.Test262.RegExpGrid.Boundary.excluded_same
#print axioms JsProof.Test262.RegExpGrid.Boundary.excluded_host
#print axioms JsProof.Test262.RegExpGrid.Boundary.excluded_unbound
#print axioms JsProof.Test262.RegExpGrid.Boundary.excluded_upper
#print axioms JsProof.Test262.RegExpGrid.Boundary.excluded_suffix
#print axioms JsProof.Test262.RegExpGrid.Boundary.excluded_unicode
