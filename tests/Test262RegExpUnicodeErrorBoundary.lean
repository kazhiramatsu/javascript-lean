import Test262RegExpUnicodeError
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpUnicodeError.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_legacy : accepted "assert.throws(SyntaxError,function(){RegExp(\"\\\\u\",\"\");},\"syntax\");" = false := by kernel_rfl

theorem excluded_sets : accepted "assert.throws(SyntaxError,function(){RegExp(\"-\",\"v\");},\"syntax\");" = false := by kernel_rfl

theorem excluded_combined : accepted "assert.throws(SyntaxError,function(){RegExp(\"\\\\1\",\"gu\");},\"syntax\");" = false := by kernel_rfl

theorem excluded_type : accepted "assert.throws(TypeError,function(){RegExp(\"+\",\"u\");},\"syntax\");" = false := by kernel_rfl

theorem excluded_shadow : accepted "assert.throws(SyntaxError,function(RegExp){RegExp(\"+\",\"u\");},\"syntax\");" = false := by kernel_rfl

theorem excluded_function : accepted "assert.throws(SyntaxError,async function(){RegExp(\"+\",\"u\");},\"syntax\");" = false := by kernel_rfl

theorem excluded_scope : accepted "assert.throws(SyntaxError,function(){const x=RegExp(\"+\",\"u\");},\"syntax\");" = false := by kernel_rfl

theorem excluded_caught : accepted "assert.throws(SyntaxError,function(){try{RegExp(\"+\",\"u\");}catch(e){}},\"syntax\");" = false := by kernel_rfl

theorem excluded_indirect : accepted "assert.throws(SyntaxError,function(){RegExp(source,\"u\");},\"syntax\");" = false := by kernel_rfl

theorem excluded_eval : accepted "assert.throws(SyntaxError,function(){eval(\"+\",\"u\");},\"syntax\");" = false := by kernel_rfl

theorem excluded_extra : accepted "assert.throws(SyntaxError,function(){RegExp(\"+\",\"u\");},\"syntax\");observe();" = false := by kernel_rfl

end JsProof.Test262.RegExpUnicodeError.Boundary

#print axioms JsProof.Test262.RegExpUnicodeError.Boundary.excluded_legacy
#print axioms JsProof.Test262.RegExpUnicodeError.Boundary.excluded_sets
#print axioms JsProof.Test262.RegExpUnicodeError.Boundary.excluded_combined
#print axioms JsProof.Test262.RegExpUnicodeError.Boundary.excluded_type
#print axioms JsProof.Test262.RegExpUnicodeError.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpUnicodeError.Boundary.excluded_function
#print axioms JsProof.Test262.RegExpUnicodeError.Boundary.excluded_scope
#print axioms JsProof.Test262.RegExpUnicodeError.Boundary.excluded_caught
#print axioms JsProof.Test262.RegExpUnicodeError.Boundary.excluded_indirect
#print axioms JsProof.Test262.RegExpUnicodeError.Boundary.excluded_eval
#print axioms JsProof.Test262.RegExpUnicodeError.Boundary.excluded_extra
