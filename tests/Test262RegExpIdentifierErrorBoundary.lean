import Test262RegExpIdentifierError
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpIdentifierError.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_return_gap : accepted "assert.throws(SyntaxError, function() { return\nnew RegExp(\"(?<123>z)\", \"u\"); });" = false := by kernel_rfl

theorem excluded_return_comment : accepted "assert.throws(SyntaxError, function() { return /*\r\n*/new RegExp(\"(?<123>z)\", \"u\"); });" = false := by kernel_rfl

theorem excluded_callee : accepted "assert.throws(SyntaxError, function() { return new Mine(\"(?<123>z)\", \"u\"); });" = false := by kernel_rfl

theorem excluded_type : accepted "assert.throws(TypeError, function() { return new RegExp(\"(?<123>z)\", \"u\"); });" = false := by kernel_rfl

theorem excluded_args : accepted "assert.throws(SyntaxError, function() { return new RegExp(\"(?<123>z)\", \"u\", 1); });" = false := by kernel_rfl

theorem excluded_plain : accepted "assert.throws(SyntaxError, function() { return RegExp(\"(?<123>z)\", \"u\"); });" = false := by kernel_rfl

theorem excluded_body : accepted "assert.throws(SyntaxError, function() { x(); return new RegExp(\"(?<123>z)\", \"u\"); });" = false := by kernel_rfl

theorem excluded_effect : accepted "assert.throws(SyntaxError, function() { return new RegExp(\"(?<123>z)\", \"u\"); }); x();" = false := by kernel_rfl

theorem excluded_flags : accepted "assert.throws(SyntaxError, function() { return new RegExp(\"(?<123>z)\", \"g\"); });" = false := by kernel_rfl

theorem excluded_message : accepted "assert.throws(SyntaxError, function() { return new RegExp(\"(?<123>z)\", \"u\"); }, flag);" = false := by kernel_rfl

end JsProof.Test262.RegExpIdentifierError.Boundary

#print axioms JsProof.Test262.RegExpIdentifierError.Boundary.excluded_return_gap
#print axioms JsProof.Test262.RegExpIdentifierError.Boundary.excluded_return_comment
#print axioms JsProof.Test262.RegExpIdentifierError.Boundary.excluded_callee
#print axioms JsProof.Test262.RegExpIdentifierError.Boundary.excluded_type
#print axioms JsProof.Test262.RegExpIdentifierError.Boundary.excluded_args
#print axioms JsProof.Test262.RegExpIdentifierError.Boundary.excluded_plain
#print axioms JsProof.Test262.RegExpIdentifierError.Boundary.excluded_body
#print axioms JsProof.Test262.RegExpIdentifierError.Boundary.excluded_effect
#print axioms JsProof.Test262.RegExpIdentifierError.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpIdentifierError.Boundary.excluded_message
