import Test262RegExpEscapeType
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpEscapeType.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_no_probe : accepted "assert.throws(TypeError,function(){RegExp.escape(0);},'typed');" = false := by kernel_rfl

theorem excluded_no_throws : accepted "assert.sameValue(typeof RegExp.escape,'function');" = false := by kernel_rfl

theorem excluded_name : accepted "assert.sameValue(typeof RegExp.ignoreCase,'function');assert.throws(TypeError,function(){RegExp.escape(0);},'typed');" = false := by kernel_rfl

theorem excluded_error : accepted "assert.sameValue(typeof RegExp.escape,'function');assert.throws(SyntaxError,function(){RegExp.escape(0);},'typed');" = false := by kernel_rfl

theorem excluded_callback : accepted "assert.sameValue(typeof RegExp.escape,'function');assert.throws(TypeError,async function(){RegExp.escape({});},'typed');" = false := by kernel_rfl

theorem excluded_thrown : accepted "assert.sameValue(typeof RegExp.escape,'function');assert.throws(TypeError,function(){throw RegExp.escape(0);},'typed');" = false := by kernel_rfl

theorem excluded_shadow : accepted "assert.sameValue(typeof RegExp.escape,'function');assert.throws(TypeError,function(RegExp){RegExp.escape(1);},'typed');" = false := by kernel_rfl

theorem excluded_side_effect : accepted "assert.sameValue(typeof RegExp.escape,'function');assert.throws(TypeError,function(){RegExp.escape(obj());},'typed');" = false := by kernel_rfl

theorem excluded_tail : accepted "assert.sameValue(typeof RegExp.escape,'function');assert.throws(TypeError,function(){RegExp.escape(0);},'typed');x();" = false := by kernel_rfl

theorem excluded_wrapper : accepted "assert.sameValue(typeof RegExp.escape,'function');assert.throws(TypeError,function(){RegExp.escape(String('x'));},'typed');" = false := by kernel_rfl

end JsProof.Test262.RegExpEscapeType.Boundary

#print axioms JsProof.Test262.RegExpEscapeType.Boundary.excluded_no_probe
#print axioms JsProof.Test262.RegExpEscapeType.Boundary.excluded_no_throws
#print axioms JsProof.Test262.RegExpEscapeType.Boundary.excluded_name
#print axioms JsProof.Test262.RegExpEscapeType.Boundary.excluded_error
#print axioms JsProof.Test262.RegExpEscapeType.Boundary.excluded_callback
#print axioms JsProof.Test262.RegExpEscapeType.Boundary.excluded_thrown
#print axioms JsProof.Test262.RegExpEscapeType.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpEscapeType.Boundary.excluded_side_effect
#print axioms JsProof.Test262.RegExpEscapeType.Boundary.excluded_tail
#print axioms JsProof.Test262.RegExpEscapeType.Boundary.excluded_wrapper
