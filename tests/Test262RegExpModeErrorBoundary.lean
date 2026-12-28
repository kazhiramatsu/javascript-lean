import Test262RegExpModeError
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpModeError.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_name : accepted "assert.throws(SyntaxError, function(){custom(\"(?i-i:q)\", \"\");}, \"invalid modifier\");" = false := by kernel_rfl

theorem excluded_shadow : accepted "assert.throws(SyntaxError, function(RegExp){RegExp(\"(?i-i:q)\", \"\");}, \"invalid modifier\");" = false := by kernel_rfl

theorem excluded_constructor : accepted "assert.throws(SyntaxError, function(){new RegExp(\"(?i-i:q)\", \"\");}, \"invalid modifier\");" = false := by kernel_rfl

theorem excluded_alias : accepted "assert.throws(TypeError, function(){RegExp(\"(?i-i:q)\", \"\");}, \"invalid modifier\");" = false := by kernel_rfl

theorem excluded_wrapper : accepted "assert.throws(SyntaxError, function(){return RegExp(\"(?i-i:q)\", \"\");}, \"invalid modifier\");" = false := by kernel_rfl

theorem excluded_option : accepted "assert.throws(SyntaxError, function(){RegExp(\"(?i-i:q)\", flags);}, \"invalid modifier\");" = false := by kernel_rfl

theorem excluded_subject : accepted "assert.throws(SyntaxError, function(){RegExp(pattern, \"\");}, \"invalid modifier\");" = false := by kernel_rfl

theorem excluded_tail : accepted "assert.throws(SyntaxError, function(){RegExp(\"(?i-i:q)\", \"\");}, \"invalid modifier\"); run();" = false := by kernel_rfl

theorem excluded_alternate : accepted "assert.throws(SyntaxError, function(){RegExp.call(\"(?i-i:q)\", \"\");}, \"invalid modifier\");" = false := by kernel_rfl

end JsProof.Test262.RegExpModeError.Boundary

#print axioms JsProof.Test262.RegExpModeError.Boundary.excluded_name
#print axioms JsProof.Test262.RegExpModeError.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpModeError.Boundary.excluded_constructor
#print axioms JsProof.Test262.RegExpModeError.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpModeError.Boundary.excluded_wrapper
#print axioms JsProof.Test262.RegExpModeError.Boundary.excluded_option
#print axioms JsProof.Test262.RegExpModeError.Boundary.excluded_subject
#print axioms JsProof.Test262.RegExpModeError.Boundary.excluded_tail
#print axioms JsProof.Test262.RegExpModeError.Boundary.excluded_alternate
