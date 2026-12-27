import Test262StringEntrance
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringEntrance.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_receiver : accepted "var token=Symbol('x');assert.throws(TypeError,function(){String.prototype.toUpperCase.call(other);});" = false := by kernel_rfl

theorem excluded_shadow : accepted "var arguments=Symbol('x');assert.throws(TypeError,function(){String.prototype.toUpperCase.call(arguments);});" = false := by kernel_rfl

theorem excluded_object : accepted "var Symbol=Symbol('x');assert.throws(TypeError,function(){String.prototype.toUpperCase.call(Symbol);});" = false := by kernel_rfl

theorem excluded_extra : accepted "assert.throws(RangeError,function(){'abc'.normalize('NFC','bad');});" = false := by kernel_rfl

theorem excluded_mixed : accepted "assert.throws(RangeError,function(){'abc'.normalize('bad');});assert.throws(TypeError,function(){String.prototype.toLowerCase.call(Symbol());});" = false := by kernel_rfl

theorem excluded_pattern : accepted "assert.throws(TypeError,function(){String.prototype.replace.call('ab',Symbol());});" = false := by kernel_rfl

theorem excluded_unrelated : accepted "assert.throws(TypeError,function(){String.prototype.slice.call(Symbol());});" = false := by kernel_rfl

theorem excluded_locale : accepted "assert.throws(TypeError,function(){String.prototype.toLocaleLowerCase.call(Symbol());});" = false := by kernel_rfl

theorem excluded_unknown_error : accepted "assert.throws(EvalError,function(){'abc'.normalize('a');});" = false := by kernel_rfl

theorem excluded_lexical : accepted "assert.throws(TypeError,function(){String.prototype.normalize.call({valueOf:1,valueOf:2});});" = false := by kernel_rfl

theorem excluded_self : accepted "var o=o;assert.throws(RangeError,function(){'abc'.normalize(o);});" = false := by kernel_rfl

theorem excluded_tail : accepted "var token=Symbol('x');assert.throws(TypeError,function(){String.prototype.toUpperCase.call(token);});f();" = false := by kernel_rfl

end JsProof.Test262.StringEntrance.Boundary

#print axioms JsProof.Test262.StringEntrance.Boundary.excluded_receiver
#print axioms JsProof.Test262.StringEntrance.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringEntrance.Boundary.excluded_object
#print axioms JsProof.Test262.StringEntrance.Boundary.excluded_extra
#print axioms JsProof.Test262.StringEntrance.Boundary.excluded_mixed
#print axioms JsProof.Test262.StringEntrance.Boundary.excluded_pattern
#print axioms JsProof.Test262.StringEntrance.Boundary.excluded_unrelated
#print axioms JsProof.Test262.StringEntrance.Boundary.excluded_locale
#print axioms JsProof.Test262.StringEntrance.Boundary.excluded_unknown_error
#print axioms JsProof.Test262.StringEntrance.Boundary.excluded_lexical
#print axioms JsProof.Test262.StringEntrance.Boundary.excluded_self
#print axioms JsProof.Test262.StringEntrance.Boundary.excluded_tail
