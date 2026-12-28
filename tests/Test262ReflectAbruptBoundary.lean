import Test262ReflectAbrupt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReflectAbrupt.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (ReflectAbrupt.parse ts).isSome

theorem excluded_line_break : admitted r#"var poison = { toString: function(){ throw
new Test262Error(); } }; assert.throws(TypeError, function(){ Reflect.defineProperty(false, poison); });"# = false := by kernel_rfl
theorem excluded_intrinsic_shadow : admitted r#"var Reflect = { toString: function(){ throw new Test262Error(); } }; assert.throws(TypeError, function(){ Reflect.defineProperty(false, Reflect); });"# = false := by kernel_rfl
theorem excluded_alternate_error : admitted r#"var poison = { toString: function(){ throw new RangeError(); } }; assert.throws(TypeError, function(){ Reflect.defineProperty(false, poison); });"# = false := by kernel_rfl
theorem excluded_wrong_method : admitted r#"assert.throws(TypeError, function(){ Reflect.removeProperty(Symbol('x'), 'p'); });assert.throws(TypeError, function(){ Reflect.set(12n, 'z', 0); });"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var poison = { toString: function(){ throw new Test262Error(); } }; assert.throws(TypeError, function(){ Reflect.defineProperty(false, poison); }); poison.toString = null;"# = false := by kernel_rfl
theorem excluded_arguments : admitted r#"var poison = { toString: function(){ throw new Test262Error(); } }; assert.throws(TypeError, function(){ Reflect.defineProperty(getFlag(), poison); });"# = false := by kernel_rfl

#print axioms JsProof.Test262.ReflectAbrupt.Boundary.excluded_line_break
#print axioms JsProof.Test262.ReflectAbrupt.Boundary.excluded_intrinsic_shadow
#print axioms JsProof.Test262.ReflectAbrupt.Boundary.excluded_alternate_error
#print axioms JsProof.Test262.ReflectAbrupt.Boundary.excluded_wrong_method
#print axioms JsProof.Test262.ReflectAbrupt.Boundary.excluded_trailing
#print axioms JsProof.Test262.ReflectAbrupt.Boundary.excluded_arguments
end JsProof.Test262.ReflectAbrupt.Boundary
