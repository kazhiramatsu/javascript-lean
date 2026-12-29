import Test262GlobalConstructor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalConstructor.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := GlobalConstructor.lexAll s | return false
  return (GlobalConstructor.parse ts).isSome

theorem excluded_newline : admitted r#"assert.sameValue(isConstructor(eval),false);assert.throws(TypeError,()
=>{new eval('');});"# = false := by kernel_rfl
theorem excluded_other : admitted r#"assert.sameValue(isConstructor(isNaN),false);assert.throws(TypeError,()=>{new isFinite(1);});"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"assert.sameValue(isConstructor(Unknown),true);new Unknown();"# = false := by kernel_rfl
theorem excluded_non_iterable : admitted r#"assert.sameValue(isConstructor(AggregateError),true);new AggregateError(1);"# = false := by kernel_rfl
theorem excluded_dynamic_body : admitted r#"assert.sameValue(isConstructor(Function),true);new Function('return 1;');"# = false := by kernel_rfl
theorem excluded_negative : admitted r#"assert.sameValue(isConstructor(ArrayBuffer),true);new ArrayBuffer(-1);"# = false := by kernel_rfl
theorem excluded_unknown_regexp : admitted r#"assert.sameValue(isConstructor(RegExp),true);new RegExp('[');"# = false := by kernel_rfl
theorem excluded_bad_argument : admitted r#"assert.sameValue(isConstructor(parseInt),false);assert.throws(TypeError,()=>{new parseInt(x++);});"# = false := by kernel_rfl
theorem excluded_missing_attempt : admitted r#"assert.sameValue(isConstructor(Boolean),true);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"assert.sameValue(isConstructor(Number),true);new Number();foo();"# = false := by kernel_rfl

#print axioms JsProof.Test262.GlobalConstructor.Boundary.excluded_newline
#print axioms JsProof.Test262.GlobalConstructor.Boundary.excluded_other
#print axioms JsProof.Test262.GlobalConstructor.Boundary.excluded_unknown
#print axioms JsProof.Test262.GlobalConstructor.Boundary.excluded_non_iterable
#print axioms JsProof.Test262.GlobalConstructor.Boundary.excluded_dynamic_body
#print axioms JsProof.Test262.GlobalConstructor.Boundary.excluded_negative
#print axioms JsProof.Test262.GlobalConstructor.Boundary.excluded_unknown_regexp
#print axioms JsProof.Test262.GlobalConstructor.Boundary.excluded_bad_argument
#print axioms JsProof.Test262.GlobalConstructor.Boundary.excluded_missing_attempt
#print axioms JsProof.Test262.GlobalConstructor.Boundary.excluded_trailing
end JsProof.Test262.GlobalConstructor.Boundary
