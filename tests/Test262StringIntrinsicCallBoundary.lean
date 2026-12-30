import Test262StringIntrinsicCall
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringIntrinsicCall.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringIntrinsicCall.lexAll s | return false
  return (StringIntrinsicCall.parse ts).isSome

theorem excluded_empty : admitted r#""# = false := by kernel_rfl
theorem excluded_other_error : admitted r#"assert.throws(RangeError,function(){String.prototype.toString.call({});});"# = false := by kernel_rfl
theorem excluded_global : admitted r#"assert.throws(TypeError,function(){String.prototype.toString.call([]);});var String;"# = false := by kernel_rfl
theorem excluded_proxy : admitted r#"assert.throws(TypeError,function(){String.prototype.toString.call(new Proxy({}, {}));});"# = false := by kernel_rfl
theorem excluded_callback : admitted r#"assert.throws(TypeError,function(){f();String.prototype.toString.call(null);});"# = false := by kernel_rfl
theorem excluded_other_method : admitted r#"assert.throws(TypeError,function(){String.prototype.charCodeAt.call(null);});"# = false := by kernel_rfl
theorem excluded_actual_arg : admitted r#"assert.throws(TypeError,function(){String.prototype.toString.call(false,true);});"# = false := by kernel_rfl
theorem excluded_hole : admitted r#"assert.throws(TypeError,function(){String.prototype.toString.call([,]);});"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"assert.throws(TypeError,function(){String.prototype.toString.call();});"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringIntrinsicCall.Boundary.excluded_empty
#print axioms JsProof.Test262.StringIntrinsicCall.Boundary.excluded_other_error
#print axioms JsProof.Test262.StringIntrinsicCall.Boundary.excluded_global
#print axioms JsProof.Test262.StringIntrinsicCall.Boundary.excluded_proxy
#print axioms JsProof.Test262.StringIntrinsicCall.Boundary.excluded_callback
#print axioms JsProof.Test262.StringIntrinsicCall.Boundary.excluded_other_method
#print axioms JsProof.Test262.StringIntrinsicCall.Boundary.excluded_actual_arg
#print axioms JsProof.Test262.StringIntrinsicCall.Boundary.excluded_hole
#print axioms JsProof.Test262.StringIntrinsicCall.Boundary.excluded_missing

end JsProof.Test262.StringIntrinsicCall.Boundary
