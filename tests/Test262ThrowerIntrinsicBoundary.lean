import Test262ThrowerIntrinsic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowerIntrinsic.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ThrowerIntrinsic.lexAll s | return false
  return (ThrowerIntrinsic.parse ts).isSome

theorem excluded_use_after_return : admitted r#"var poison = Object.getOwnPropertyDescriptor(function(){"use strict";return
arguments;}(),"callee").get;assert.throws(TypeError,function(){poison();});"# = false := by kernel_rfl
theorem excluded_fake_directive : admitted r#"var poison = Object.getOwnPropertyDescriptor(function(){"use\x20strict";return arguments;}(),"callee").get;assert.throws(TypeError,function(){poison();});"# = false := by kernel_rfl
theorem excluded_mixed_receiver : admitted r#"var poison = Object.getOwnPropertyDescriptor(function(){"use strict";return arguments;}(),"callee").get;assert.throws(TypeError,function(){other();});"# = false := by kernel_rfl
theorem excluded_shadow_var : admitted r#"var Object=Object.getOwnPropertyNames(Function.prototype);var a=Object.indexOf("length");var b=Object.indexOf("name");assert(a>=0&&b===a+1);"# = false := by kernel_rfl
theorem excluded_stale_alias : admitted r#"var poison = Object.getOwnPropertyDescriptor(function(){"use strict";return arguments;}(),"callee").get;function read(arg=0){return arguments;}var fields=Object.getOwnPropertyDescriptor(read(),"callee");assert.sameValue(poison,fields.get);assert.sameValue(poison,read.set);"# = false := by kernel_rfl
theorem excluded_extra_statement : admitted r#"var poison = Object.getOwnPropertyDescriptor(function(){"use strict";return arguments;}(),"callee").get;assert.sameValue(Object.isFrozen(poison),true);poison();"# = false := by kernel_rfl
theorem excluded_separated : admitted r#"var keys=Object.getOwnPropertyNames(Function.prototype);var a=keys.indexOf("length");var b=keys.indexOf("name");assert(a> =0&&b===a+1);"# = false := by kernel_rfl
theorem excluded_mapped : admitted r#"var poison = Object.getOwnPropertyDescriptor(function(){"use strict";return arguments;}(),"callee").get;function read(){return arguments;}var fields=Object.getOwnPropertyDescriptor(read(),"callee");assert.sameValue(poison,fields.get);assert.sameValue(poison,fields.set);"# = false := by kernel_rfl
theorem excluded_wrong_owner : admitted r#"var keys=Object.getOwnPropertyNames(Object.prototype);var a=keys.indexOf("length");var b=keys.indexOf("name");assert(a>=0&&b===a+1);"# = false := by kernel_rfl

#print axioms JsProof.Test262.ThrowerIntrinsic.Boundary.excluded_use_after_return
#print axioms JsProof.Test262.ThrowerIntrinsic.Boundary.excluded_fake_directive
#print axioms JsProof.Test262.ThrowerIntrinsic.Boundary.excluded_mixed_receiver
#print axioms JsProof.Test262.ThrowerIntrinsic.Boundary.excluded_shadow_var
#print axioms JsProof.Test262.ThrowerIntrinsic.Boundary.excluded_stale_alias
#print axioms JsProof.Test262.ThrowerIntrinsic.Boundary.excluded_extra_statement
#print axioms JsProof.Test262.ThrowerIntrinsic.Boundary.excluded_separated
#print axioms JsProof.Test262.ThrowerIntrinsic.Boundary.excluded_mapped
#print axioms JsProof.Test262.ThrowerIntrinsic.Boundary.excluded_wrong_owner
end JsProof.Test262.ThrowerIntrinsic.Boundary
