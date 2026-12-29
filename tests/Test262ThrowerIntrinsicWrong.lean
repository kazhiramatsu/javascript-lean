import Test262ThrowerIntrinsic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowerIntrinsic.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := ThrowerIntrinsic.lexAll s | none
  let p ← ThrowerIntrinsic.parse ts
  return ThrowerIntrinsic.check m helper p

theorem wrong_gap : checked .both false r#"var keys=Object.getOwnPropertyNames(Function.prototype);var a=keys.indexOf("length");var b=keys.indexOf("name");assert(a>=0&&b===a+2);"# = some false := by kernel_rfl
theorem wrong_identity : checked .both false r#"var poison = Object.getOwnPropertyDescriptor(function(){"use strict";return arguments;}(),"callee").get;function read(arg=0){return arguments;}var fields=Object.getOwnPropertyDescriptor(read(),"callee");assert.notSameValue(poison,fields.get);assert.sameValue(poison,fields.set);"# = some false := by kernel_rfl
theorem wrong_type : checked .both false r#"var poison = Object.getOwnPropertyDescriptor(function(){"use strict";return arguments;}(),"callee").get;assert.throws(Test262Error,function(){poison();});"# = some false := by kernel_rfl
theorem wrong_extensibility : checked .both false r#"var poison = Object.getOwnPropertyDescriptor(function(){"use strict";return arguments;}(),"callee").get;assert.sameValue(Object.isExtensible(poison),true);"# = some false := by kernel_rfl
theorem configurable_name : checked .both true r#"var poison = Object.getOwnPropertyDescriptor(function(){"use strict";return arguments;}(),"callee").get;verifyProperty(poison,"name",{value:"",writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ThrowerIntrinsic.Wrong.wrong_gap
#print axioms JsProof.Test262.ThrowerIntrinsic.Wrong.wrong_identity
#print axioms JsProof.Test262.ThrowerIntrinsic.Wrong.wrong_type
#print axioms JsProof.Test262.ThrowerIntrinsic.Wrong.wrong_extensibility
#print axioms JsProof.Test262.ThrowerIntrinsic.Wrong.configurable_name
end JsProof.Test262.ThrowerIntrinsic.Wrong
