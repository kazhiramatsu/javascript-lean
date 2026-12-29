import Test262ThrowerIntrinsic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowerIntrinsic.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := ThrowerIntrinsic.lexAll s | none
  let p ← ThrowerIntrinsic.parse ts
  return ThrowerIntrinsic.check m helper p

theorem default_parameter : checked .both false r#"var poison = Object.getOwnPropertyDescriptor(function(){"use strict";return arguments;}(),"callee").get;function read(arg=0){return arguments;}var fields=Object.getOwnPropertyDescriptor(read(),"callee");assert.sameValue(poison,fields.get);assert.sameValue(poison,fields.set);"# = some true := by kernel_rfl
theorem ordered_keys : checked .both false r#"var keys=Object.getOwnPropertyNames(Function.prototype);var a=keys.indexOf("length");var b=keys.indexOf("name");assert(a>=0&&b===a+1);"# = some true := by kernel_rfl
theorem always_throws : checked .both false r#"var poison = Object.getOwnPropertyDescriptor(function(){"use strict";return arguments;}(),"callee").get;assert.throws(TypeError,function(){poison();});"# = some true := by kernel_rfl
theorem closed_poison : checked .both false r#"var poison = Object.getOwnPropertyDescriptor(function(){"use strict";return arguments;}(),"callee").get;assert.sameValue(Object.isFrozen(poison),true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ThrowerIntrinsic.Ordinary.default_parameter
#print axioms JsProof.Test262.ThrowerIntrinsic.Ordinary.ordered_keys
#print axioms JsProof.Test262.ThrowerIntrinsic.Ordinary.always_throws
#print axioms JsProof.Test262.ThrowerIntrinsic.Ordinary.closed_poison
end JsProof.Test262.ThrowerIntrinsic.Ordinary
