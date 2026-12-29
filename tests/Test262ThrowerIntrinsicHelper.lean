import Test262ThrowerIntrinsic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowerIntrinsic.Helper

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := ThrowerIntrinsic.lexAll s | none
  let p ← ThrowerIntrinsic.parse ts
  return ThrowerIntrinsic.check m helper p

theorem anonymous_name : checked .both true r#"var poison = Object.getOwnPropertyDescriptor(function(){"use strict";return arguments;}(),"callee").get;verifyProperty(poison,"name",{value:"",writable:false,enumerable:false,configurable:false});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ThrowerIntrinsic.Helper.anonymous_name
end JsProof.Test262.ThrowerIntrinsic.Helper
