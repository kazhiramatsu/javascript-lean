import Test262NumberRange
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberRange.Helper

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := NumberRange.lexAll s | none
  let p ← NumberRange.parse ts
  return NumberRange.check m helper p

theorem first_above : checked .both true r#"assert(Number.EPSILON>0);assert(Number.EPSILON<0.01);verifyProperty(Number,"EPSILON",{writable:false,enumerable:false,configurable:false,});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.NumberRange.Helper.first_above
end JsProof.Test262.NumberRange.Helper
