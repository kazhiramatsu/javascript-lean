import Test262DescriptorView
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorView.Helper

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorView.parse ts
  return DescriptorView.check m helper p

theorem helper_bool : checked .both true r#"var target = {}; var src = new Boolean(false); src.enumerable = true; Object.defineProperty(target,"x",src); verifyProperty(target,"x",{value:undefined,writable:false,enumerable:true,configurable:false});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorView.Helper.helper_bool

end JsProof.Test262.DescriptorView.Helper
