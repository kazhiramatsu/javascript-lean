import Test262DescriptorReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorReceiver.Helper

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorReceiver.parse ts
  return DescriptorReceiver.check m helper p

theorem flag : checked .both true r#"var box={}; this.writable=false; Object.defineProperties(box,{prop:this}); verifyProperty(box,'prop',{writable:false});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorReceiver.Helper.flag
end JsProof.Test262.DescriptorReceiver.Helper
