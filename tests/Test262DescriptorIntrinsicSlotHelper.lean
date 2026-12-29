import Test262DescriptorIntrinsicSlot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorIntrinsicSlot.Helper

private def checked (s : String) : Option Bool := do
  let .ok ts := DescriptorIntrinsicSlot.lexAll s | none
  let c ← DescriptorIntrinsicSlot.parse ts
  return DescriptorIntrinsicSlot.check true c

theorem cleanup : checked r#"try{Object.defineProperty(JSON,'probe',{value:5,configurable:true});verifyProperty(JSON,'probe',{value:5,enumerable:false,writable:false,configurable:true});}finally{delete JSON.probe;}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorIntrinsicSlot.Helper.cleanup

end JsProof.Test262.DescriptorIntrinsicSlot.Helper
