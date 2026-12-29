import Test262DescriptorGlobalSlot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorGlobalSlot.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DescriptorGlobalSlot.lexAll s | none
  let c ← DescriptorGlobalSlot.parse ts
  return DescriptorGlobalSlot.check true c

theorem wrong_update : checked r#"Object.defineProperty(this,'shared',{value:4,writable:true,configurable:true});Object.defineProperties(this,{shared:{value:9}});verifyProperty(this,'shared',{value:4,writable:true,enumerable:false,configurable:true});delete this.shared;"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorGlobalSlot.Wrong.wrong_update

end JsProof.Test262.DescriptorGlobalSlot.Wrong
