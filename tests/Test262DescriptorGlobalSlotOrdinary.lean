import Test262DescriptorGlobalSlot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorGlobalSlot.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DescriptorGlobalSlot.lexAll s | none
  let c ← DescriptorGlobalSlot.parse ts
  return DescriptorGlobalSlot.check false c

theorem global_identity : checked r#"var pack={};Object.defineProperty(pack,'world',{value:this});var record=Object.getOwnPropertyDescriptor(pack,'world');assert.sameValue(pack.world,this);assert.sameValue(record.value,this);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorGlobalSlot.Ordinary.global_identity

end JsProof.Test262.DescriptorGlobalSlot.Ordinary
