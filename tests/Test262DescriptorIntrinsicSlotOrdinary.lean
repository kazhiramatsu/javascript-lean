import Test262DescriptorIntrinsicSlot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorIntrinsicSlot.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DescriptorIntrinsicSlot.lexAll s | none
  let c ← DescriptorIntrinsicSlot.parse ts
  return DescriptorIntrinsicSlot.check false c

theorem preserve : checked r#"Object.defineProperty(Math,'step',{value:4,configurable:true});var ok=Math.hasOwnProperty('step')&&Math.step===4;Object.defineProperties(Math,{step:{value:6}});assert(ok);assert.sameValue(Math.step,6);"# = some true := by kernel_rfl
theorem absent_name : checked r#"var d=Object.getOwnPropertyDescriptor(Function,"newSlot");assert.sameValue(d,undefined);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorIntrinsicSlot.Ordinary.preserve
#print axioms JsProof.Test262.DescriptorIntrinsicSlot.Ordinary.absent_name

end JsProof.Test262.DescriptorIntrinsicSlot.Ordinary
