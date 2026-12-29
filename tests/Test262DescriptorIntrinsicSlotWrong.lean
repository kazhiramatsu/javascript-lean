import Test262DescriptorIntrinsicSlot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorIntrinsicSlot.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DescriptorIntrinsicSlot.lexAll s | none
  let c ← DescriptorIntrinsicSlot.parse ts
  return DescriptorIntrinsicSlot.check false c

theorem wrong_initial : checked r#"Object.defineProperty(Math,'step',{value:4,configurable:true});var ok=Math.hasOwnProperty('step')&&Math.step===6;Object.defineProperties(Math,{step:{value:6}});assert(ok);assert.sameValue(Math.step,6);"# = some false := by kernel_rfl
theorem wrong_result : checked r#"Object.defineProperty(Math,'step',{value:4,configurable:true});var ok=Math.hasOwnProperty('step')&&Math.step===4;Object.defineProperties(Math,{step:{value:6}});assert(ok);assert.sameValue(Math.step,4);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorIntrinsicSlot.Wrong.wrong_initial
#print axioms JsProof.Test262.DescriptorIntrinsicSlot.Wrong.wrong_result

end JsProof.Test262.DescriptorIntrinsicSlot.Wrong
