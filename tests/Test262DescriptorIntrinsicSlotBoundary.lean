import Test262DescriptorIntrinsicSlot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorIntrinsicSlot.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DescriptorIntrinsicSlot.lexAll s | return false
  return (DescriptorIntrinsicSlot.parse ts).isSome

theorem excluded_builtin : admitted r#"Object.defineProperty(Math,'sumPrecise',{value:4,configurable:true});var ok=Math.hasOwnProperty('sumPrecise')&&Math.sumPrecise===4;Object.defineProperties(Math,{sumPrecise:{value:6}});assert(ok);assert.sameValue(Math.sumPrecise,6);"# = false := by kernel_rfl
theorem excluded_constant : admitted r#"Object.defineProperty(Math,'PI',{value:4,configurable:true});var ok=Math.hasOwnProperty('PI')&&Math.PI===4;Object.defineProperties(Math,{PI:{value:6}});assert(ok);assert.sameValue(Math.PI,6);"# = false := by kernel_rfl
theorem excluded_extension : admitted r#"try{Object.defineProperty(JSON,'rawJSON',{value:5,configurable:true});verifyProperty(JSON,'rawJSON',{value:5,enumerable:false,writable:false,configurable:true});}finally{delete JSON.rawJSON;}"# = false := by kernel_rfl
theorem excluded_reserved : admitted r#"var d=Object.getOwnPropertyDescriptor(Function,"prototype");assert.sameValue(d,undefined);"# = false := by kernel_rfl
theorem excluded_swapped : admitted r#"Object.defineProperty(Math,'step',{value:4,configurable:true});var ok=Math.hasOwnProperty('step')&&Math.step===4;Object.defineProperties(JSON,{step:{value:6}});assert(ok);assert.sameValue(Math.step,6);"# = false := by kernel_rfl
theorem excluded_leak : admitted r#"try{Object.defineProperty(JSON,'probe',{value:5,configurable:true});verifyProperty(JSON,'probe',{value:5,enumerable:false,writable:false,configurable:true});}catch{delete JSON.probe;}"# = false := by kernel_rfl
theorem excluded_lost : admitted r#"try{Object.defineProperty(JSON,'probe',{value:5,configurable:true});verifyProperty(JSON,'probe',{value:5,enumerable:false,writable:false,configurable:true});}finally{delete JSON.missing;}"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"Object.defineProperty(Math,'step',{value:4,configurable:true});var ok=Math.hasOwnProperty('step')&&Math.step===4;Object.defineProperties(Math,{step:{value:6,value:7}});assert(ok);assert.sameValue(Math.step,6);"# = false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorIntrinsicSlot.Boundary.excluded_builtin
#print axioms JsProof.Test262.DescriptorIntrinsicSlot.Boundary.excluded_constant
#print axioms JsProof.Test262.DescriptorIntrinsicSlot.Boundary.excluded_extension
#print axioms JsProof.Test262.DescriptorIntrinsicSlot.Boundary.excluded_reserved
#print axioms JsProof.Test262.DescriptorIntrinsicSlot.Boundary.excluded_swapped
#print axioms JsProof.Test262.DescriptorIntrinsicSlot.Boundary.excluded_leak
#print axioms JsProof.Test262.DescriptorIntrinsicSlot.Boundary.excluded_lost
#print axioms JsProof.Test262.DescriptorIntrinsicSlot.Boundary.excluded_extra

end JsProof.Test262.DescriptorIntrinsicSlot.Boundary
