import Test262DescriptorGlobalSlot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorGlobalSlot.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DescriptorGlobalSlot.lexAll s | return false
  return (DescriptorGlobalSlot.parse ts).isSome

theorem excluded_duplicate : admitted r#"var pack={};Object.defineProperty(pack,'world',{value:this});var pack=Object.getOwnPropertyDescriptor(pack,'world');assert.sameValue(pack.world,this);assert.sameValue(pack.value,this);"# = false := by kernel_rfl
theorem excluded_self : admitted r#"var pack={};Object.defineProperty(pack,'world',{value:this});var record=Object.getOwnPropertyDescriptor(pack,'world');assert.sameValue(pack.world,pack);assert.sameValue(record.value,this);"# = false := by kernel_rfl
theorem excluded_nested : admitted r#"var pack={};Object.defineProperty(pack,'world',{value:pack});var record=Object.getOwnPropertyDescriptor(pack,'world');assert.sameValue(pack.world,this);assert.sameValue(record.value,this);"# = false := by kernel_rfl
theorem excluded_wrong_name : admitted r#"var pack={};Object.defineProperty(pack,'world',{value:this});var record=Object.getOwnPropertyDescriptor(pack,'world');assert.sameValue(pack.other,this);assert.sameValue(record.value,this);"# = false := by kernel_rfl
theorem excluded_builtin : admitted r#"Object.defineProperty(this,'JSON',{value:4,writable:true,configurable:true});Object.defineProperties(this,{JSON:{value:9}});verifyProperty(this,'JSON',{value:9,writable:true,enumerable:false,configurable:true});delete this.JSON;"# = false := by kernel_rfl
theorem excluded_helper : admitted r#"Object.defineProperty(this,'assert',{value:4,writable:true,configurable:true});Object.defineProperties(this,{assert:{value:9}});verifyProperty(this,'assert',{value:9,writable:true,enumerable:false,configurable:true});delete this.assert;"# = false := by kernel_rfl
theorem excluded_mismatch : admitted r#"Object.defineProperty(this,'shared',{value:4,writable:true,configurable:true});Object.defineProperties(this,{shared:{value:9}});verifyProperty(this,'shared',{value:9,writable:true,enumerable:false,configurable:true});delete Math.shared;"# = false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorGlobalSlot.Boundary.excluded_duplicate
#print axioms JsProof.Test262.DescriptorGlobalSlot.Boundary.excluded_self
#print axioms JsProof.Test262.DescriptorGlobalSlot.Boundary.excluded_nested
#print axioms JsProof.Test262.DescriptorGlobalSlot.Boundary.excluded_wrong_name
#print axioms JsProof.Test262.DescriptorGlobalSlot.Boundary.excluded_builtin
#print axioms JsProof.Test262.DescriptorGlobalSlot.Boundary.excluded_helper
#print axioms JsProof.Test262.DescriptorGlobalSlot.Boundary.excluded_mismatch

end JsProof.Test262.DescriptorGlobalSlot.Boundary
