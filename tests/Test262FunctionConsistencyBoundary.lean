import Test262FunctionConsistency
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionConsistency.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionConsistency.lexAll s | return false
  return (FunctionConsistency.parse ts).isSome

theorem excluded_unstable : admitted r#"function target() { return Reflect.getOwnPropertyDescriptor(target,"slot"); } Reflect.defineProperty(target,"slot",{writable:true,configurable:false}); var first=Reflect.getOwnPropertyDescriptor(target,"slot"); if (first && first.configurable===false && first.writable===false) { var after=target(); assert.sameValue(first.value,after.value); }"# = false := by kernel_rfl
theorem excluded_wrong_key : admitted r#"function target() { return Reflect.getOwnPropertyDescriptor(target,"other"); } Reflect.defineProperty(target,"slot",{writable:false,configurable:false}); var first=Reflect.getOwnPropertyDescriptor(target,"slot"); if (first && first.configurable===false && first.writable===false) { var after=target(); assert.sameValue(first.value,after.value); }"# = false := by kernel_rfl
theorem excluded_call_asi : admitted r#"function target() { return Reflect.getOwnPropertyDescriptor(target,"slot"); } function via(){return
 target();} Reflect.defineProperty(target,"slot",{writable:false,configurable:false}); var first=Reflect.getOwnPropertyDescriptor(target,"slot"); if (first && first.configurable===false && first.writable===false) { var after=via(); assert.sameValue(first.value,after.value); }"# = false := by kernel_rfl
theorem excluded_descriptor_asi : admitted r#"function target() { return/*
*/Reflect.getOwnPropertyDescriptor(target,"slot"); } Reflect.defineProperty(target,"slot",{writable:false,configurable:false}); var first=Reflect.getOwnPropertyDescriptor(target,"slot"); if (first && first.configurable===false && first.writable===false) { var after=target(); assert.sameValue(first.value,after.value); }"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function target() { return Reflect.getOwnPropertyDescriptor(target,"slot"); } Reflect.defineProperty(target,"slot",{writable:false,configurable:false}); var Reflect=Reflect.getOwnPropertyDescriptor(target,"slot"); if (Reflect && Reflect.configurable===false && Reflect.writable===false) { var after=target(); assert.sameValue(Reflect.value,after.value); }"# = false := by kernel_rfl
theorem excluded_mutating : admitted r#"function target() { target.slot = false; return Reflect.getOwnPropertyDescriptor(target,"slot"); } Reflect.defineProperty(target,"slot",{writable:false,configurable:false}); var first=Reflect.getOwnPropertyDescriptor(target,"slot"); if (first && first.configurable===false && first.writable===false) { var after=target(); assert.sameValue(first.value,after.value); }"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"function target() { return Reflect.getOwnPropertyDescriptor(target,"slot"); } function via(){return target();} Reflect.defineProperty(target,"slot",{writable:false,configurable:false}); var first=Reflect.getOwnPropertyDescriptor(target,"slot"); if (first && first.configurable===false && first.writable===false) { var via=via(); assert.sameValue(first.value,after.value); }"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionConsistency.Boundary.excluded_unstable
#print axioms JsProof.Test262.FunctionConsistency.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.FunctionConsistency.Boundary.excluded_call_asi
#print axioms JsProof.Test262.FunctionConsistency.Boundary.excluded_descriptor_asi
#print axioms JsProof.Test262.FunctionConsistency.Boundary.excluded_shadow
#print axioms JsProof.Test262.FunctionConsistency.Boundary.excluded_mutating
#print axioms JsProof.Test262.FunctionConsistency.Boundary.excluded_alias

end JsProof.Test262.FunctionConsistency.Boundary
