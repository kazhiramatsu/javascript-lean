import Test262FunctionConsistency
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionConsistency.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionConsistency.lexAll s | none
  let c ← FunctionConsistency.parse ts
  return FunctionConsistency.check c

theorem relay_flags : checked r#"function target() { return Reflect.getOwnPropertyDescriptor(target,"slot"); } function via(){return target();} Reflect.defineProperty(target,"slot",{writable:false,configurable:false}); var first=Reflect.getOwnPropertyDescriptor(target,"slot"); if (first && first.configurable===false && first.writable===false) { var after=via(); assert.sameValue(first.configurable,after.writable); }"# = some true := by kernel_rfl
theorem fixed_value : checked r#"function target() { return Reflect.getOwnPropertyDescriptor(target,"slot"); } Reflect.defineProperty(target,"slot",{writable:false,configurable:false}); var first=Reflect.getOwnPropertyDescriptor(target,"slot"); if (first && first.configurable===false && first.writable===false) { var after=target(); assert.sameValue(first.value,after.value); }"# = some true := by kernel_rfl
theorem name_read : checked r#"function target() { return Reflect.getOwnPropertyDescriptor(target,"name"); } function via(){return target();} Reflect.defineProperty(target,"name",{writable:false,configurable:false}); var first=Reflect.getOwnPropertyDescriptor(target,"name"); if (first && first.configurable===false && first.writable===false) { var after=via(); assert.sameValue(first.value,after.value); }"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionConsistency.Ordinary.relay_flags
#print axioms JsProof.Test262.FunctionConsistency.Ordinary.fixed_value
#print axioms JsProof.Test262.FunctionConsistency.Ordinary.name_read

end JsProof.Test262.FunctionConsistency.Ordinary
