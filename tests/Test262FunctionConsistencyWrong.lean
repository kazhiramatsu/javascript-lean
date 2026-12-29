import Test262FunctionConsistency
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionConsistency.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionConsistency.lexAll s | none
  let c ← FunctionConsistency.parse ts
  return FunctionConsistency.check c

theorem value_not_flag : checked r#"function target() { return Reflect.getOwnPropertyDescriptor(target,"slot"); } Reflect.defineProperty(target,"slot",{writable:false,configurable:false}); var first=Reflect.getOwnPropertyDescriptor(target,"slot"); if (first && first.configurable===false && first.writable===false) { var after=target(); assert.sameValue(first.value,after.writable); }"# = some false := by kernel_rfl
theorem flag_not_value : checked r#"function target() { return Reflect.getOwnPropertyDescriptor(target,"slot"); } function via(){return target();} Reflect.defineProperty(target,"slot",{writable:false,configurable:false}); var first=Reflect.getOwnPropertyDescriptor(target,"slot"); if (first && first.configurable===false && first.writable===false) { var after=via(); assert.sameValue(first.configurable,after.value); }"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionConsistency.Wrong.value_not_flag
#print axioms JsProof.Test262.FunctionConsistency.Wrong.flag_not_value

end JsProof.Test262.FunctionConsistency.Wrong
