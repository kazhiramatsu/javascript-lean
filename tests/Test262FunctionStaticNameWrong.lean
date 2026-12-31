import Test262FunctionStaticName
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionStaticName.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionStaticName.lexAll s | none
  let c ← FunctionStaticName.parse ts
  return FunctionStaticName.check c

theorem getter_owner : checked r#"var Alpha=class{get name(){return 'hello';}};assert.sameValue(Alpha.name,'hello');assert.sameValue(typeof Object.getOwnPropertyDescriptor(Alpha,'name').get,'function');"# = some false := by kernel_rfl
theorem setter_visible : checked r#"var Beta=class{static set name(v){}};assert.sameValue(Beta.name,'Beta');"# = some false := by kernel_rfl
theorem callable : checked r#"var n='NAME'.toLowerCase();var CharGroup=class{static [n](){}};assert.sameValue(typeof CharGroup.name,'object');"# = some false := by kernel_rfl
theorem no_getter : checked r#"var Delta=class{static set name(v){}};assert.sameValue(typeof Object.getOwnPropertyDescriptor(Delta,'name').get,'function');assert.sameValue(typeof Delta.name,'undefined');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionStaticName.Wrong.getter_owner
#print axioms JsProof.Test262.FunctionStaticName.Wrong.setter_visible
#print axioms JsProof.Test262.FunctionStaticName.Wrong.callable
#print axioms JsProof.Test262.FunctionStaticName.Wrong.no_getter

end JsProof.Test262.FunctionStaticName.Wrong
