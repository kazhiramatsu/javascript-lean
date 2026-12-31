import Test262FunctionStaticName
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionStaticName.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionStaticName.lexAll s | none
  let c ← FunctionStaticName.parse ts
  return FunctionStaticName.check c

theorem getter : checked r#"var Alpha=class{static get name(){return 'hello';}};assert.sameValue(Alpha.name,'hello');assert.sameValue(typeof Object.getOwnPropertyDescriptor(Alpha,'name').get,'function');"# = some true := by kernel_rfl
theorem prototype_slot : checked r#"var Beta=class{set name(v){}};assert.sameValue(Beta.name,'Beta');"# = some true := by kernel_rfl
theorem computed : checked r#"var n='NAME'.toLowerCase();var CharGroup=class{static [n](){}};assert.sameValue(typeof CharGroup.name,'function');"# = some true := by kernel_rfl
theorem setter : checked r#"var Delta=class{static set name(v){}};assert.sameValue(typeof Object.getOwnPropertyDescriptor(Delta,'name').set,'function');assert.sameValue(typeof Delta.name,'undefined');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionStaticName.Ordinary.getter
#print axioms JsProof.Test262.FunctionStaticName.Ordinary.prototype_slot
#print axioms JsProof.Test262.FunctionStaticName.Ordinary.computed
#print axioms JsProof.Test262.FunctionStaticName.Ordinary.setter

end JsProof.Test262.FunctionStaticName.Ordinary
