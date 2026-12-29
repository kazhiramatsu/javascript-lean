import Test262PrototypeGuards
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeGuards.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := PrototypeGuards.lexAll s | none
  let p ← PrototypeGuards.parse ts
  return PrototypeGuards.check m helper p

theorem initial_counter : checked .both false r#"assert(!Function.propertyIsEnumerable("prototype"));var total=6;for(var item in Function){if(item==="prototype"){total++;}}assert.sameValue(total,6);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.PrototypeGuards.Ordinary.initial_counter
end JsProof.Test262.PrototypeGuards.Ordinary
