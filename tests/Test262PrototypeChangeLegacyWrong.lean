import Test262PrototypeChange
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeChange.LegacyWrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← PrototypeChange.parse ts
  guard (!helper)
  return PrototypeChange.check m true p

theorem confused_accessor : checked .both false r#"var set=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__').get;var o={};assert.sameValue(set.call(o,null),undefined);"# = some false := by kernel_rfl
theorem ignore_as_error : checked .both false r#"var set=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__').set;var o={};assert.throws(TypeError,function(){set.call(o,1);});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeChange.LegacyWrong.confused_accessor
#print axioms JsProof.Test262.PrototypeChange.LegacyWrong.ignore_as_error
end JsProof.Test262.PrototypeChange.LegacyWrong
