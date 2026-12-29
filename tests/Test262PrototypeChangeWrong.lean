import Test262PrototypeChange
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeChange.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← PrototypeChange.parse ts
  guard (!helper)
  return PrototypeChange.check m false p

theorem unchanged_wrong : checked .both false r#"var o={};assert.sameValue(Reflect.setPrototypeOf(o,o),true);"# = some false := by kernel_rfl
theorem cycled_write : checked .both false r#"var p={};var o=Object.create(p);assert.throws(TypeError,function(){Object.setPrototypeOf(p,o);});assert.sameValue(Object.getPrototypeOf(p),o);"# = some false := by kernel_rfl
theorem throws_wrong : checked .both false r#"var p={};assert.throws(TypeError,function(){Reflect.setPrototypeOf(p,p);});"# = some false := by kernel_rfl
theorem wrong_identity : checked .both false r#"var s=Symbol(1);assert.sameValue(Object.setPrototypeOf(s,null),Symbol(1));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeChange.Wrong.unchanged_wrong
#print axioms JsProof.Test262.PrototypeChange.Wrong.cycled_write
#print axioms JsProof.Test262.PrototypeChange.Wrong.throws_wrong
#print axioms JsProof.Test262.PrototypeChange.Wrong.wrong_identity
end JsProof.Test262.PrototypeChange.Wrong
