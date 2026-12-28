import Test262ReflectData
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReflectData.Helper

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← ReflectData.parse ts
  return ReflectData.check m helper p

theorem rd_data_descriptor : checked .both true r#"var dest = {}; var ok = Reflect.set(dest, 'n', 29); assert.sameValue(ok, true);verifyProperty(dest, 'n', { value:29, enumerable:true, configurable:true, writable:true });"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ReflectData.Helper.rd_data_descriptor
end JsProof.Test262.ReflectData.Helper
