import Test262GlobalConstructor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalConstructor.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := GlobalConstructor.lexAll s | none
  let p ← GlobalConstructor.parse ts
  return GlobalConstructor.check m helper p

theorem after_array : checked .both false r#"assert.sameValue(isConstructor(parseFloat),false);assert.throws(TypeError,()=>{new parseFloat([]);});"# = some true := by kernel_rfl
theorem empty_iteration : checked .both false r#"assert.sameValue(isConstructor(AggregateError),true);new AggregateError([]);"# = some true := by kernel_rfl
theorem time_clip : checked .both false r#"assert.sameValue(isConstructor(Date),true);new Date(8640000000000000);"# = some true := by kernel_rfl
theorem shared_bytes : checked .both false r#"assert.sameValue(isConstructor(SharedArrayBuffer),true);new SharedArrayBuffer(16);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.GlobalConstructor.Ordinary.after_array
#print axioms JsProof.Test262.GlobalConstructor.Ordinary.empty_iteration
#print axioms JsProof.Test262.GlobalConstructor.Ordinary.time_clip
#print axioms JsProof.Test262.GlobalConstructor.Ordinary.shared_bytes
end JsProof.Test262.GlobalConstructor.Ordinary
