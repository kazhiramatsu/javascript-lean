import Test262GlobalConstructor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalConstructor.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := GlobalConstructor.lexAll s | none
  let p ← GlobalConstructor.parse ts
  return GlobalConstructor.check m helper p

theorem wrong_probe : checked .both false r#"assert.sameValue(isConstructor(eval),true);assert.throws(TypeError,()=>{new eval('');});"# = some false := by kernel_rfl
theorem wrap_normal : checked .both false r#"assert.sameValue(isConstructor(Object),true);assert.throws(TypeError,()=>{new Object();});"# = some false := by kernel_rfl
theorem wrong_function : checked .both true r#"assert.sameValue(isConstructor(Function),false);assert.throws(TypeError,()=>{new Function();});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.GlobalConstructor.Wrong.wrong_probe
#print axioms JsProof.Test262.GlobalConstructor.Wrong.wrap_normal
#print axioms JsProof.Test262.GlobalConstructor.Wrong.wrong_function
end JsProof.Test262.GlobalConstructor.Wrong
