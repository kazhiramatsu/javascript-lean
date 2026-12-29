import Test262MethodConstructors
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.MethodConstructors.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := MethodConstructors.lexAll s | none
  let c ← MethodConstructors.parse ts
  return MethodConstructors.check c

theorem raw : checked r#"assert(!isConstructor(JSON.rawJSON));assert.throws(TypeError,()=>{new JSON.rawJSON();});"# = some true := by kernel_rfl
theorem test_raw : checked r#"assert.sameValue(isConstructor(JSON.isRawJSON),false,"probe");assert.throws(TypeError,function(){new JSON.isRawJSON();});"# = some true := by kernel_rfl
theorem sum : checked r#"assert(!isConstructor(Math.sumPrecise));assert.throws(TypeError,function(){new Math.sumPrecise();});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.MethodConstructors.Ordinary.raw
#print axioms JsProof.Test262.MethodConstructors.Ordinary.test_raw
#print axioms JsProof.Test262.MethodConstructors.Ordinary.sum

end JsProof.Test262.MethodConstructors.Ordinary
