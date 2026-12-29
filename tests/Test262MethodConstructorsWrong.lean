import Test262MethodConstructors
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.MethodConstructors.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := MethodConstructors.lexAll s | none
  let c ← MethodConstructors.parse ts
  return MethodConstructors.check c

theorem actual_ctor : checked r#"assert.sameValue(isConstructor(Object),false);assert.throws(TypeError,function(){new Object();});"# = some false := by kernel_rfl
theorem other_ctor : checked r#"assert(!isConstructor(Array));assert.throws(TypeError,()=>{new Array();});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.MethodConstructors.Wrong.actual_ctor
#print axioms JsProof.Test262.MethodConstructors.Wrong.other_ctor

end JsProof.Test262.MethodConstructors.Wrong
