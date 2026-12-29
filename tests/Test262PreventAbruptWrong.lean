import Test262PreventAbrupt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.PreventAbrupt.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := PreventAbrupt.lexAll s | none
  let c ← PreventAbrupt.parse ts
  return PreventAbrupt.check c

theorem false_not_sentinel : checked r#"const surface=new Proxy({},{preventExtensions(){return false;},});assert.throws(Test262Error,()=>{Object.seal(surface);});"# = some false := by kernel_rfl
theorem same_identity : checked r#"var shell=new Proxy({},{preventExtensions:function(){throw new Test262Error();},});assert.throws(TypeError,function(){Object.preventExtensions(shell);});"# = some false := by kernel_rfl
theorem lie_not_sentinel : checked r#"const surface=new Proxy({},{preventExtensions(){return true;},});assert.throws(Test262Error,()=>{Object.seal(surface);});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.PreventAbrupt.Wrong.false_not_sentinel
#print axioms JsProof.Test262.PreventAbrupt.Wrong.same_identity
#print axioms JsProof.Test262.PreventAbrupt.Wrong.lie_not_sentinel

end JsProof.Test262.PreventAbrupt.Wrong
