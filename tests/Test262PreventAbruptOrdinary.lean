import Test262PreventAbrupt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.PreventAbrupt.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := PreventAbrupt.lexAll s | none
  let c ← PreventAbrupt.parse ts
  return PreventAbrupt.check c

theorem reject_seal : checked r#"const surface=new Proxy({},{preventExtensions(){return false;},});assert.throws(TypeError,()=>{Object.seal(surface);});"# = some true := by kernel_rfl
theorem forward_throw : checked r#"var shell=new Proxy({},{preventExtensions:function(){throw new Test262Error();},});assert.throws(Test262Error,function(){Object.preventExtensions(shell);});"# = some true := by kernel_rfl
theorem claim_true : checked r#"const surface=new Proxy({},{preventExtensions(){return true;},});assert.throws(TypeError,()=>{Object.freeze(surface);});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.PreventAbrupt.Ordinary.reject_seal
#print axioms JsProof.Test262.PreventAbrupt.Ordinary.forward_throw
#print axioms JsProof.Test262.PreventAbrupt.Ordinary.claim_true

end JsProof.Test262.PreventAbrupt.Ordinary
