import Test262ObjectPrototypeCall
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ObjectPrototypeCall.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ObjectPrototypeCall.lexAll s | none
  let c ← ObjectPrototypeCall.parse ts
  return ObjectPrototypeCall.check c

theorem empty_instance : checked r#"var Box=Object.prototype.constructor;var shell=new Box;assert.notSameValue(shell,null);assert.sameValue(shell.constructor,Object);assert(!!Object.prototype.isPrototypeOf(shell));var tag='['+'object Object'+']';assert.sameValue(shell.toString(),tag);assert.sameValue(shell.valueOf().toString(),tag);"# = some true := by kernel_rfl
theorem deleted_root : checked r#"assert.notSameValue(Object.prototype.toString(),true);delete Object.prototype.toString; try{ Object.prototype.toString(); throw new Test262Error("not called"); }catch(err){assert.sameValue(err instanceof TypeError,true);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ObjectPrototypeCall.Ordinary.empty_instance
#print axioms JsProof.Test262.ObjectPrototypeCall.Ordinary.deleted_root

end JsProof.Test262.ObjectPrototypeCall.Ordinary
