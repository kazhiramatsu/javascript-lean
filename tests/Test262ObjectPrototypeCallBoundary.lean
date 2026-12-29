import Test262ObjectPrototypeCall
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ObjectPrototypeCall.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ObjectPrototypeCall.lexAll s | return false
  return (ObjectPrototypeCall.parse ts).isSome

theorem excluded_deleted_elsewhere : admitted r#"assert.notSameValue(Object.prototype.toString(),true);delete Object.toString; try{ Object.prototype.toString(); throw new Test262Error("not called"); }catch(err){assert.sameValue(err instanceof TypeError,true);}"# = false := by kernel_rfl
theorem excluded_throw_line : admitted r#"assert.notSameValue(Object.prototype.toString(),true);delete Object.prototype.toString; try{ Object.prototype.toString(); throw/*
*/new Test262Error("not called"); }catch(err){assert.sameValue(err instanceof TypeError,true);}"# = false := by kernel_rfl
theorem excluded_caught_name : admitted r#"assert.notSameValue(Object.prototype.toString(),true);delete Object.prototype.toString; try{ Object.prototype.toString(); throw new Test262Error("not called"); }catch(TypeError){assert.sameValue(err instanceof TypeError,true);}"# = false := by kernel_rfl
theorem excluded_target_shadow : admitted r#"var Object=Object.prototype.constructor;var shell=new Object;assert.notSameValue(shell,null);assert.sameValue(shell.constructor,Object);assert(!!Object.prototype.isPrototypeOf(shell));var tag='['+'object Object'+']';assert.sameValue(shell.toString(),tag);assert.sameValue(shell.valueOf().toString(),tag);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var Box=Object.prototype.constructor;var shell=new Box;assert.notSameValue(shell,null);assert.sameValue(shell.constructor,Object);assert(!!Object.prototype.isPrototypeOf(shell));var shell='['+'object Object'+']';assert.sameValue(shell.toString(),shell);assert.sameValue(shell.valueOf().toString(),shell);"# = false := by kernel_rfl
theorem excluded_value_swap : admitted r#"var Box=Object.prototype.constructor;var shell=new Box;assert.notSameValue(shell,null);assert.sameValue(shell.constructor,Object);assert(!!Object.prototype.isPrototypeOf(shell));var tag='['+'object Object'+']';assert.sameValue(shell.toString(),tag);assert.sameValue(Box.valueOf().toString(),tag);"# = false := by kernel_rfl

#print axioms JsProof.Test262.ObjectPrototypeCall.Boundary.excluded_deleted_elsewhere
#print axioms JsProof.Test262.ObjectPrototypeCall.Boundary.excluded_throw_line
#print axioms JsProof.Test262.ObjectPrototypeCall.Boundary.excluded_caught_name
#print axioms JsProof.Test262.ObjectPrototypeCall.Boundary.excluded_target_shadow
#print axioms JsProof.Test262.ObjectPrototypeCall.Boundary.excluded_alias
#print axioms JsProof.Test262.ObjectPrototypeCall.Boundary.excluded_value_swap

end JsProof.Test262.ObjectPrototypeCall.Boundary
