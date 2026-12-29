import Test262WrapperInheritance
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.WrapperInheritance.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := WrapperInheritance.lexAll s | none
  let c ← WrapperInheritance.parse ts
  return WrapperInheritance.check c

theorem boxed_own : checked r#"assert.sameValue((new Boolean(2)).hasOwnProperty("valueOf"),true);assert.sameValue((new Boolean(0)).valueOf,Boolean.prototype.valueOf);"# = some false := by kernel_rfl
theorem prototype_inherited : checked r#"assert.sameValue(Boolean.prototype.hasOwnProperty("constructor"),false);"# = some false := by kernel_rfl
theorem wrong_arity : checked r#"assert(Boolean.hasOwnProperty("length"));assert.sameValue(Boolean.length,0);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.WrapperInheritance.Wrong.boxed_own
#print axioms JsProof.Test262.WrapperInheritance.Wrong.prototype_inherited
#print axioms JsProof.Test262.WrapperInheritance.Wrong.wrong_arity

end JsProof.Test262.WrapperInheritance.Wrong
