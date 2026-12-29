import Test262WrapperBindings
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.WrapperBindings.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := WrapperBindings.lexAll s | none
  let c ← WrapperBindings.parse ts
  return WrapperBindings.check c

theorem stale : checked r#"var token=new Boolean(0);assert.sameValue(token.valueOf(),false);var token=new Boolean(new Object());assert.sameValue(token.valueOf(),false);"# = some false := by kernel_rfl
theorem callable : checked r#"var flag=new Boolean(10);assert.sameValue(typeof flag.constructor.prototype,"function");var amount=new Number();assert(Number.prototype.isPrototypeOf(amount));var check=new Boolean();assert.sameValue(Boolean.prototype,check.constructor.prototype);"# = some false := by kernel_rfl
theorem numeric_mismatch : checked r#"var obj=new Number(41);assert.sameValue(obj.valueOf(),42);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.WrapperBindings.Wrong.stale
#print axioms JsProof.Test262.WrapperBindings.Wrong.callable
#print axioms JsProof.Test262.WrapperBindings.Wrong.numeric_mismatch

end JsProof.Test262.WrapperBindings.Wrong
