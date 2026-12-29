import Test262WrapperBindings
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.WrapperBindings.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := WrapperBindings.lexAll s | none
  let c ← WrapperBindings.parse ts
  return WrapperBindings.check c

theorem replacement : checked r#"var token=new Boolean(0);assert.sameValue(token.valueOf(),false);var token=new Boolean(new Object());assert.sameValue(token.valueOf(),true);"# = some true := by kernel_rfl
theorem typed_link : checked r#"var flag=new Boolean(10);assert.sameValue(typeof flag.constructor.prototype,"object");var amount=new Number();assert(Number.prototype.isPrototypeOf(amount));var check=new Boolean();assert.sameValue(Boolean.prototype,check.constructor.prototype);"# = some true := by kernel_rfl
theorem numeric : checked r#"var obj=new Number(41);assert.sameValue(obj.valueOf(),41);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.WrapperBindings.Ordinary.replacement
#print axioms JsProof.Test262.WrapperBindings.Ordinary.typed_link
#print axioms JsProof.Test262.WrapperBindings.Ordinary.numeric

end JsProof.Test262.WrapperBindings.Ordinary
