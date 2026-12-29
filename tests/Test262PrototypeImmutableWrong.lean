import Test262PrototypeImmutable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.PrototypeImmutable.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := PrototypeImmutable.lexAll s | none
  let c ← PrototypeImmutable.parse ts
  return PrototypeImmutable.check c

theorem changing : checked r#"var base=Object.prototype;assert.sameValue(Reflect.setPrototypeOf(base,{__proto__:null}),true);assert(Object.isExtensible(base));"# = some false := by kernel_rfl
theorem no_throw : checked r#"var node=Object.prototype;assert.throws(TypeError,function(){Object.setPrototypeOf(node,null);});assert.sameValue(Object.setPrototypeOf(node,null),node);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeImmutable.Wrong.changing
#print axioms JsProof.Test262.PrototypeImmutable.Wrong.no_throw

end JsProof.Test262.PrototypeImmutable.Wrong
