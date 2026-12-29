import Test262PrototypeImmutable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.PrototypeImmutable.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := PrototypeImmutable.lexAll s | none
  let c ← PrototypeImmutable.parse ts
  return PrototypeImmutable.check c

theorem isolated : checked r#"var base=Object.prototype;assert.sameValue(Reflect.setPrototypeOf(base,{__proto__:null}),false);assert(Object.isExtensible(base));"# = some true := by kernel_rfl
theorem retained : checked r#"var node=Object.prototype;assert.throws(TypeError,function(){Object.setPrototypeOf(node,Object.create(null));});assert.sameValue(Object.setPrototypeOf(node,null),node);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.PrototypeImmutable.Ordinary.isolated
#print axioms JsProof.Test262.PrototypeImmutable.Ordinary.retained

end JsProof.Test262.PrototypeImmutable.Ordinary
