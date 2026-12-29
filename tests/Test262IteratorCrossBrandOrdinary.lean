import Test262IteratorCrossBrand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorCrossBrand.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorCrossBrand.lexAll s | none
  let c ← IteratorCrossBrand.parse ts
  return IteratorCrossBrand.check c

theorem order : checked r#"const h=Object.getPrototypeOf([7,2].values().map(z=>z));function *work(){yield 9;}assert.throws(TypeError,()=>h.return.call(work()));assert.throws(TypeError,()=>h.throw.call(work()));assert.throws(TypeError,()=>h.next.call(work()));"# = some true := by kernel_rfl
theorem reverse : checked r#"const h=Object.getPrototypeOf(Object.getPrototypeOf((function*(){})()));const work=[3,8].values().map(a=>a);assert.throws(TypeError,()=>h.throw.call(work));assert.throws(TypeError,()=>h.return.call(work));assert.throws(TypeError,()=>h.next.call(work));"# = some true := by kernel_rfl
theorem repeated : checked r#"const h=Object.getPrototypeOf([7,2].values().map(z=>z));function *work(){yield 9;}assert.throws(TypeError,()=>h.throw.call(work()));assert.throws(TypeError,()=>h.throw.call(work()));"# = some true := by kernel_rfl
theorem empty_body : checked r#"const h=Object.getPrototypeOf([7,2].values().map(z=>z));function *work(){}assert.throws(TypeError,()=>h.next.call(work()));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorCrossBrand.Ordinary.order
#print axioms JsProof.Test262.IteratorCrossBrand.Ordinary.reverse
#print axioms JsProof.Test262.IteratorCrossBrand.Ordinary.repeated
#print axioms JsProof.Test262.IteratorCrossBrand.Ordinary.empty_body

end JsProof.Test262.IteratorCrossBrand.Ordinary
