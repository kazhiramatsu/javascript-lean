import Test262IteratorCrossBrand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorCrossBrand.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorCrossBrand.lexAll s | return false
  return (IteratorCrossBrand.parse ts).isSome

theorem excluded_callee : admitted r#"const h=Object.getPrototypeOf([7,2].values().map(z=>z));function *work(){yield 9;}assert.throws(TypeError,()=>h.return.apply(work()));assert.throws(TypeError,()=>h.throw.call(work()));assert.throws(TypeError,()=>h.next.call(work()));"# = false := by kernel_rfl
theorem excluded_split : admitted r#"const h=Object.getPrototypeOf([7,2].values().map(z
=>z));function *work(){yield 9;}assert.throws(TypeError,()=>h.return.call(work()));assert.throws(TypeError,()=>h.throw.call(work()));assert.throws(TypeError,()=>h.next.call(work()));"# = false := by kernel_rfl
theorem excluded_rebound : admitted r#"const h=Object.getPrototypeOf([7,2].values().map(z=>z));function *h(){yield 9;}assert.throws(TypeError,()=>h.return.call(work()));assert.throws(TypeError,()=>h.throw.call(work()));assert.throws(TypeError,()=>h.next.call(work()));"# = false := by kernel_rfl
theorem excluded_yielding : admitted r#"const h=Object.getPrototypeOf([7,2].values().map(z=>z));function *work(){yield*gen();}assert.throws(TypeError,()=>h.return.call(work()));assert.throws(TypeError,()=>h.throw.call(work()));assert.throws(TypeError,()=>h.next.call(work()));"# = false := by kernel_rfl
theorem excluded_higher : admitted r#"const h=Object.getPrototypeOf([7,2].values().map(z=>z));function *work(){yield 9;}assert.throws(TypeError,()=>h.return.call(work));assert.throws(TypeError,()=>h.throw.call(work()));assert.throws(TypeError,()=>h.next.call(work()));"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorCrossBrand.Boundary.excluded_callee
#print axioms JsProof.Test262.IteratorCrossBrand.Boundary.excluded_split
#print axioms JsProof.Test262.IteratorCrossBrand.Boundary.excluded_rebound
#print axioms JsProof.Test262.IteratorCrossBrand.Boundary.excluded_yielding
#print axioms JsProof.Test262.IteratorCrossBrand.Boundary.excluded_higher

end JsProof.Test262.IteratorCrossBrand.Boundary
