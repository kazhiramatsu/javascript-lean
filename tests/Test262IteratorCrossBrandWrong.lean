import Test262IteratorCrossBrand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorCrossBrand.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorCrossBrand.lexAll s | none
  let c ← IteratorCrossBrand.parse ts
  return IteratorCrossBrand.check c

theorem missing : checked r#"const h=Object.getPrototypeOf([7,2].values().map(z=>z));function *work(){yield 9;}assert.throws(RangeError,()=>h.throw.call(work()));"# = some false := by kernel_rfl
theorem underlying : checked r#"const h=Object.getPrototypeOf([7,2].values().map(z=>z));function *work(){yield 9;}assert.throws(RangeError,()=>h.return.call(work()));"# = some false := by kernel_rfl
theorem borrowed : checked r#"const h=Object.getPrototypeOf(Object.getPrototypeOf((function*(){})()));const work=[3,8].values().map(a=>a);assert.throws(RangeError,()=>h.next.call(work));"# = some false := by kernel_rfl
theorem abrupt : checked r#"const h=Object.getPrototypeOf(Object.getPrototypeOf((function*(){})()));const work=[3,8].values().map(a=>a);assert.throws(RangeError,()=>h.throw.call(work));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorCrossBrand.Wrong.missing
#print axioms JsProof.Test262.IteratorCrossBrand.Wrong.underlying
#print axioms JsProof.Test262.IteratorCrossBrand.Wrong.borrowed
#print axioms JsProof.Test262.IteratorCrossBrand.Wrong.abrupt

end JsProof.Test262.IteratorCrossBrand.Wrong
