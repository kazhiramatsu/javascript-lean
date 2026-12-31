import Test262DateTextBrand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateTextBrand.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateTextBrand.lexAll s | none
  let c ← DateTextBrand.parse ts
  return DateTextBrand.check c

theorem wrong_objects : checked r#"for(var thisValue of [{}, [], /x/, Date.prototype, new Proxy(new Date(),{})])
  assert.throws(RangeError,()=>Date.prototype.toString.call(thisValue));
for(var prim of [0,2.5,Symbol.iterator])
  assert.throws(TypeError,()=>Date.prototype.toString.call(prim));"# = some false := by kernel_rfl
theorem wrong_primitives : checked r#"for(var thisValue of [{}, [], /x/, Date.prototype, new Proxy(new Date(),{})])
  assert.throws(TypeError,()=>Date.prototype.toString.call(thisValue));
for(var prim of [0,2.5,Symbol.iterator])
  assert.throws(RangeError,()=>Date.prototype.toString.call(prim));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateTextBrand.Wrong.wrong_objects
#print axioms JsProof.Test262.DateTextBrand.Wrong.wrong_primitives

end JsProof.Test262.DateTextBrand.Wrong
