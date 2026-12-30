import Test262DateTextBrand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateTextBrand.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateTextBrand.lexAll s | none
  let c ← DateTextBrand.parse ts
  return DateTextBrand.check c

theorem boxed_target : checked r#"for(var thisValue of [{}, [], /x/, Date.prototype, new Proxy(new Date(),{})])
  assert.throws(TypeError,()=>Date.prototype.toString.call(thisValue));
for(var prim of [0,2.5,Symbol.iterator])
  assert.throws(TypeError,()=>Date.prototype.toString.call(prim));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateTextBrand.Ordinary.boxed_target

end JsProof.Test262.DateTextBrand.Ordinary
