import Test262DateTextBrand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateTextBrand.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateTextBrand.lexAll s | return false
  return (DateTextBrand.parse ts).isSome

theorem excluded_target : admitted r#"for(var thisValue of [{}, [], /x/, Date.prototype, new Date()])
  assert.throws(TypeError,()=>Date.prototype.toString.call(thisValue));
for(var prim of [0,2.5,Symbol.iterator])
  assert.throws(TypeError,()=>Date.prototype.toString.call(prim));"# = false := by kernel_rfl
theorem excluded_unsupported : admitted r#"for(var thisValue of [{}, [], /x/y, Date.prototype, new Proxy(new Date(),{})])
  assert.throws(TypeError,()=>Date.prototype.toString.call(thisValue));
for(var prim of [0,2.5,Symbol.iterator])
  assert.throws(TypeError,()=>Date.prototype.toString.call(prim));"# = false := by kernel_rfl
theorem excluded_wrong_binding : admitted r#"for(var thisValue of [{}, [], /x/, Date.prototype, new Proxy(new Date(),{})])
  assert.throws(TypeError,()=>Date.prototype.toString.call(thisValue));
for(var prim of [0,2.5,Symbol.iterator])
  assert.throws(TypeError,()=>Date.prototype.toString.call(thisValue));"# = false := by kernel_rfl
theorem excluded_hole : admitted r#"for(var thisValue of [{}, [], /x/, Date.prototype, new Proxy(new Date(),{})])
  assert.throws(TypeError,()=>Date.prototype.toString.call(thisValue));
for(var prim of [0,,Symbol.iterator])
  assert.throws(TypeError,()=>Date.prototype.toString.call(prim));"# = false := by kernel_rfl
theorem excluded_line : admitted r#"for(var thisValue of [{}, [], /x/, Date.prototype, new Proxy(new Date(),{})])
  assert.throws(TypeError,()
=>Date.prototype.toString.call(thisValue));
for(var prim of [0,2.5,Symbol.iterator])
  assert.throws(TypeError,()=>Date.prototype.toString.call(prim));"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateTextBrand.Boundary.excluded_target
#print axioms JsProof.Test262.DateTextBrand.Boundary.excluded_unsupported
#print axioms JsProof.Test262.DateTextBrand.Boundary.excluded_wrong_binding
#print axioms JsProof.Test262.DateTextBrand.Boundary.excluded_hole
#print axioms JsProof.Test262.DateTextBrand.Boundary.excluded_line

end JsProof.Test262.DateTextBrand.Boundary
