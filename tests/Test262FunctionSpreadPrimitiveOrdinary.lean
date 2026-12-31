import Test262FunctionSpreadPrimitive
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionSpreadPrimitive.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionSpreadPrimitive.lexAll s | none
  let c ← FunctionSpreadPrimitive.parse ts
  return FunctionSpreadPrimitive.check c

theorem falsy : checked r#"let primitives=[false];function f(){}for(let primitive of primitives){let arg={[Symbol.iterator](){return primitive;}};assert.throws(TypeError,()=>f(...arg));}"# = some true := by kernel_rfl
theorem well_known : checked r#"let primitives=[Symbol.iterator];function f(){}for(let primitive of primitives){let arg={[Symbol.iterator](){return primitive;}};assert.throws(TypeError,()=>f(...arg));}"# = some true := by kernel_rfl
theorem mixed : checked r#"let primitives=[null,'sample',false,9,undefined,Symbol.iterator,0];function f(){}for(let primitive of primitives){let arg={[Symbol.iterator](){return primitive;}};assert.throws(TypeError,()=>f(...arg));}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionSpreadPrimitive.Ordinary.falsy
#print axioms JsProof.Test262.FunctionSpreadPrimitive.Ordinary.well_known
#print axioms JsProof.Test262.FunctionSpreadPrimitive.Ordinary.mixed

end JsProof.Test262.FunctionSpreadPrimitive.Ordinary
