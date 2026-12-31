import Test262FunctionSpreadPrimitive
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionSpreadPrimitive.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionSpreadPrimitive.lexAll s | none
  let c ← FunctionSpreadPrimitive.parse ts
  return FunctionSpreadPrimitive.check c

theorem wrong_ctor : checked r#"let primitives=[3];function f(){}for(let primitive of primitives){let arg={[Symbol.iterator](){return primitive;}};assert.throws(RangeError,()=>f(...arg));}"# = some false := by kernel_rfl
theorem wrong_null : checked r#"let primitives=[null];function f(){}for(let primitive of primitives){let arg={[Symbol.iterator](){return primitive;}};assert.throws(RangeError,()=>f(...arg));}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionSpreadPrimitive.Wrong.wrong_ctor
#print axioms JsProof.Test262.FunctionSpreadPrimitive.Wrong.wrong_null

end JsProof.Test262.FunctionSpreadPrimitive.Wrong
