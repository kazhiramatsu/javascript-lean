import Test262FunctionSpreadPrimitive
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionSpreadPrimitive.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionSpreadPrimitive.lexAll s | return false
  return (FunctionSpreadPrimitive.parse ts).isSome

theorem excluded_gap : admitted r#"let primitives=[false];function f(){}for(let primitive of primitives){let arg={[Symbol.iterator](){return primitive;}};assert.throws(TypeError,()=>f(. ..arg));}"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"let primitives=[false];function f(){}for(let primitive of primitives){let arg={[Symbol.iterator](){return
primitive;}};assert.throws(TypeError,()=>f(...arg));}"# = false := by kernel_rfl
theorem excluded_arrow : admitted r#"let primitives=[false];function f(){}for(let primitive of primitives){let arg={[Symbol.iterator](){return primitive;}};assert.throws(TypeError,()
=>f(...arg));}"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"let primitives=[false];function f(){}for(let primitive of primitives){let arg={[Symbol.asyncIterator](){return primitive;}};assert.throws(TypeError,()=>f(...arg));}"# = false := by kernel_rfl
theorem excluded_aliased : admitted r#"let primitives=[false];function f(){}for(let primitive of primitives){let f={[Symbol.iterator](){return primitive;}};assert.throws(TypeError,()=>f(...arg));}"# = false := by kernel_rfl
theorem excluded_target : admitted r#"let primitives=[false];function f(){}for(let primitive of primitives){let arg={[Symbol.iterator](){return primitive;}};assert.throws(TypeError,()=>g(...arg));}"# = false := by kernel_rfl
theorem excluded_object : admitted r#"let primitives=[{}];function f(){}for(let primitive of primitives){let arg={[Symbol.iterator](){return primitive;}};assert.throws(TypeError,()=>f(...arg));}"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"let primitives=[false];function f(){}for(let primitive of primitives){let arg={[Symbol.iterator](){return primitive;}};assert.throws(TypeError,()=>f(...arg));}f();"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionSpreadPrimitive.Boundary.excluded_gap
#print axioms JsProof.Test262.FunctionSpreadPrimitive.Boundary.excluded_newline
#print axioms JsProof.Test262.FunctionSpreadPrimitive.Boundary.excluded_arrow
#print axioms JsProof.Test262.FunctionSpreadPrimitive.Boundary.excluded_missing
#print axioms JsProof.Test262.FunctionSpreadPrimitive.Boundary.excluded_aliased
#print axioms JsProof.Test262.FunctionSpreadPrimitive.Boundary.excluded_target
#print axioms JsProof.Test262.FunctionSpreadPrimitive.Boundary.excluded_object
#print axioms JsProof.Test262.FunctionSpreadPrimitive.Boundary.excluded_suffix

end JsProof.Test262.FunctionSpreadPrimitive.Boundary
