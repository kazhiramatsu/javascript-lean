import Test262FunctionBoundFactory
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionBoundFactory.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionBoundFactory.lexAll s | none
  let c ← FunctionBoundFactory.parse ts
  return FunctionBoundFactory.check c

theorem bad_from : checked r#"var objects=[Math.sin.bind(null),new Proxy(Math.sin.bind(null),{}),Function.prototype.bind.call(new Proxy(Math.sin,{}))];for(var obj of objects){assert.compareArray(Array.from.call(obj,[4]),[8]);assert.compareArray(Array.of.call(obj,7),[7]);obj();assert.throws(TypeError,()=>new obj);}"# = some false := by kernel_rfl
theorem bad_of : checked r#"var objects=[Math.sin.bind(null),new Proxy(Math.sin.bind(null),{}),Function.prototype.bind.call(new Proxy(Math.sin,{}))];for(var obj of objects){assert.compareArray(Array.from.call(obj,[9]),[9]);assert.compareArray(Array.of.call(obj,8),[9]);obj();assert.throws(TypeError,()=>new obj);}"# = some false := by kernel_rfl
theorem wrong_length : checked r#"var objects=[Math.sin.bind(null),new Proxy(Math.sin.bind(null),{}),Function.prototype.bind.call(new Proxy(Math.sin,{}))];for(var obj of objects){assert.compareArray(Array.from.call(obj,[]),[1]);assert.compareArray(Array.of.call(obj,1),[1]);obj();assert.throws(TypeError,()=>new obj);}"# = some false := by kernel_rfl
theorem bad_exception : checked r#"var objects=[Math.sin.bind(null),new Proxy(Math.sin.bind(null),{}),Function.prototype.bind.call(new Proxy(Math.sin,{}))];for(var obj of objects){assert.compareArray(Array.from.call(obj,[]),[]);assert.compareArray(Array.of.call(obj),[]);obj();assert.throws(RangeError,()=>new obj);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionBoundFactory.Wrong.bad_from
#print axioms JsProof.Test262.FunctionBoundFactory.Wrong.bad_of
#print axioms JsProof.Test262.FunctionBoundFactory.Wrong.wrong_length
#print axioms JsProof.Test262.FunctionBoundFactory.Wrong.bad_exception

end JsProof.Test262.FunctionBoundFactory.Wrong
