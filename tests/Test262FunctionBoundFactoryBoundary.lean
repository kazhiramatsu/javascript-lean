import Test262FunctionBoundFactory
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionBoundFactory.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionBoundFactory.lexAll s | return false
  return (FunctionBoundFactory.parse ts).isSome

theorem excluded_excess : admitted r#"var objects=[Math.sin.bind(null),new Proxy(Math.sin.bind(null),{}),Function.prototype.bind.call(new Proxy(Math.sin,{}))];for(var obj of objects){assert.compareArray(Array.from.call(obj,[0,1,2,3,4]),[0,1,2,3,4]);assert.compareArray(Array.of.call(obj),[]);obj();assert.throws(TypeError,()=>new obj);}"# = false := by kernel_rfl
theorem excluded_hole : admitted r#"var objects=[Math.sin.bind(null),new Proxy(Math.sin.bind(null),{}),Function.prototype.bind.call(new Proxy(Math.sin,{}))];for(var obj of objects){assert.compareArray(Array.from.call(obj,[22,,7]),[22,7]);assert.compareArray(Array.of.call(obj,0,41),[0,41]);obj();assert.throws(TypeError,()=>new obj);}"# = false := by kernel_rfl
theorem excluded_bare : admitted r#"var objects=[Math.sin.bind(null),new Proxy(Math.sin.bind(null),{}),Function.prototype.bind.call(new Proxy(Math.sin,{}))]for(var obj of objects){assert.compareArray(Array.from.call(obj,[22,7]),[22,7]);assert.compareArray(Array.of.call(obj,0,41),[0,41]);obj();assert.throws(TypeError,()=>new obj);}"# = false := by kernel_rfl
theorem excluded_call : admitted r#"var objects=[Math.sin.bind(null),new Proxy(Math.sin.bind(null),{}),Function.prototype.bind.call(new Proxy(Math.sin,{}))];for(var obj of objects){assert.compareArray(Array.from.call(obj,[22,7]),[22,7]);assert.compareArray(Array.of.call(obj,0,41),[0,41]);obj(0);assert.throws(TypeError,()=>new obj);}"# = false := by kernel_rfl
theorem excluded_target : admitted r#"var objects=[Object.bind(null),new Proxy(Math.sin.bind(null),{}),Function.prototype.bind.call(new Proxy(Math.sin,{}))];for(var obj of objects){assert.compareArray(Array.from.call(obj,[22,7]),[22,7]);assert.compareArray(Array.of.call(obj,0,41),[0,41]);obj();assert.throws(TypeError,()=>new obj);}"# = false := by kernel_rfl
theorem excluded_nullish : admitted r#"var objects=[Math.sin.bind(undefined),new Proxy(Math.sin.bind(null),{}),Function.prototype.bind.call(new Proxy(Math.sin,{}))];for(var obj of objects){assert.compareArray(Array.from.call(obj,[22,7]),[22,7]);assert.compareArray(Array.of.call(obj,0,41),[0,41]);obj();assert.throws(TypeError,()=>new obj);}"# = false := by kernel_rfl
theorem excluded_ctor : admitted r#"var objects=[Math.sin.bind(null),new Proxy(Math.sin.bind(null),{}),Function.prototype.bind.call(new Proxy(Math.sin,{}))];for(var obj of objects){assert.compareArray(Array.from.call(obj,[22,7]),[22,7]);assert.compareArray(Array.of.call(obj,0,41),[0,41]);obj();assert.throws(TypeError,()=>new obj());}"# = false := by kernel_rfl
theorem excluded_arrow : admitted r#"var objects=[Math.sin.bind(null),new Proxy(Math.sin.bind(null),{}),Function.prototype.bind.call(new Proxy(Math.sin,{}))];for(var obj of objects){assert.compareArray(Array.from.call(obj,[22,7]),[22,7]);assert.compareArray(Array.of.call(obj,0,41),[0,41]);obj();assert.throws(TypeError,()/*
*/=>new obj);}"# = false := by kernel_rfl
theorem excluded_proxy : admitted r#"var objects=[Math.sin.bind(null),new Proxy(Math.sin.bind(null),{apply(){}}),Function.prototype.bind.call(new Proxy(Math.sin,{}))];for(var obj of objects){assert.compareArray(Array.from.call(obj,[22,7]),[22,7]);assert.compareArray(Array.of.call(obj,0,41),[0,41]);obj();assert.throws(TypeError,()=>new obj);}"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"var objects=[Math.sin.bind(null),new Proxy(Math.sin.bind(null),{}),Function.prototype.bind.call(new Proxy(Math.sin,{}))];for(var obj of objects){assert.compareArray(Array.from.call(Object,[22,7]),[22,7]);assert.compareArray(Array.of.call(obj,0,41),[0,41]);obj();assert.throws(TypeError,()=>new obj);}"# = false := by kernel_rfl
theorem excluded_skip : admitted r#"var objects=[Math.sin.bind(null),new Proxy(Math.sin.bind(null),{}),Function.prototype.bind.call(new Proxy(Math.sin,{}))];for(var obj of objects){assert.compareArray(Array.from.call(obj,[22,7]),[22,7]);assert.compareArray(Array.of.call(obj,0,41),[0,41]);assert.throws(TypeError,()=>new obj);}"# = false := by kernel_rfl
theorem excluded_after : admitted r#"var objects=[Math.sin.bind(null),new Proxy(Math.sin.bind(null),{}),Function.prototype.bind.call(new Proxy(Math.sin,{}))];for(var obj of objects){assert.compareArray(Array.from.call(obj,[22,7]),[22,7]);assert.compareArray(Array.of.call(obj,0,41),[0,41]);obj();assert.throws(TypeError,()=>new obj);}0;"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionBoundFactory.Boundary.excluded_excess
#print axioms JsProof.Test262.FunctionBoundFactory.Boundary.excluded_hole
#print axioms JsProof.Test262.FunctionBoundFactory.Boundary.excluded_bare
#print axioms JsProof.Test262.FunctionBoundFactory.Boundary.excluded_call
#print axioms JsProof.Test262.FunctionBoundFactory.Boundary.excluded_target
#print axioms JsProof.Test262.FunctionBoundFactory.Boundary.excluded_nullish
#print axioms JsProof.Test262.FunctionBoundFactory.Boundary.excluded_ctor
#print axioms JsProof.Test262.FunctionBoundFactory.Boundary.excluded_arrow
#print axioms JsProof.Test262.FunctionBoundFactory.Boundary.excluded_proxy
#print axioms JsProof.Test262.FunctionBoundFactory.Boundary.excluded_receiver
#print axioms JsProof.Test262.FunctionBoundFactory.Boundary.excluded_skip
#print axioms JsProof.Test262.FunctionBoundFactory.Boundary.excluded_after

end JsProof.Test262.FunctionBoundFactory.Boundary
