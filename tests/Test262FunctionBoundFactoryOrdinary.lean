import Test262FunctionBoundFactory
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionBoundFactory.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionBoundFactory.lexAll s | none
  let c ← FunctionBoundFactory.parse ts
  return FunctionBoundFactory.check c

theorem empty_input : checked r#"var objects=[Math.sin.bind(null),new Proxy(Math.sin.bind(null),{}),Function.prototype.bind.call(new Proxy(Math.sin,{}))];for(var obj of objects){assert.compareArray(Array.from.call(obj,[]),[]);assert.compareArray(Array.of.call(obj),[]);obj();assert.throws(TypeError,()=>new obj);}"# = some true := by kernel_rfl
theorem separate_arrays : checked r#"var objects=[Math.sin.bind(null),new Proxy(Math.sin.bind(null),{}),Function.prototype.bind.call(new Proxy(Math.sin,{}))];for(var obj of objects){assert.compareArray(Array.from.call(obj,[22,7]),[22,7]);assert.compareArray(Array.of.call(obj,0,41),[0,41]);obj();assert.throws(TypeError,()=>new obj);}"# = some true := by kernel_rfl
theorem asi : checked r#"var objects=[Math.sin.bind(null),new Proxy(Math.sin.bind(null),{}),Function.prototype.bind.call(new Proxy(Math.sin,{}))]
for(var obj of objects){assert.compareArray(Array.from.call(obj,[8]),[8]);assert.compareArray(Array.of.call(obj,6),[6]);obj();assert.throws(TypeError,()=>new obj);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionBoundFactory.Ordinary.empty_input
#print axioms JsProof.Test262.FunctionBoundFactory.Ordinary.separate_arrays
#print axioms JsProof.Test262.FunctionBoundFactory.Ordinary.asi

end JsProof.Test262.FunctionBoundFactory.Ordinary
