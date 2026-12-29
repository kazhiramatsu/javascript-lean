import Test262PrototypeBoundary
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeBoundary.Legacy

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← PrototypeBoundary.parse ts
  guard (!helper)
  return PrototypeBoundary.check m true p

theorem write_proxy : checked .both false r#"var blocker=function(){throw new Test262Error();};var pole=new Proxy({},{setPrototypeOf:blocker});assert.throws(Test262Error,function(){pole.__proto__=null;});assert.sameValue(Object.getPrototypeOf(pole),Object.prototype);"# = some true := by kernel_rfl
theorem read_proxy : checked .both false r#"var view=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__').get;var pole=new Proxy({},{getPrototypeOf:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){view.call(pole);});"# = some true := by kernel_rfl
theorem cyclic_identity : checked .both false r#"var a={};var b=new Proxy(Object.create(a),{});var c=Object.create(b);a.__proto__=c;assert.sameValue(Object.getPrototypeOf(a)===c,true);"# = some true := by kernel_rfl
theorem exotic_guard : checked .both false r#"var a={};var b=new Proxy(Object.create(a),{});var c=Object.create(b);a.__proto__=c;assert.sameValue(Object.getPrototypeOf(a),c);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.PrototypeBoundary.Legacy.write_proxy
#print axioms JsProof.Test262.PrototypeBoundary.Legacy.read_proxy
#print axioms JsProof.Test262.PrototypeBoundary.Legacy.cyclic_identity
#print axioms JsProof.Test262.PrototypeBoundary.Legacy.exotic_guard
end JsProof.Test262.PrototypeBoundary.Legacy
