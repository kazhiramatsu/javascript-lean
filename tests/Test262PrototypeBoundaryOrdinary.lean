import Test262PrototypeBoundary
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeBoundary.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← PrototypeBoundary.parse ts
  guard (!helper)
  return PrototypeBoundary.check m false p

theorem trap_fresh : checked .both false r#"var pole=new Proxy({},{setPrototypeOf:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){Object.setPrototypeOf(pole,{});});assert.sameValue(Object.getPrototypeOf(pole),Object.prototype);"# = some true := by kernel_rfl
theorem trap_named : checked .both false r#"var hidden={};var pole=new Proxy(hidden,{setPrototypeOf:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.setPrototypeOf(pole,null);});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.PrototypeBoundary.Ordinary.trap_fresh
#print axioms JsProof.Test262.PrototypeBoundary.Ordinary.trap_named
end JsProof.Test262.PrototypeBoundary.Ordinary
