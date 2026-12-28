import Test262PrototypeBoundary
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeBoundary.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← PrototypeBoundary.parse ts
  guard (!helper)
  return PrototypeBoundary.check m false p

theorem wrong_trap : checked .both false r#"var pole=new Proxy({},{getPrototypeOf:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){Object.setPrototypeOf(pole,{});});"# = some false := by kernel_rfl
theorem wrong_class : checked .both false r#"var pole=new Proxy({},{setPrototypeOf:function(){throw new Test262Error();}});assert.throws(TypeError,function(){Object.setPrototypeOf(pole,{});});"# = some false := by kernel_rfl
theorem mutated_after_throw : checked .both false r#"var pole=new Proxy({},{setPrototypeOf:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){Object.setPrototypeOf(pole,{});});assert.sameValue(Object.getPrototypeOf(pole),null);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeBoundary.Wrong.wrong_trap
#print axioms JsProof.Test262.PrototypeBoundary.Wrong.wrong_class
#print axioms JsProof.Test262.PrototypeBoundary.Wrong.mutated_after_throw
end JsProof.Test262.PrototypeBoundary.Wrong
