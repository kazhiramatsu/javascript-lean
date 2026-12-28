import Test262PrototypeBoundary
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeBoundary.LegacyWrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← PrototypeBoundary.parse ts
  guard (!helper)
  return PrototypeBoundary.check m true p

theorem stopped_wrong : checked .both false r#"var a={};var b=new Proxy(Object.create(a),{});var c=Object.create(b);a.__proto__=c;assert.sameValue(Object.getPrototypeOf(a)===b,true);"# = some false := by kernel_rfl
theorem other_getter : checked .both false r#"var view=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__').get;var pole=new Proxy({},{setPrototypeOf:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){view.call(pole);});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeBoundary.LegacyWrong.stopped_wrong
#print axioms JsProof.Test262.PrototypeBoundary.LegacyWrong.other_getter
end JsProof.Test262.PrototypeBoundary.LegacyWrong
