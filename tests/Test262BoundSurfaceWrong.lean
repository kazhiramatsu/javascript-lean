import Test262BoundSurface
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.BoundSurface.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := BoundSurface.lexAll s | none
  let c ← BoundSurface.parse ts
  return BoundSurface.check c

theorem wrong_arity : checked r#"function origin(a,b,c) {} var bound = origin.bind({},1,2); assert.sameValue(bound.name, "bound origin"); assert.sameValue(bound.length, 3); assert.sameValue(bound.hasOwnProperty("prototype"),false);"# = some false := by kernel_rfl
theorem wrong_receiver : checked r#"function origin(a,b,c) {} var bound = origin.bind({},1,2); Object.defineProperty(Function.prototype,"stage", {get:function(){return 41;},configurable:true}); assert.sameValue(bound.stage,42);"# = some false := by kernel_rfl
theorem wrong_hidden : checked r#"function origin(a,b,c) {} var bound = origin.bind({},1,2); Function.prototype.stage = 7; Object.defineProperty(bound,"stage",{set:function(){}}); assert(bound.hasOwnProperty("stage")); assert.sameValue(typeof(bound.stage),"number");"# = some false := by kernel_rfl
theorem own_restricted : checked r#"function origin(a,b,c) {} var bound = origin.bind({},1,2); assert.sameValue(bound.hasOwnProperty("caller"),true); assert.throws(TypeError,function(){return bound.caller;}); assert.throws(TypeError,function(){bound.arguments={};});"# = some false := by kernel_rfl
theorem frozen_parent : checked r#"var base = function(){}; Function.prototype.note = "cold"; var view = base.bind({}); assert.sameValue(view.note,"cold"); Function.prototype.note = "warm"; assert.sameValue(view.note,"cold");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.BoundSurface.Wrong.wrong_arity
#print axioms JsProof.Test262.BoundSurface.Wrong.wrong_receiver
#print axioms JsProof.Test262.BoundSurface.Wrong.wrong_hidden
#print axioms JsProof.Test262.BoundSurface.Wrong.own_restricted
#print axioms JsProof.Test262.BoundSurface.Wrong.frozen_parent

end JsProof.Test262.BoundSurface.Wrong
