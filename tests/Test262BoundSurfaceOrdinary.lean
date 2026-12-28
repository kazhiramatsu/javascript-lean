import Test262BoundSurface
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.BoundSurface.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := BoundSurface.lexAll s | none
  let c ← BoundSurface.parse ts
  return BoundSurface.check c

theorem remaining : checked r#"function origin(a,b,c) {} var bound = origin.bind({},1,2); assert.sameValue(bound.name, "bound origin"); assert.sameValue(bound.length, 1); assert.sameValue(bound.hasOwnProperty("prototype"),false);"# = some true := by kernel_rfl
theorem inherited_getter : checked r#"function origin(a,b,c) {} var bound = origin.bind({},1,2); Object.defineProperty(Function.prototype,"stage", {get:function(){return 41;},configurable:true}); assert.sameValue(bound.stage,41);"# = some true := by kernel_rfl
theorem own_setter : checked r#"function origin(a,b,c) {} var bound = origin.bind({},1,2); Function.prototype.stage = 7; Object.defineProperty(bound,"stage",{set:function(){}}); assert(bound.hasOwnProperty("stage")); assert.sameValue(typeof(bound.stage),"undefined");"# = some true := by kernel_rfl
theorem blocked_both : checked r#"function origin(a,b,c) {} var bound = origin.bind({},1,2); assert.sameValue(bound.hasOwnProperty("caller"),false); assert.throws(TypeError,function(){return bound.caller;}); assert.throws(TypeError,function(){bound.arguments={};});"# = some true := by kernel_rfl
theorem live_ancestor : checked r#"var base = function(){}; Function.prototype.note = "cold"; var view = base.bind({}); assert.sameValue(view.note,"cold"); Function.prototype.note = "warm"; assert.sameValue(view.note,"warm");"# = some true := by kernel_rfl
theorem tag_link : checked r#"function base() {} var context = {}; var view = base.bind(context); var label = Object.prototype.toString.call(view); assert.sameValue(label, "[object Function]"); assert(Function.prototype.isPrototypeOf(view)); assert.sameValue(Object.getPrototypeOf(view),Function.prototype);"# = some true := by kernel_rfl
theorem written : checked r#"function origin(a,b,c) {} var bound = origin.bind({},1,2); var opened = Object.isExtensible(bound); assert(opened); bound.payload = 7; assert.sameValue(bound.payload,7);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.BoundSurface.Ordinary.remaining
#print axioms JsProof.Test262.BoundSurface.Ordinary.inherited_getter
#print axioms JsProof.Test262.BoundSurface.Ordinary.own_setter
#print axioms JsProof.Test262.BoundSurface.Ordinary.blocked_both
#print axioms JsProof.Test262.BoundSurface.Ordinary.live_ancestor
#print axioms JsProof.Test262.BoundSurface.Ordinary.tag_link
#print axioms JsProof.Test262.BoundSurface.Ordinary.written

end JsProof.Test262.BoundSurface.Ordinary
