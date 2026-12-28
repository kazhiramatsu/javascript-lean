import Test262BoundSurface
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.BoundSurface.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := BoundSurface.lexAll s | return false
  return (BoundSurface.parse ts).isSome

theorem excluded_collision : admitted r#"function origin(a,b,c) {} var origin = origin.bind({},1,2); assert.sameValue(bound.name, "bound origin"); assert.sameValue(bound.length, 1); assert.sameValue(bound.hasOwnProperty("prototype"),false);"# = false := by kernel_rfl
theorem excluded_mixed_name : admitted r#"function origin(a,b,c) {} var bound = unknown.bind({},1,2); assert.sameValue(bound.name, "bound origin"); assert.sameValue(bound.length, 1); assert.sameValue(bound.hasOwnProperty("prototype"),false);"# = false := by kernel_rfl
theorem excluded_owner_target : admitted r#"function origin(a,b,c) {} var bound = origin.bind({},1,2); Object.defineProperty(origin,"stage", {get:function(){return 41;},configurable:true}); assert.sameValue(bound.stage,41);"# = false := by kernel_rfl
theorem excluded_counterfeit : admitted r#"function origin(a,b,c) {} var bound = origin.bind(marker,1,2); assert.sameValue(bound.name, "bound origin"); assert.sameValue(bound.length, 1); assert.sameValue(bound.hasOwnProperty("prototype"),false);"# = false := by kernel_rfl
theorem excluded_wrong_guard : admitted r#"function origin(a,b,c) {} var bound = origin.bind({},1,2); assert.sameValue(bound.hasOwnProperty("caller"),false); assert.throws(Error,function(){return bound.caller;}); assert.throws(TypeError,function(){bound.arguments={};});"# = false := by kernel_rfl
theorem excluded_line_return : admitted r#"function origin(a,b,c) {} var bound = origin.bind({},1,2); assert.sameValue(bound.hasOwnProperty("caller"),false); assert.throws(TypeError,function(){return /*
*/ bound.caller;}); assert.throws(TypeError,function(){bound.arguments={};});"# = false := by kernel_rfl
theorem excluded_unknown_setter : admitted r#"function origin(a,b,c) {} var bound = origin.bind({},1,2); Function.prototype.stage = 7; Object.defineProperty(bound,"stage",{set:function(){throw 1;}}); assert(bound.hasOwnProperty("stage")); assert.sameValue(typeof(bound.stage),"undefined");"# = false := by kernel_rfl
theorem excluded_built_in : admitted r#"function origin(a,b,c) {} var bound = origin.bind({},1,2); Object.defineProperty(Function.prototype,"apply", {get:function(){return 41;},configurable:true}); assert.sameValue(bound.stage,41);"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"function origin(a,b,c) {} var bound = origin.bind({},1,2); Object.defineProperty(Function.prototype,"stage", {get:function(){return 41;},configurable:true}); assert.sameValue(bound.stage,41); skipped()"# = false := by kernel_rfl

#print axioms JsProof.Test262.BoundSurface.Boundary.excluded_collision
#print axioms JsProof.Test262.BoundSurface.Boundary.excluded_mixed_name
#print axioms JsProof.Test262.BoundSurface.Boundary.excluded_owner_target
#print axioms JsProof.Test262.BoundSurface.Boundary.excluded_counterfeit
#print axioms JsProof.Test262.BoundSurface.Boundary.excluded_wrong_guard
#print axioms JsProof.Test262.BoundSurface.Boundary.excluded_line_return
#print axioms JsProof.Test262.BoundSurface.Boundary.excluded_unknown_setter
#print axioms JsProof.Test262.BoundSurface.Boundary.excluded_built_in
#print axioms JsProof.Test262.BoundSurface.Boundary.excluded_tail

end JsProof.Test262.BoundSurface.Boundary
