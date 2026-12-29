import Test262BoundDispatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.BoundDispatch.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := BoundDispatch.lexAll s | return false
  return (BoundDispatch.parse ts).isSome

theorem excluded_line_break : admitted r#"function get(){return
inner.caller;}var inner=get.bind({});function relay(){return inner(7);}assert.throws(TypeError,function(){relay();},"abrupt");"# = false := by kernel_rfl
theorem excluded_throw_break : admitted r#"function run(){}var wrapped=run.bind(10,3);run.apply=function(){throw
new Test262Error("override");};wrapped(7);"# = false := by kernel_rfl
theorem excluded_target_changed : admitted r#"function run(){}var wrapped=run.bind(10,3);wrapped.apply=function(){throw new Test262Error("override");};wrapped(7);"# = false := by kernel_rfl
theorem excluded_different_call : admitted r#"function get(){return inner.caller;}var inner=get.bind({});function relay(){return get(7);}assert.throws(TypeError,function(){relay();},"abrupt");"# = false := by kernel_rfl
theorem excluded_capture : admitted r#"function get(){return get.caller;}var inner=get.bind({});function relay(){return inner(7);}assert.throws(TypeError,function(){relay();},"abrupt");"# = false := by kernel_rfl
theorem excluded_global : admitted r#"function Function(){}var wrapped=Function.bind(10,3);Function.apply=function(){throw new Test262Error("override");};wrapped(7);"# = false := by kernel_rfl
theorem excluded_same_name : admitted r#"function get(){return inner.caller;}var inner=get.bind({});function inner(){return inner(7);}assert.throws(TypeError,function(){inner();},"abrupt");"# = false := by kernel_rfl

#print axioms JsProof.Test262.BoundDispatch.Boundary.excluded_line_break
#print axioms JsProof.Test262.BoundDispatch.Boundary.excluded_throw_break
#print axioms JsProof.Test262.BoundDispatch.Boundary.excluded_target_changed
#print axioms JsProof.Test262.BoundDispatch.Boundary.excluded_different_call
#print axioms JsProof.Test262.BoundDispatch.Boundary.excluded_capture
#print axioms JsProof.Test262.BoundDispatch.Boundary.excluded_global
#print axioms JsProof.Test262.BoundDispatch.Boundary.excluded_same_name

end JsProof.Test262.BoundDispatch.Boundary
