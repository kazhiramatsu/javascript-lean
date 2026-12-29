import Test262BoundDispatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.BoundDispatch.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := BoundDispatch.lexAll s | none
  let c ← BoundDispatch.parse ts
  return BoundDispatch.check c

theorem caller_wrong : checked r#"function get(){return inner.caller;}var inner=get.bind({});function relay(){return inner(7);}assert.throws(Test262Error,function(){relay();},"abrupt");"# = some false := by kernel_rfl
theorem arguments_wrong : checked r#"function get(){return inner.arguments;}var inner=get.bind({});function relay(){return inner(7);}assert.throws(Test262Error,function(){relay();},"abrupt");"# = some false := by kernel_rfl
theorem shadow_called : checked r#"function run(){}var wrapped=run.bind(10,3);run.apply=function(){throw new Test262Error("override");};assert.throws(Test262Error,function(){wrapped(7);});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.BoundDispatch.Wrong.caller_wrong
#print axioms JsProof.Test262.BoundDispatch.Wrong.arguments_wrong
#print axioms JsProof.Test262.BoundDispatch.Wrong.shadow_called

end JsProof.Test262.BoundDispatch.Wrong
