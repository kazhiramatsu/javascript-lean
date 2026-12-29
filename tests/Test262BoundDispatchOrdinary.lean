import Test262BoundDispatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.BoundDispatch.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := BoundDispatch.lexAll s | none
  let c ← BoundDispatch.parse ts
  return BoundDispatch.check c

theorem indirect_caller : checked r#"function get(){return inner.caller;}var inner=get.bind({});function relay(){return inner(7);}assert.throws(TypeError,function(){relay();},"abrupt");"# = some true := by kernel_rfl
theorem indirect_arguments : checked r#"function get(){return inner.arguments;}var inner=get.bind({});function relay(){return inner(7);}assert.throws(TypeError,function(){relay();},"abrupt");"# = some true := by kernel_rfl
theorem separate_shadow : checked r#"function run(){}var wrapped=run.bind(10,3);run.apply=function(){throw new Test262Error("override");};wrapped(7);"# = some true := by kernel_rfl
theorem discarded : checked r#"function ignored(){}ignored.bind(1,2);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.BoundDispatch.Ordinary.indirect_caller
#print axioms JsProof.Test262.BoundDispatch.Ordinary.indirect_arguments
#print axioms JsProof.Test262.BoundDispatch.Ordinary.separate_shadow
#print axioms JsProof.Test262.BoundDispatch.Ordinary.discarded

end JsProof.Test262.BoundDispatch.Ordinary
