import Test262StrictCaller
import Test262DescriptorSyntax
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StrictCaller.Dynamic

private def checked (mode : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .strict := mode | none
  guard (!helper)
  let .ok ts := StrictCaller.lexAll s | none
  let p ← StrictCaller.parse ts
  return StrictCaller.check true p

theorem dynamic_body : checked .strict false r#"var create=new Function("return inspect();");assert.throws(TypeError,function(){create();});function inspect(){return inspect.caller;}"# = some true := by kernel_rfl
theorem reentered_alias : checked .strict false r#"var inheritedEval=eval;assert.throws(TypeError,function(){inheritedEval("inspect();");});function inspect(){return inspect.arguments;}"# = some true := by kernel_rfl
theorem direct_dynamic : checked .strict false r#"assert.throws(TypeError,function(){eval("inspect();");});function inspect(){return inspect.caller;}"# = some true := by kernel_rfl
theorem non_throwing_member : checked .strict false r#"var create=Function("return inspect();");assert.throws(TypeError,function(){create();});function inspect(){return inspect.name;}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StrictCaller.Dynamic.dynamic_body
#print axioms JsProof.Test262.StrictCaller.Dynamic.reentered_alias
#print axioms JsProof.Test262.StrictCaller.Dynamic.direct_dynamic
#print axioms JsProof.Test262.StrictCaller.Dynamic.non_throwing_member

end JsProof.Test262.StrictCaller.Dynamic
