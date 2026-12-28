import Test262StrictCaller
import Test262DescriptorSyntax
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StrictCaller.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StrictCaller.lexAll s | return false
  return (StrictCaller.parse ts).isSome

theorem excluded_shadow : admitted r#"function start(){function inspect(){inspect();}
inspect();}
assert.throws(TypeError,function(){start();});function inspect(){return inspect.caller;}"# = false := by kernel_rfl
theorem excluded_param : admitted r#"var p={set q(inspect){inspect();}};assert.throws(TypeError,function(){p.q=1;});function inspect(){return inspect.caller;}"# = false := by kernel_rfl
theorem excluded_different_owner : admitted r#"function start(){inspect();}
assert.throws(TypeError,function(){start();});function inspect(){return start.caller;}"# = false := by kernel_rfl
theorem excluded_wrong_target : admitted r#"function start(){inspect();}
assert.throws(TypeError,function(){elsewhere();});function inspect(){return inspect.caller;}"# = false := by kernel_rfl
theorem excluded_absent_asi : admitted r#"var start=function(){inspect();}assert.throws(TypeError,function(){start();});function inspect(){return inspect.caller;}"# = false := by kernel_rfl
theorem excluded_near_newline : admitted (r#"assert.throws(TypeError,function(){inspect();});function inspect(){return/*"# ++ "\r\n" ++ r#"*/inspect.caller;}"#) = false := by kernel_rfl
theorem excluded_nested_syntax : admitted r#"var make=Function("return\ninspect();");assert.throws(TypeError,function(){make();});function inspect(){return inspect.caller;}"# = false := by kernel_rfl
theorem excluded_accessor_mismatch : admitted r#"var p={get q(){inspect();}};assert.throws(TypeError,function(){p.q=1;});function inspect(){return inspect.caller;}"# = false := by kernel_rfl
theorem excluded_unknown_property : admitted r#"var q={get x(){inspect();}};assert.throws(TypeError,function(){q.y;});function inspect(){return inspect.caller;}"# = false := by kernel_rfl
theorem excluded_alias_key : admitted r#"var bag={};Object.defineProperty(other,"entry",{get:function(){inspect();}});assert.throws(TypeError,function(){bag.entry;});function inspect(){return inspect.caller;}"# = false := by kernel_rfl
theorem excluded_eval_shadow : admitted r#"var inspect=eval;assert.throws(TypeError,function(){inspect("inspect();");});function inspect(){return inspect.caller;}"# = false := by kernel_rfl
theorem excluded_dynamic_side_effect : admitted r#"var make=Function("return inspect(); extra();");assert.throws(TypeError,function(){make();});function inspect(){return inspect.caller;}"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"assert.throws(TypeError,function(){inspect();});function inspect(){return inspect.caller;}never();"# = false := by kernel_rfl

#print axioms JsProof.Test262.StrictCaller.Boundary.excluded_shadow
#print axioms JsProof.Test262.StrictCaller.Boundary.excluded_param
#print axioms JsProof.Test262.StrictCaller.Boundary.excluded_different_owner
#print axioms JsProof.Test262.StrictCaller.Boundary.excluded_wrong_target
#print axioms JsProof.Test262.StrictCaller.Boundary.excluded_absent_asi
#print axioms JsProof.Test262.StrictCaller.Boundary.excluded_near_newline
#print axioms JsProof.Test262.StrictCaller.Boundary.excluded_nested_syntax
#print axioms JsProof.Test262.StrictCaller.Boundary.excluded_accessor_mismatch
#print axioms JsProof.Test262.StrictCaller.Boundary.excluded_unknown_property
#print axioms JsProof.Test262.StrictCaller.Boundary.excluded_alias_key
#print axioms JsProof.Test262.StrictCaller.Boundary.excluded_eval_shadow
#print axioms JsProof.Test262.StrictCaller.Boundary.excluded_dynamic_side_effect
#print axioms JsProof.Test262.StrictCaller.Boundary.excluded_trailing

end JsProof.Test262.StrictCaller.Boundary
