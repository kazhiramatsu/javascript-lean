import Test262StrictCaller
import Test262DescriptorSyntax
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StrictCaller.Ordinary

private def checked (mode : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .strict := mode | none
  guard (!helper)
  let .ok ts := StrictCaller.lexAll s | none
  let p ← StrictCaller.parse ts
  return StrictCaller.check false p

theorem nested_allocation : checked .strict false r#"function outer(){var inner=function(){inspect();}
new inner();}
assert.throws(TypeError,function(){outer();});function inspect(){return inspect.caller;}"# = some true := by kernel_rfl
theorem implicit_binding : checked .strict false r#"var start=function(){(function(){inspect();})();}
assert.throws(TypeError,function(){new start();});function inspect(){return inspect.arguments;}"# = some true := by kernel_rfl
theorem new_expression : checked .strict false r#"assert.throws(TypeError,function(){var unassigned=new(function(){inspect();});});function inspect(){return inspect.caller;}"# = some true := by kernel_rfl
theorem getter_chain : checked .strict false r#"var readBox={get value(){inspect();}};
assert.throws(TypeError,function(){readBox.value;});function inspect(){return inspect.caller;}"# = some true := by kernel_rfl
theorem setter_definition : checked .strict false r#"var bag={};Object.defineProperty(bag,"entry",{set:function(arg){inspect();}});assert.throws(TypeError,function(){bag.entry=28;});function inspect(){return inspect.caller;}"# = some true := by kernel_rfl
theorem method_field : checked .strict false r#"var bag={set entry(x){inspect();}};assert.throws(TypeError,function(){bag.entry=1;});function inspect(){return inspect.name;}"# = some false := by kernel_rfl
theorem absent_restriction : checked .strict false r#"assert.throws(TypeError,function(){(function(){inspect();})();});function inspect(){return inspect.name;}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StrictCaller.Ordinary.nested_allocation
#print axioms JsProof.Test262.StrictCaller.Ordinary.implicit_binding
#print axioms JsProof.Test262.StrictCaller.Ordinary.new_expression
#print axioms JsProof.Test262.StrictCaller.Ordinary.getter_chain
#print axioms JsProof.Test262.StrictCaller.Ordinary.setter_definition
#print axioms JsProof.Test262.StrictCaller.Ordinary.method_field
#print axioms JsProof.Test262.StrictCaller.Ordinary.absent_restriction

end JsProof.Test262.StrictCaller.Ordinary
