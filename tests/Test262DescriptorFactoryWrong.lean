import Test262DescriptorFactory
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorFactory.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorFactory.parse ts
  return DescriptorFactory.check m helper p

theorem same_function : checked .both false r#"var base={};Object.defineProperty(base,"get",{get:function(){return function(){return 7;};}});var Make=function(){};Make.prototype=base;var spec=new Make();var target={};Object.defineProperty(target,"a",spec);Object.defineProperty(target,"b",spec);var descA=Object.getOwnPropertyDescriptor(target,"a");var descB=Object.getOwnPropertyDescriptor(target,"b");assert.sameValue(descA.get,descB.get);"# = some false := by kernel_rfl
theorem unshadowed : checked .both false r#"var base={};Object.defineProperty(base,"get",{get:function(){return function(){return 7;};}});var Make=function(){};Make.prototype=base;var spec=new Make();var target={};Object.defineProperty(spec,"get",{value:function(){return 19;}});Object.defineProperties(target,{color:spec});assert.sameValue(target.color,7);"# = some false := by kernel_rfl
theorem wrong_binding : checked .both false r#"var left="left";var right="right";var inherited={};Object.defineProperty(inherited,"set",{get:function(){return function(q){left=q;};}});var Box=function(){};Box.prototype=inherited;var outer=new Box();Object.defineProperty(outer,"set",{get:function(){return function(n){right=n;};}});var dest={};Object.defineProperty(dest,"name",outer);dest.name="updated";assert.sameValue(left,"updated");"# = some false := by kernel_rfl
theorem missing_own : checked .both false r#"var left="left";var right="right";var inherited={};Object.defineProperty(inherited,"set",{get:function(){return function(q){left=q;};}});var Box=function(){};Box.prototype=inherited;var outer=new Box();Object.defineProperty(outer,"set",{set:function(){}});var dest={};Object.defineProperty(dest,"name",outer);assert.sameValue(dest.hasOwnProperty("name"),false);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorFactory.Wrong.same_function
#print axioms JsProof.Test262.DescriptorFactory.Wrong.unshadowed
#print axioms JsProof.Test262.DescriptorFactory.Wrong.wrong_binding
#print axioms JsProof.Test262.DescriptorFactory.Wrong.missing_own
end JsProof.Test262.DescriptorFactory.Wrong
