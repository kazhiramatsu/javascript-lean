import Test262DescriptorFactory
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorFactory.Helper

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorFactory.parse ts
  return DescriptorFactory.check m helper p

theorem read_only : checked .both true r#"var left="left";var right="right";var inherited={};Object.defineProperty(inherited,"set",{get:function(){return function(q){left=q;};}});var Box=function(){};Box.prototype=inherited;var outer=new Box();Object.defineProperty(outer,"set",{set:function(){}});var dest={};Object.defineProperty(dest,"name",outer);verifyNotWritable(dest,"name");assert.sameValue(left,"left");"# = some true := by kernel_rfl
theorem getter_value : checked .both true r#"var base={};Object.defineProperty(base,"get",{get:function(){return function(){return 7;};}});var Make=function(){};Make.prototype=base;var spec=new Make();var target={};Object.defineProperty(spec,"get",{value:function(){return 19;}});Object.defineProperties(target,{color:spec});verifyEqualTo(target,"color",19);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorFactory.Helper.read_only
#print axioms JsProof.Test262.DescriptorFactory.Helper.getter_value
end JsProof.Test262.DescriptorFactory.Helper
