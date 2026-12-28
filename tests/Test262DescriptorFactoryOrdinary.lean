import Test262DescriptorFactory
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorFactory.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorFactory.parse ts
  return DescriptorFactory.check m helper p

theorem method_identity : checked .both false r#"var base={};Object.defineProperty(base,"get",{get:function(){return function(){return 7;};}});var Make=function(){};Make.prototype=base;var spec=new Make();var target={};Object.defineProperty(target,"a",spec);Object.defineProperty(target,"b",spec);var descA=Object.getOwnPropertyDescriptor(target,"a");var descB=Object.getOwnPropertyDescriptor(target,"b");assert.notSameValue(descA.get,descB.get);assert.sameValue(target.b,7);"# = some true := by kernel_rfl
theorem own_data : checked .both false r#"var base={};Object.defineProperty(base,"get",{get:function(){return function(){return 7;};}});var Make=function(){};Make.prototype=base;var spec=new Make();var target={};Object.defineProperty(spec,"get",{value:function(){return 19;}});Object.defineProperties(target,{color:spec});assert.sameValue(target.color,19);"# = some true := by kernel_rfl
theorem own_assignment : checked .both false r#"var left="left";var right="right";var inherited={};Object.defineProperty(inherited,"set",{get:function(){return function(q){left=q;};}});var Box=function(){};Box.prototype=inherited;var outer=new Box();Object.defineProperty(outer,"set",{get:function(){return function(n){right=n;};}});var dest={};Object.defineProperty(dest,"name",outer);dest.name="updated";assert.sameValue(left,"left");assert.sameValue(right,"updated");"# = some true := by kernel_rfl
theorem read_undefined : checked .both false r#"var left="left";var right="right";var inherited={};Object.defineProperty(inherited,"set",{get:function(){return function(q){left=q;};}});var Box=function(){};Box.prototype=inherited;var outer=new Box();Object.defineProperty(outer,"set",{set:function(){}});var dest={};Object.defineProperty(dest,"name",outer);assert.sameValue(typeof(dest.name),"undefined");assert(dest.hasOwnProperty("name"));"# = some true := by kernel_rfl
theorem inherited_data : checked .both false r#"var base={};Object.defineProperty(base,"get",{get:function(){return function(){return 7;};}});var Make=function(){};Make.prototype=base;var spec=new Make();var target={};Object.defineProperties(target,{index:spec});assert.sameValue(target.index,7);"# = some true := by kernel_rfl
theorem old_label : checked .both false r#"var left="left";var right="right";var inherited={};Object.defineProperty(inherited,"set",{get:function(){return function(q){left=q;};}});var Box=function(){};Box.prototype=inherited;var outer=new Box();var ref={};Object.defineProperties(ref,{text:outer});ref.text="set";assert.sameValue(left,"set");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorFactory.Ordinary.method_identity
#print axioms JsProof.Test262.DescriptorFactory.Ordinary.own_data
#print axioms JsProof.Test262.DescriptorFactory.Ordinary.own_assignment
#print axioms JsProof.Test262.DescriptorFactory.Ordinary.read_undefined
#print axioms JsProof.Test262.DescriptorFactory.Ordinary.inherited_data
#print axioms JsProof.Test262.DescriptorFactory.Ordinary.old_label
end JsProof.Test262.DescriptorFactory.Ordinary
