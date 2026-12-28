import Test262DescriptorFactory
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorFactory.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (DescriptorFactory.parse ts).isSome

theorem excluded_broken_return : admitted r#"var base={};Object.defineProperty(base,"get",{get:function(){return/*
*/function(){return 7;};}});var Make=function(){};Make.prototype=base;var spec=new Make();var target={};Object.defineProperty(spec,"get",{value:function(){return 19;}});Object.defineProperties(target,{color:spec});assert.sameValue(target.color,19);"# = false := by kernel_rfl
theorem excluded_misspelled_slot : admitted r#"var base={};Object.defineProperty(base,"g",{get:function(){return function(){return 7;};}});var Make=function(){};Make.prototype=base;var spec=new Make();var target={};Object.defineProperty(spec,"get",{value:function(){return 19;}});Object.defineProperties(target,{color:spec});assert.sameValue(target.color,7);"# = false := by kernel_rfl
theorem excluded_use_alias : admitted r#"var base={};Object.defineProperty(base,"get",{get:function(){return function(){return 7;};}});var Make=function(){};Make.prototype=base;var spec=new Make();var target={};var f=Object.defineProperty;f(target,"a",spec);assert.sameValue(target.a,7);"# = false := by kernel_rfl
theorem excluded_missing_argument : admitted r#"var base={};Object.defineProperty(base,"get",{get:function(){return function(){return 7;};}});var Make=function(){};Make.prototype=base;var spec=new Make();var target={};Object.defineProperty(target,"a");assert.sameValue(target.a,7);"# = false := by kernel_rfl
theorem excluded_with_parameter : admitted r#"var base={};Object.defineProperty(base,"get",{get:function(v){return function(){return 7;};}});var Make=function(){};Make.prototype=base;var spec=new Make();var target={};Object.defineProperty(spec,"get",{value:function(){return 19;}});Object.defineProperties(target,{color:spec});assert.sameValue(target.color,19);"# = false := by kernel_rfl
theorem excluded_bad_param : admitted r#"var left="left";var right="right";var inherited={};Object.defineProperty(inherited,"set",{get:function(){return function(q){left=right;};}});var Box=function(){};Box.prototype=inherited;var outer=new Box();Object.defineProperty(outer,"set",{get:function(){return function(n){right=n;};}});var dest={};Object.defineProperty(dest,"name",outer);dest.name="updated";assert.sameValue(left,"left");"# = false := by kernel_rfl
theorem excluded_wrong_outer : admitted r#"var base={};Object.defineProperty(base,"get",{get:function(){throw function(){return 7;};}});var Make=function(){};Make.prototype=base;var spec=new Make();var target={};Object.defineProperty(spec,"get",{value:function(){return 19;}});Object.defineProperties(target,{color:spec});assert.sameValue(target.color,19);"# = false := by kernel_rfl
theorem excluded_hidden_write : admitted r#"var base={};Object.defineProperty(base,"get",{get:function(){return function(){base.a=1;return 7;};}});var Make=function(){};Make.prototype=base;var spec=new Make();var target={};Object.defineProperty(spec,"get",{value:function(){return 19;}});Object.defineProperties(target,{color:spec});assert.sameValue(target.color,19);"# = false := by kernel_rfl
theorem excluded_no_observation : admitted r#"var left="left";var right="right";var inherited={};Object.defineProperty(inherited,"set",{get:function(){return function(q){left=q;};}});var Box=function(){};Box.prototype=inherited;var outer=new Box();Object.defineProperty(outer,"set",{get:function(){return function(n){right=n;};}});var dest={};Object.defineProperty(dest,"name",outer);dest.name="updated";"# = false := by kernel_rfl
theorem excluded_appended : admitted r#"var base={};Object.defineProperty(base,"get",{get:function(){return function(){return 7;};}});var Make=function(){};Make.prototype=base;var spec=new Make();var target={};Object.defineProperty(spec,"get",{value:function(){return 19;}});Object.defineProperties(target,{color:spec});assert.sameValue(target.color,19);throw 7;"# = false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorFactory.Boundary.excluded_broken_return
#print axioms JsProof.Test262.DescriptorFactory.Boundary.excluded_misspelled_slot
#print axioms JsProof.Test262.DescriptorFactory.Boundary.excluded_use_alias
#print axioms JsProof.Test262.DescriptorFactory.Boundary.excluded_missing_argument
#print axioms JsProof.Test262.DescriptorFactory.Boundary.excluded_with_parameter
#print axioms JsProof.Test262.DescriptorFactory.Boundary.excluded_bad_param
#print axioms JsProof.Test262.DescriptorFactory.Boundary.excluded_wrong_outer
#print axioms JsProof.Test262.DescriptorFactory.Boundary.excluded_hidden_write
#print axioms JsProof.Test262.DescriptorFactory.Boundary.excluded_no_observation
#print axioms JsProof.Test262.DescriptorFactory.Boundary.excluded_appended
end JsProof.Test262.DescriptorFactory.Boundary
