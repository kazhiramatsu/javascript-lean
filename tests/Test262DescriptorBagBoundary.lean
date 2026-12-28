import Test262DescriptorBag
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorBag.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DescriptorBag.lexAll s | return false
  return (DescriptorBag.parse ts).isSome

theorem excluded_array_index : admitted r#"var targetObj={};var box=[];var seen=false;Object.defineProperty(box,"0",{get:function(){seen=this instanceof Array;return {value:7};},enumerable:true});Object.defineProperties(targetObj,box);assert(seen);assert.sameValue(targetObj.packed,7);"# = false := by kernel_rfl
theorem excluded_array_length : admitted r#"var targetObj={};var box=[];var seen=false;Object.defineProperty(box,"length",{get:function(){seen=this instanceof Array;return {value:7};},enumerable:true});Object.defineProperties(targetObj,box);assert(seen);assert.sameValue(targetObj.packed,7);"# = false := by kernel_rfl
theorem excluded_inherited_key : admitted r#"var targetObj={};var box=[];var seen=false;Object.defineProperty(box,"valueOf",{get:function(){seen=this instanceof Array;return {value:7};},enumerable:true});Object.defineProperties(targetObj,box);assert(seen);assert.sameValue(targetObj.packed,7);"# = false := by kernel_rfl
theorem excluded_wrong_subject : admitted r#"var targetObj={};var box=[];var seen=false;Object.defineProperty(other,"packed",{get:function(){seen=this instanceof Array;return {value:7};},enumerable:true});Object.defineProperties(targetObj,box);assert(seen);assert.sameValue(targetObj.packed,7);"# = false := by kernel_rfl
theorem excluded_wrong_target : admitted r#"var targetObj={};var box=[];var seen=false;Object.defineProperty(box,"packed",{get:function(){seen=this instanceof Array;return {value:7};},enumerable:true});Object.defineProperties(other,box);assert(seen);assert.sameValue(targetObj.packed,7);"# = false := by kernel_rfl
theorem excluded_not_flag : admitted r#"var targetObj={};var box=[];var seen=false;Object.defineProperty(box,"packed",{get:function(){other=this instanceof Array;return {value:7};},enumerable:true});Object.defineProperties(targetObj,box);assert(seen);assert.sameValue(targetObj.packed,7);"# = false := by kernel_rfl
theorem excluded_restricted_line : admitted r#"var targetObj={};var box=[];var seen=false;Object.defineProperty(box,"packed",{get:function(){seen=this instanceof Array;return/*
*/{value:7};},enumerable:true});Object.defineProperties(targetObj,box);assert(seen);assert.sameValue(targetObj.packed,7);"# = false := by kernel_rfl
theorem excluded_unknown_prototype : admitted r#"var resultObj={};var parentObj={};var called=false;Object.defineProperty(parentObj,"key",{get:function(){called=this instanceof Object;return 0;},enumerable:true});var Make=function(){};Make.prototype=other;var link=new Make();Object.defineProperty(link,"key",{get:function(){return {set:function(){}};},enumerable:true});Object.defineProperties(resultObj,link);assert.sameValue(called,false);assert(resultObj.hasOwnProperty("key"));assert.sameValue(typeof resultObj.key,"undefined");"# = false := by kernel_rfl
theorem excluded_hidden_setter : admitted r#"var resultObj={};var parentObj={};var called=false;Object.defineProperty(parentObj,"key",{get:function(){called=this instanceof Object;return 0;},enumerable:true});var Make=function(){};Make.prototype=parentObj;var link=new Make();Object.defineProperty(link,"key",{get:function(){return {set:function(){log();}};},enumerable:true});Object.defineProperties(resultObj,link);assert.sameValue(called,false);assert(resultObj.hasOwnProperty("key"));assert.sameValue(typeof resultObj.key,"undefined");"# = false := by kernel_rfl
theorem excluded_field_reentry : admitted r#"var targetObj={};var box=[];var seen=false;Object.defineProperty(box,"packed",{get:function(){seen=this instanceof Array;return {value:box.other};},enumerable:true});Object.defineProperties(targetObj,box);assert(seen);assert.sameValue(targetObj.packed,7);"# = false := by kernel_rfl
theorem excluded_stale_alias : admitted r#"var targetObj={};var targetObj=[];var seen=false;Object.defineProperty(box,"packed",{get:function(){seen=this instanceof Array;return {value:7};},enumerable:true});Object.defineProperties(targetObj,box);assert(seen);assert.sameValue(targetObj.packed,7);"# = false := by kernel_rfl
theorem excluded_math_intrinsic : admitted r#"var reportObj={};Math.PI={value:42};Object.defineProperties(reportObj,Math);assert.sameValue(reportObj.PI,42);"# = false := by kernel_rfl
theorem excluded_math_builtin : admitted r#"var reportObj={};Math.trunc={value:42};Object.defineProperties(reportObj,Math);assert.sameValue(reportObj.trunc,42);"# = false := by kernel_rfl
theorem excluded_extras : admitted r#"var reportObj={};Math.answer={value:42};Object.defineProperties(reportObj,Math);assert.sameValue(reportObj.answer,42);sideEffect();"# = false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorBag.Boundary.excluded_array_index
#print axioms JsProof.Test262.DescriptorBag.Boundary.excluded_array_length
#print axioms JsProof.Test262.DescriptorBag.Boundary.excluded_inherited_key
#print axioms JsProof.Test262.DescriptorBag.Boundary.excluded_wrong_subject
#print axioms JsProof.Test262.DescriptorBag.Boundary.excluded_wrong_target
#print axioms JsProof.Test262.DescriptorBag.Boundary.excluded_not_flag
#print axioms JsProof.Test262.DescriptorBag.Boundary.excluded_restricted_line
#print axioms JsProof.Test262.DescriptorBag.Boundary.excluded_unknown_prototype
#print axioms JsProof.Test262.DescriptorBag.Boundary.excluded_hidden_setter
#print axioms JsProof.Test262.DescriptorBag.Boundary.excluded_field_reentry
#print axioms JsProof.Test262.DescriptorBag.Boundary.excluded_stale_alias
#print axioms JsProof.Test262.DescriptorBag.Boundary.excluded_math_intrinsic
#print axioms JsProof.Test262.DescriptorBag.Boundary.excluded_math_builtin
#print axioms JsProof.Test262.DescriptorBag.Boundary.excluded_extras

end JsProof.Test262.DescriptorBag.Boundary
