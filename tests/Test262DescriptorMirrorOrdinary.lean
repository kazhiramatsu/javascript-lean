import Test262DescriptorMirror
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorMirror.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorMirror.parse ts
  return DescriptorMirror.check m helper p

theorem field_copy : checked .both false r#"var rec={status:5};var mirror=Object.getOwnPropertyDescriptor(rec,"status");var before=("writable" in mirror);delete mirror.writable;var after="writable" in mirror;assert(before);assert.sameValue(after,false);assert.sameValue(rec.status,5);"# = some true := by kernel_rfl
theorem function_reference : checked .both false r#"var rec={};var fetch=function(){return 7;};Object.defineProperty(rec,"answer",{get:fetch});var saved=Object.getOwnPropertyDescriptor(rec,"answer");assert("set" in saved);assert.sameValue(saved.get,fetch);assert.sameValue(saved.set,undefined);"# = some true := by kernel_rfl
theorem membership : checked .both false r#"var box={slot:true};var snapshot=Object.getOwnPropertyDescriptor(box,"slot");assert(snapshot instanceof Object);"# = some true := by kernel_rfl
theorem text_result : checked .both false r#"var list=Object.getOwnPropertyDescriptors("xy");assert.sameValue(Object.keys(list).length,3);assert.sameValue(list[1].value,"y");assert.sameValue(list.length.value,2);assert.sameValue(list.length.enumerable,false);"# = some true := by kernel_rfl
theorem symbol_result : checked .both false r#"var token=Symbol("tag");var tokenValue={};var input={tag:1};Object.defineProperty(input,token,{value:tokenValue});var result=Object.getOwnPropertyDescriptors(input);assert.sameValue(Object.keys(result).length,1);assert.sameValue(Object.getOwnPropertySymbols(result).length,1);assert.sameValue(result[token].value,tokenValue);assert.sameValue(result[token].enumerable,false);"# = some true := by kernel_rfl
theorem primitive_set : checked .both false r#"assert.sameValue(Object.keys(Object.getOwnPropertyDescriptors(Math.PI)).length,0);assert.sameValue(Object.keys(Object.getOwnPropertyDescriptors(-0)).length,0);assert.sameValue(Object.keys(Object.getOwnPropertyDescriptors(Symbol())).length,0);"# = some true := by kernel_rfl
theorem bad_coercion : checked .both false r#"assert.throws(TypeError,function(){Object.getOwnPropertyDescriptors(null);});assert.throws(TypeError,function(){Object.getOwnPropertyDescriptors(undefined);});"# = some true := by kernel_rfl
theorem member_prototype : checked .both false r#"assert.sameValue(Object.getPrototypeOf(Object.getOwnPropertyDescriptors({key:2})),Object.prototype);"# = some true := by kernel_rfl
theorem no_read : checked .both false r#"var input={};var count=0;var hook=function(v){count=v;};Object.defineProperty(input,"event",{set:hook});var result=Object.getOwnPropertyDescriptors(input);assert.sameValue(result.event.set,hook);assert.sameValue(result.event.get,undefined);assert.sameValue(count,0);"# = some true := by kernel_rfl
theorem primitive_only : checked .both false r#"Object.getOwnPropertyDescriptor(-7,"data");"# = some true := by kernel_rfl
theorem independent_descriptors : checked .both false r#"var obj={x:1,y:1};var pair=Object.getOwnPropertyDescriptors(obj);assert.notSameValue(pair.x,pair.y);delete pair.x.value;assert.sameValue(pair.y.value,1);assert.sameValue(obj.x,1);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorMirror.Ordinary.field_copy
#print axioms JsProof.Test262.DescriptorMirror.Ordinary.function_reference
#print axioms JsProof.Test262.DescriptorMirror.Ordinary.membership
#print axioms JsProof.Test262.DescriptorMirror.Ordinary.text_result
#print axioms JsProof.Test262.DescriptorMirror.Ordinary.symbol_result
#print axioms JsProof.Test262.DescriptorMirror.Ordinary.primitive_set
#print axioms JsProof.Test262.DescriptorMirror.Ordinary.bad_coercion
#print axioms JsProof.Test262.DescriptorMirror.Ordinary.member_prototype
#print axioms JsProof.Test262.DescriptorMirror.Ordinary.no_read
#print axioms JsProof.Test262.DescriptorMirror.Ordinary.primitive_only
#print axioms JsProof.Test262.DescriptorMirror.Ordinary.independent_descriptors
end JsProof.Test262.DescriptorMirror.Ordinary
