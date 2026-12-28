import Test262DescriptorMirror
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorMirror.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorMirror.parse ts
  return DescriptorMirror.check m helper p

theorem still_present : checked .both false r#"var box={x:1};var descriptor=Object.getOwnPropertyDescriptor(box,"x");delete descriptor.configurable;assert("configurable" in descriptor);"# = some false := by kernel_rfl
theorem own_setter : checked .both false r#"var obj={x:1};var saved=Object.getOwnPropertyDescriptor(obj,"x");assert("set" in saved);"# = some false := by kernel_rfl
theorem include_inherited : checked .both false r#"var parent={base:3};var child=Object.create(parent);var out=Object.getOwnPropertyDescriptors(child);assert.sameValue(Object.keys(out).length,1);"# = some false := by kernel_rfl
theorem original_alias : checked .both false r#"var input={key:8};var result=Object.getOwnPropertyDescriptors(input);result.key.value=3;assert.sameValue(input.key,3);"# = some false := by kernel_rfl
theorem non_enum_lost : checked .both false r#"var input={};Object.defineProperty(input,"key",{value:4});var out=Object.getOwnPropertyDescriptors(input);assert.sameValue(Object.keys(out).length,0);"# = some false := by kernel_rfl
theorem nullish_misread : checked .both false r#"assert.throws(TypeError,function(){Object.getOwnPropertyDescriptors(false);});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorMirror.Wrong.still_present
#print axioms JsProof.Test262.DescriptorMirror.Wrong.own_setter
#print axioms JsProof.Test262.DescriptorMirror.Wrong.include_inherited
#print axioms JsProof.Test262.DescriptorMirror.Wrong.original_alias
#print axioms JsProof.Test262.DescriptorMirror.Wrong.non_enum_lost
#print axioms JsProof.Test262.DescriptorMirror.Wrong.nullish_misread
end JsProof.Test262.DescriptorMirror.Wrong
