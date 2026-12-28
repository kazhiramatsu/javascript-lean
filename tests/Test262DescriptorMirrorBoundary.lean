import Test262DescriptorMirror
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorMirror.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (DescriptorMirror.parse ts).isSome

theorem excluded_unobserved : admitted r#"var result=Object.getOwnPropertyDescriptors({key:2});"# = false := by kernel_rfl
theorem excluded_singular_unobserved : admitted r#"var obj={};Object.getOwnPropertyDescriptor(obj,"key");"# = false := by kernel_rfl
theorem excluded_wrong_intrinsic : admitted r#"assert.sameValue(Object.names(Object.getOwnPropertyDescriptors({})).length,0);"# = false := by kernel_rfl
theorem excluded_shadow_global : admitted r#"var Object={};var x=Object.getOwnPropertyDescriptors({});assert(x);"# = false := by kernel_rfl
theorem excluded_spill : admitted r#"var src={item:3};var x=Object.getOwnPropertyDescriptor(src,"item");var seen="value" in x.x;assert(seen);"# = false := by kernel_rfl
theorem excluded_inherited_key : admitted r#"var p={x:true};var d=Object.getOwnPropertyDescriptor(p,"x");assert("toString" in d);"# = false := by kernel_rfl
theorem excluded_unknown_ctor : admitted r#"var p={x:true};var d=Object.getOwnPropertyDescriptor(p,"x");assert(d instanceof Date);"# = false := by kernel_rfl
theorem excluded_accessor_gap : admitted r#"var box={};Object.defineProperty(box,"k",{get:function(){return/*
*/3;}});var d=Object.getOwnPropertyDescriptor(box,"k");assert("set" in d);"# = false := by kernel_rfl
theorem excluded_wrong_name : admitted r#"var p=Object.getOwnPropertyDescriptors(null,null);assert(p);"# = false := by kernel_rfl
theorem excluded_ambiguous_bangs : admitted r#"var p=Object.getOwnPropertyDescriptors({});assert.sameValue(!!p.key===null,false);"# = false := by kernel_rfl
theorem excluded_unexpected_tail : admitted r#"var m=Object.getOwnPropertyDescriptors(false);assert.sameValue(Object.keys(m).length,0);while(true){}"# = false := by kernel_rfl
theorem excluded_impure_predicate : admitted r#"var obj={a:8};var d=Object.getOwnPropertyDescriptor(obj,"a");assert("value" in getDesc());"# = false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorMirror.Boundary.excluded_unobserved
#print axioms JsProof.Test262.DescriptorMirror.Boundary.excluded_singular_unobserved
#print axioms JsProof.Test262.DescriptorMirror.Boundary.excluded_wrong_intrinsic
#print axioms JsProof.Test262.DescriptorMirror.Boundary.excluded_shadow_global
#print axioms JsProof.Test262.DescriptorMirror.Boundary.excluded_spill
#print axioms JsProof.Test262.DescriptorMirror.Boundary.excluded_inherited_key
#print axioms JsProof.Test262.DescriptorMirror.Boundary.excluded_unknown_ctor
#print axioms JsProof.Test262.DescriptorMirror.Boundary.excluded_accessor_gap
#print axioms JsProof.Test262.DescriptorMirror.Boundary.excluded_wrong_name
#print axioms JsProof.Test262.DescriptorMirror.Boundary.excluded_ambiguous_bangs
#print axioms JsProof.Test262.DescriptorMirror.Boundary.excluded_unexpected_tail
#print axioms JsProof.Test262.DescriptorMirror.Boundary.excluded_impure_predicate
end JsProof.Test262.DescriptorMirror.Boundary
