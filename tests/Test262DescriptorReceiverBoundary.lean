import Test262DescriptorReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorReceiver.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (DescriptorReceiver.parse ts).isSome

theorem excluded_invocation : admitted r#"var box={}; var f=function(){}; Object.defineProperty(box,'prop',f); f(); assert(true);"# = false := by kernel_rfl
theorem excluded_array_index : admitted r#"var box={}; var d=[3]; Object.defineProperty(box,'prop',d); assert.sameValue(d[0],3);"# = false := by kernel_rfl
theorem excluded_metadata : admitted r#"var box={}; var f=function(a,b){return a+b;}; Object.defineProperty(box,'prop',f); assert.sameValue(f.length,2);"# = false := by kernel_rfl
theorem excluded_global_collision : admitted r#"var value=7; var box={}; Object.defineProperty(box,'prop',this); assert.sameValue(box.prop,7);"# = false := by kernel_rfl
theorem excluded_array_effect : admitted r#"var box={}; var attrs=[alert(1)]; Object.defineProperty(box,'prop',attrs); assert(true);"# = false := by kernel_rfl
theorem excluded_aliased : admitted r#"var box={}; var d=[]; var attrs=d; Object.defineProperty(box,'prop',attrs); assert(true);"# = false := by kernel_rfl
theorem excluded_header : admitted r#"var box={}; var f=function(a,a){return a+a;}; Object.defineProperty(box,'prop',f); assert(true);"# = false := by kernel_rfl
theorem excluded_return_line : admitted r#"var box={}; var f=function(a,b){return
 a+b;}; Object.defineProperty(box,'prop',f); assert(true);"# = false := by kernel_rfl
theorem excluded_prototype_escape : admitted r#"var box={}; Object.prototype.value=1; Object.defineProperty(box,'prop',this); assert.sameValue(box.prop,1);"# = false := by kernel_rfl

theorem excluded_global_value : admitted r#"var box={}; var d={value:this}; Object.defineProperty(box,'note',d); assert(true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorReceiver.Boundary.excluded_global_value
#print axioms JsProof.Test262.DescriptorReceiver.Boundary.excluded_invocation
#print axioms JsProof.Test262.DescriptorReceiver.Boundary.excluded_array_index
#print axioms JsProof.Test262.DescriptorReceiver.Boundary.excluded_metadata
#print axioms JsProof.Test262.DescriptorReceiver.Boundary.excluded_global_collision
#print axioms JsProof.Test262.DescriptorReceiver.Boundary.excluded_array_effect
#print axioms JsProof.Test262.DescriptorReceiver.Boundary.excluded_aliased
#print axioms JsProof.Test262.DescriptorReceiver.Boundary.excluded_header
#print axioms JsProof.Test262.DescriptorReceiver.Boundary.excluded_return_line
#print axioms JsProof.Test262.DescriptorReceiver.Boundary.excluded_prototype_escape
end JsProof.Test262.DescriptorReceiver.Boundary
