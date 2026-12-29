import Test262DescriptorCapture
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorCapture.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DescriptorCapture.lexAll s | return false
  return (DescriptorCapture.parse ts).isSome

theorem excluded_duplicate : admitted r#"var expose=function(x,x){return arguments;};var sample=expose('q',3);assert.sameValue(sample[1],3);"# = false := by kernel_rfl
theorem excluded_dynamic : admitted r#"var expose=function(x,y){return arguments;};var sample=expose('q',f());assert.sameValue(sample[1],3);"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"var expose=function(x,y){return
arguments;};var sample=expose('q',3);assert.sameValue(sample[1],3);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var v;(function(v){v=arguments;}(1));assert(v);"# = false := by kernel_rfl
theorem excluded_hidden : admitted r#"var expose=function(x,arguments){return arguments;};var sample=expose('q',3);assert.sameValue(sample[1],3);"# = false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorCapture.Boundary.excluded_duplicate
#print axioms JsProof.Test262.DescriptorCapture.Boundary.excluded_dynamic
#print axioms JsProof.Test262.DescriptorCapture.Boundary.excluded_restricted
#print axioms JsProof.Test262.DescriptorCapture.Boundary.excluded_alias
#print axioms JsProof.Test262.DescriptorCapture.Boundary.excluded_hidden

end JsProof.Test262.DescriptorCapture.Boundary
