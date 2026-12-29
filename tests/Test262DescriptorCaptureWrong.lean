import Test262DescriptorCapture
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorCapture.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DescriptorCapture.lexAll s | none
  let c ← DescriptorCapture.parse ts
  return DescriptorCapture.check false c

theorem wrong_value : checked r#"var expose=function(x,y){return arguments;};var sample=expose('q',3);assert.sameValue(sample[0],3);"# = some false := by kernel_rfl
theorem changed_fn : checked r#"var expose=function(x){return 5;};var sample=expose(0);assert.sameValue(sample[0],0);"# = some false := by kernel_rfl
theorem replaced : checked r#"var expose=function(x,y){return arguments;};expose=function(){return 0;};var sample=expose('q',3);assert.sameValue(sample[1],3);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorCapture.Wrong.wrong_value
#print axioms JsProof.Test262.DescriptorCapture.Wrong.changed_fn
#print axioms JsProof.Test262.DescriptorCapture.Wrong.replaced

end JsProof.Test262.DescriptorCapture.Wrong
