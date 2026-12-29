import Test262DescriptorCapture
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorCapture.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DescriptorCapture.lexAll s | none
  let c ← DescriptorCapture.parse ts
  return DescriptorCapture.check false c

theorem captured : checked r#"var expose=function(x,y){return arguments;};var sample=expose('q',3);assert.sameValue(sample[1],3);"# = some true := by kernel_rfl
theorem truth : checked r#"var token={};var receive=function(i,j){return arguments;};Object.defineProperties(token,{test:{enumerable:receive()}});assert(token.propertyIsEnumerable('test'));"# = some true := by kernel_rfl
theorem closed : checked r#"var values=function(){return arguments;}();Object.preventExtensions(values);assert(!Object.isExtensible(values));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorCapture.Ordinary.captured
#print axioms JsProof.Test262.DescriptorCapture.Ordinary.truth
#print axioms JsProof.Test262.DescriptorCapture.Ordinary.closed

end JsProof.Test262.DescriptorCapture.Ordinary
