import Test262DescriptorHidden
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorHidden.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorHidden.parse ts
  return DescriptorHidden.check m helper p

theorem visible : checked .both false r#"var t={}; Object.defineProperty(t,'x',{value:1,enumerable:true}); for(var p in t){assert.notSameValue(p,'x');}"# = some false := by kernel_rfl
theorem ancestor : checked .both false r#"var t={}; Object.defineProperty(t,'x',{value:1,enumerable:true}); var leaf=Object.create(t); for(var p in leaf){assert.notSameValue(p,'x');}"# = some false := by kernel_rfl
theorem wrong_last : checked .both false r#"var t={}; Object.defineProperty(t,'x',{value:1,enumerable:true}); for(var p in t){assert.notSameValue(p,'other');} assert.sameValue(p,undefined);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorHidden.Wrong.visible
#print axioms JsProof.Test262.DescriptorHidden.Wrong.ancestor
#print axioms JsProof.Test262.DescriptorHidden.Wrong.wrong_last
end JsProof.Test262.DescriptorHidden.Wrong
