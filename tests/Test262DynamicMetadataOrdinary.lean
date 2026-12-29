import Test262DynamicMetadata
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicMetadata.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := DynamicMetadata.lexAll s | none
  let p ← DynamicMetadata.parse ts
  return DynamicMetadata.check m helper p

theorem constructor_link : checked .both false r#"var wrapped = new Function();assert.sameValue(wrapped.constructor,Function);assert.notSameValue(wrapped,Function);"# = some true := by kernel_rfl
theorem tag_function : checked .both false r#"var tagged=Function();assert.sameValue(Object.prototype.toString.call(tagged),"[object Function]");"# = some true := by kernel_rfl
theorem call_kind : checked .both false r#"var wrapped = new Function();assert.sameValue(typeof wrapped.call,"function");assert.sameValue(typeof wrapped.call.length,"number");assert.sameValue(wrapped.call.length,1);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DynamicMetadata.Ordinary.constructor_link
#print axioms JsProof.Test262.DynamicMetadata.Ordinary.tag_function
#print axioms JsProof.Test262.DynamicMetadata.Ordinary.call_kind
end JsProof.Test262.DynamicMetadata.Ordinary
