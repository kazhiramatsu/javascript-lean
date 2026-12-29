import Test262DynamicMetadata
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicMetadata.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := DynamicMetadata.lexAll s | none
  let p ← DynamicMetadata.parse ts
  return DynamicMetadata.check m helper p

theorem wrong_identity : checked .both false r#"var wrapped = new Function();assert.sameValue(wrapped,Function);"# = some false := by kernel_rfl
theorem wrong_tag : checked .both false r#"var wrapped = new Function();assert.sameValue(Object.prototype.toString.call(wrapped),"[object Object]");"# = some false := by kernel_rfl
theorem wrong_arity : checked .both false r#"var wrapped = new Function();assert.sameValue(wrapped.call.length,0);"# = some false := by kernel_rfl
theorem wrong_name : checked .both true r#"assert.sameValue(Function().name,"unnamed");verifyNotEnumerable(Function(),"name");verifyNotWritable(Function(),"name");verifyConfigurable(Function(),"name");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DynamicMetadata.Wrong.wrong_identity
#print axioms JsProof.Test262.DynamicMetadata.Wrong.wrong_tag
#print axioms JsProof.Test262.DynamicMetadata.Wrong.wrong_arity
#print axioms JsProof.Test262.DynamicMetadata.Wrong.wrong_name
end JsProof.Test262.DynamicMetadata.Wrong
