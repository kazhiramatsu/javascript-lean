import Test262DynamicMetadata
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicMetadata.Helper

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := DynamicMetadata.lexAll s | none
  let p ← DynamicMetadata.parse ts
  return DynamicMetadata.check m helper p

theorem four_fresh : checked .both true r#"assert.sameValue(Function().name,"anonymous");verifyNotEnumerable(Function(),"name");verifyNotWritable(Function(),"name");verifyConfigurable(Function(),"name");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DynamicMetadata.Helper.four_fresh
end JsProof.Test262.DynamicMetadata.Helper
