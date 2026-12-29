import Test262EnumerationIntrinsic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EnumerationIntrinsic.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := EnumerationIntrinsic.lexAll s | none
  let p ← EnumerationIntrinsic.parse ts
  return EnumerationIntrinsic.check m helper p

theorem first_fails : checked .both false r#"var pair={get left(){throw new RangeError("first");},get right(){throw new Test262Error("later");}};assert.throws(RangeError,function(){Object.values(pair);});"# = some true := by kernel_rfl
theorem overwritten_keys : checked .both false r#"function trap(){throw new Test262Error("unused");}Object.keys=trap;assert.sameValue(Object.keys,trap);assert.sameValue(Object.entries({visible:5}).length,1);"# = some true := by kernel_rfl
theorem string_descriptors : checked .both false r#"function trap(){throw new Test262Error("unused");}trap.keys=Object.keys;trap.getOwnPropertyDescriptors=Object.getOwnPropertyDescriptors;var holder=this;holder.Object=trap;assert.sameValue(Object,trap);assert.sameValue(Object.keys(Object.getOwnPropertyDescriptors("xy")).length,3);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.EnumerationIntrinsic.Ordinary.first_fails
#print axioms JsProof.Test262.EnumerationIntrinsic.Ordinary.overwritten_keys
#print axioms JsProof.Test262.EnumerationIntrinsic.Ordinary.string_descriptors
end JsProof.Test262.EnumerationIntrinsic.Ordinary
