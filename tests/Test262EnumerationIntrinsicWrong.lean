import Test262EnumerationIntrinsic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EnumerationIntrinsic.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := EnumerationIntrinsic.lexAll s | none
  let p ← EnumerationIntrinsic.parse ts
  return EnumerationIntrinsic.check m helper p

theorem first_error : checked .both false r#"var pair={get left(){throw new RangeError("first");},get right(){throw new Test262Error("later");}};assert.throws(Test262Error,function(){Object.values(pair);});"# = some false := by kernel_rfl
theorem wrong_length : checked .both false r#"function trap(){throw new Test262Error("unused");}Object.keys=trap;assert.sameValue(Object.keys,trap);assert.sameValue(Object.entries({visible:5}).length,0);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.EnumerationIntrinsic.Wrong.first_error
#print axioms JsProof.Test262.EnumerationIntrinsic.Wrong.wrong_length
end JsProof.Test262.EnumerationIntrinsic.Wrong
