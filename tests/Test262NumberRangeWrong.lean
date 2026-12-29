import Test262NumberRange
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberRange.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := NumberRange.lexAll s | none
  let p ← NumberRange.parse ts
  return NumberRange.check m helper p

theorem upper_nan : checked .both false r#"assert.sameValue(typeof Number.MIN_VALUE,"number");assert(Number.MIN_VALUE>0);assert(Number.MIN_VALUE<Number.NaN)
assert.sameValue(Number.MIN_VALUE /* units */ / 2,0);"# = some false := by kernel_rfl
theorem overstated : checked .both false r#"assert.sameValue(typeof Number.MIN_VALUE,"number");assert(Number.MIN_VALUE>0);assert(Number.MIN_VALUE<1)
assert.sameValue(Number.MIN_VALUE /* units */ / 2,Number.MIN_VALUE);"# = some false := by kernel_rfl
theorem wrong_tag : checked .both false r#"assert.sameValue(typeof Number.MIN_VALUE,"object");assert(Number.MIN_VALUE>0);assert(Number.MIN_VALUE<1)
assert.sameValue(Number.MIN_VALUE /* units */ / 2,0);"# = some false := by kernel_rfl
theorem finite_bounds : checked .both true r#"assert(Number.EPSILON>0);assert(Number.EPSILON<0.0000000000000002);verifyProperty(Number,"EPSILON",{writable:false,enumerable:false,configurable:false,});"# = some false := by kernel_rfl
theorem false_flag : checked .both true r#"assert(Number.EPSILON>0);assert(Number.EPSILON<0.01);verifyProperty(Number,"EPSILON",{writable:false,enumerable:true,configurable:false,});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.NumberRange.Wrong.upper_nan
#print axioms JsProof.Test262.NumberRange.Wrong.overstated
#print axioms JsProof.Test262.NumberRange.Wrong.wrong_tag
#print axioms JsProof.Test262.NumberRange.Wrong.finite_bounds
#print axioms JsProof.Test262.NumberRange.Wrong.false_flag
end JsProof.Test262.NumberRange.Wrong
