import Test262NumberRange
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberRange.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := NumberRange.lexAll s | return false
  return (NumberRange.parse ts).isSome

theorem excluded_missing_break : admitted r#"assert.sameValue(typeof Number.MIN_VALUE,"number");assert(Number.MIN_VALUE>0);assert(Number.MIN_VALUE<1) assert.sameValue(Number.MIN_VALUE /* units */ / 2,0);"# = false := by kernel_rfl
theorem excluded_same_line : admitted r#"assert.sameValue(typeof Number.MIN_VALUE,"number");assert(Number.MIN_VALUE>0);assert(Number.MIN_VALUE<1)/*block*/assert.sameValue(Number.MIN_VALUE /* units */ / 2,0);"# = false := by kernel_rfl
theorem excluded_different_key : admitted r#"assert.sameValue(typeof Number.MIN_VALUE,"number");assert(Number.MIN_VALUE>0);assert(Number.MIN_VALUE<1)
assert.sameValue(Number.EPSILON /* units */ / 2,0);"# = false := by kernel_rfl
theorem excluded_joined_operand : admitted r#"assert.sameValue(typeof Number.MIN_VALUE,"number");assert(Number.MIN_VALUE>0);assert(Number.MIN_VALUE<1)
assert.sameValue(Number.MIN_VALUE /* units */ / 2n,0);"# = false := by kernel_rfl
theorem excluded_assignment : admitted r#"assert.sameValue(typeof Number.MIN_VALUE,"number");assert(Number.MIN_VALUE>0);assert(Number.MIN_VALUE<1)
assert.sameValue(Number.MIN_VALUE /* units */ /= 2,0);"# = false := by kernel_rfl
theorem excluded_mutated_owner : admitted r#"assert(Number.EPSILON>0);assert(Number.EPSILON<0.01);verifyProperty(Math,"EPSILON",{writable:false,enumerable:false,configurable:false,});"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"assert.sameValue(typeof Number.MIN_VALUE,"number");assert(Number.MIN_VALUE>0);assert(Number.MIN_VALUE<1)
assert.sameValue(Number.MIN_VALUE /* units */ / 2,0);void 0;"# = false := by kernel_rfl
theorem excluded_double_dot : admitted r#"assert(Number.EPSILON>0);assert(Number.EPSILON<0..01);verifyProperty(Number,"EPSILON",{writable:false,enumerable:false,configurable:false,});"# = false := by kernel_rfl

#print axioms JsProof.Test262.NumberRange.Boundary.excluded_missing_break
#print axioms JsProof.Test262.NumberRange.Boundary.excluded_same_line
#print axioms JsProof.Test262.NumberRange.Boundary.excluded_different_key
#print axioms JsProof.Test262.NumberRange.Boundary.excluded_joined_operand
#print axioms JsProof.Test262.NumberRange.Boundary.excluded_assignment
#print axioms JsProof.Test262.NumberRange.Boundary.excluded_mutated_owner
#print axioms JsProof.Test262.NumberRange.Boundary.excluded_extra
#print axioms JsProof.Test262.NumberRange.Boundary.excluded_double_dot
end JsProof.Test262.NumberRange.Boundary
