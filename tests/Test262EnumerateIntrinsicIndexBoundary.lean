import Test262EnumerateIntrinsicIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateIntrinsicIndex.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := EnumerateIntrinsicIndex.lexAll s | return false
  return (EnumerateIntrinsicIndex.parse ts).isSome

theorem excluded_wrong_comparison : admitted r#"var keys=Object.getOwnPropertyNames(Object); assert(keys.indexOf("length") > 0, "arity"); assert(keys.indexOf("is") > -1); assert(keys.indexOf("defineProperties") > -1);"# = false := by kernel_rfl
theorem excluded_misspelled_target : admitted r#"var keys=Object.getOwnPropertyNames(Function); assert(keys.indexOf("length") > -1, "arity"); assert(keys.indexOf("is") > -1); assert(keys.indexOf("defineProperties") > -1);"# = false := by kernel_rfl
theorem excluded_other_var : admitted r#"var keys=Object.getOwnPropertyNames(Object); assert(other.indexOf("length") > -1, "arity"); assert(keys.indexOf("is") > -1); assert(keys.indexOf("defineProperties") > -1);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var assert=Object.getOwnPropertyNames(Object); assert(assert.indexOf("length") > -1, "arity"); assert(assert.indexOf("is") > -1); assert(assert.indexOf("defineProperties") > -1);"# = false := by kernel_rfl
theorem excluded_no_checks : admitted r#"var keys=Object.getOwnPropertyNames(Object);"# = false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateIntrinsicIndex.Boundary.excluded_wrong_comparison
#print axioms JsProof.Test262.EnumerateIntrinsicIndex.Boundary.excluded_misspelled_target
#print axioms JsProof.Test262.EnumerateIntrinsicIndex.Boundary.excluded_other_var
#print axioms JsProof.Test262.EnumerateIntrinsicIndex.Boundary.excluded_shadow
#print axioms JsProof.Test262.EnumerateIntrinsicIndex.Boundary.excluded_no_checks

end JsProof.Test262.EnumerateIntrinsicIndex.Boundary
