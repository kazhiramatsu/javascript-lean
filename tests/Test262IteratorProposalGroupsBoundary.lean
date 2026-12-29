import Test262IteratorProposalGroups
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalGroups.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalGroups.lexAll s | return false
  return (IteratorProposalGroups.parse ts).isSome

theorem excluded_split : admitted r#"function* range(hi){for(let k=0;k<hi;+ +k){yield k;}}let out=Array.from(range(3).chunks(2));assert.compareArray(out[1],[2]);"# = false := by kernel_rfl
theorem excluded_retried : admitted r#"function* numbers(){yield
1;yield 1;yield 1;}let out = Array.from(numbers().windows(2));assert.sameValue(out.length,2);assert(Array.isArray(out[0]));assert.notSameValue(out[0], out[1]);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function* numbers(){yield 1;yield 1;yield 1;}let Array = Array.from(numbers().windows(2));assert.sameValue(Array.length,2);assert(Array.isArray(Array[0]));assert.notSameValue(Array[0], Array[1]);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalGroups.Boundary.excluded_split
#print axioms JsProof.Test262.IteratorProposalGroups.Boundary.excluded_retried
#print axioms JsProof.Test262.IteratorProposalGroups.Boundary.excluded_shadow

end JsProof.Test262.IteratorProposalGroups.Boundary
