import Test262IteratorProposalGroups
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalGroups.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalGroups.lexAll s | none
  let c ← IteratorProposalGroups.parse ts
  return IteratorProposalGroups.check c

theorem sliding_tail : checked r#"function* seq(){yield 2;yield 3;yield 4;}let out=Array.from(seq().windows(2,'allow-partial'));assert.sameValue(out.length,3);"# = some false := by kernel_rfl
theorem wrong_order : checked r#"function* seq(){yield 9;yield 0;}let out=Array.from(seq().chunks(3));assert.compareArray(out[0],[0,9]);"# = some false := by kernel_rfl
theorem alias : checked r#"function* seq(){yield 3;}let out=Array.from(seq().chunks(2));assert.notSameValue(out[0],out[0]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalGroups.Wrong.sliding_tail
#print axioms JsProof.Test262.IteratorProposalGroups.Wrong.wrong_order
#print axioms JsProof.Test262.IteratorProposalGroups.Wrong.alias

end JsProof.Test262.IteratorProposalGroups.Wrong
