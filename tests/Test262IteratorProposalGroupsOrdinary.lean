import Test262IteratorProposalGroups
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalGroups.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalGroups.lexAll s | none
  let c ← IteratorProposalGroups.parse ts
  return IteratorProposalGroups.check c

theorem two_copies : checked r#"function* numbers(){yield 1;yield 1;yield 1;}let out = Array.from(numbers().windows(2));assert.sameValue(out.length,2);assert(Array.isArray(out[0]));assert.notSameValue(out[0], out[1]);"# = some true := by kernel_rfl
theorem partial_window : checked r#"function* seq(){yield 5;yield 8;}let groups;groups=Array.from(seq().windows(3,'allow-partial'));assert.compareArray(groups[0],[5,8]);groups=Array.from(seq().windows(3));assert.sameValue(groups.length,0);"# = some true := by kernel_rfl
theorem counter : checked r#"function* range(hi){for(let k=0;k<hi;++k){yield k;}}let out=Array.from(range(3).chunks(2));assert.compareArray(out[1],[2]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalGroups.Ordinary.two_copies
#print axioms JsProof.Test262.IteratorProposalGroups.Ordinary.partial_window
#print axioms JsProof.Test262.IteratorProposalGroups.Ordinary.counter

end JsProof.Test262.IteratorProposalGroups.Ordinary
