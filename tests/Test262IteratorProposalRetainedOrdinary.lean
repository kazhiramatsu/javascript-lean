import Test262IteratorProposalRetained
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalRetained.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalRetained.lexAll s | none
  let c ← IteratorProposalRetained.parse ts
  return IteratorProposalRetained.check c

theorem retained : checked r#"let it=[7,4,9].values();assert.sameValue(it.return,undefined);assert.sameValue(it.includes(4),true);let step=it.next();assert.sameValue(step.done,false);assert.sameValue(step.value,9);"# = some true := by kernel_rfl
theorem ended : checked r#"let it=[7,4,9].values();assert.sameValue(it.return,undefined);assert.sameValue(it.includes(9),true);let step=it.next();assert.sameValue(step.done,true);assert.sameValue(step.value,undefined);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalRetained.Ordinary.retained
#print axioms JsProof.Test262.IteratorProposalRetained.Ordinary.ended

end JsProof.Test262.IteratorProposalRetained.Ordinary
