import Test262IteratorProposalRetained
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalRetained.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalRetained.lexAll s | return false
  return (IteratorProposalRetained.parse ts).isSome

theorem excluded_fresh : admitted r#"let it=[7,4,9].values();assert.sameValue(it.return,undefined);assert.sameValue(it.includes(4),true);let step=[7,4,9].values().next();assert.sameValue(step.done,false);assert.sameValue(step.value,9);"# = false := by kernel_rfl
theorem excluded_flag : admitted r#"let it=[7,4,9].values();assert.sameValue(it.return,undefined);assert.sameValue(it.includes(4),true);let step=it.next();assert.sameValue(other.done,false);assert.sameValue(step.value,9);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalRetained.Boundary.excluded_fresh
#print axioms JsProof.Test262.IteratorProposalRetained.Boundary.excluded_flag

end JsProof.Test262.IteratorProposalRetained.Boundary
