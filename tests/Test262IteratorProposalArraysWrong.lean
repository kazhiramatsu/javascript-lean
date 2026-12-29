import Test262IteratorProposalArrays
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalArrays.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalArrays.lexAll s | none
  let c ← IteratorProposalArrays.parse ts
  return IteratorProposalArrays.check c

theorem zero_miss : checked r#"assert.sameValue([-0].values().includes(+0),false);"# = some false := by kernel_rfl
theorem strict_nan : checked r#"assert.sameValue([NaN,NaN].values().includes(NaN),false);"# = some false := by kernel_rfl
theorem new_symbol : checked r#"let x=Symbol('q');assert.sameValue([x].values().includes(Symbol('q')),true);"# = some false := by kernel_rfl
theorem skipped : checked r#"assert.sameValue([9].values().includes(9,1),true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalArrays.Wrong.zero_miss
#print axioms JsProof.Test262.IteratorProposalArrays.Wrong.strict_nan
#print axioms JsProof.Test262.IteratorProposalArrays.Wrong.new_symbol
#print axioms JsProof.Test262.IteratorProposalArrays.Wrong.skipped

end JsProof.Test262.IteratorProposalArrays.Wrong
