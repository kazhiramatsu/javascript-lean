import Test262IteratorProposalConstruct
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalConstruct.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalConstruct.lexAll s | none
  let c ← IteratorProposalConstruct.parse ts
  return IteratorProposalConstruct.check c

theorem wrong_static : checked r#"function* source(){ yield 7; } let seq=source(); assert.throws(RangeError, ()=>{ new class extends Iterator {}.includes(3); });"# = some false := by kernel_rfl
theorem no_range : checked r#"function* source(){ yield 7; } let seq=source(); assert.throws(RangeError, ()=>{ new seq.windows(0); });"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalConstruct.Wrong.wrong_static
#print axioms JsProof.Test262.IteratorProposalConstruct.Wrong.no_range

end JsProof.Test262.IteratorProposalConstruct.Wrong
