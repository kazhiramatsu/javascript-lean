import Test262IteratorProposalSurface
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalSurface.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalSurface.lexAll s | none
  let c ← IteratorProposalSurface.parse ts
  return IteratorProposalSurface.check c

theorem not_missing : checked r#"assert.sameValue(typeof Iterator.prototype.includes,'undefined');"# = some false := by kernel_rfl
theorem deeper : checked r#"assert.sameValue(Object.getPrototypeOf(Iterator.prototype.chunks),Object.prototype);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalSurface.Wrong.not_missing
#print axioms JsProof.Test262.IteratorProposalSurface.Wrong.deeper

end JsProof.Test262.IteratorProposalSurface.Wrong
