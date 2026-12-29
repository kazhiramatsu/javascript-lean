import Test262IteratorProposalSurface
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalSurface.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalSurface.lexAll s | none
  let c ← IteratorProposalSurface.parse ts
  return IteratorProposalSurface.check c

theorem own_function : checked r#"assert.sameValue(typeof Iterator.prototype.windows,'function','callable');"# = some true := by kernel_rfl
theorem parent_identity : checked r#"assert.sameValue(Object.getPrototypeOf(Iterator.prototype.includes),Function.prototype,'intrinsic');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalSurface.Ordinary.own_function
#print axioms JsProof.Test262.IteratorProposalSurface.Ordinary.parent_identity

end JsProof.Test262.IteratorProposalSurface.Ordinary
