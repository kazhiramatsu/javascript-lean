import Test262IteratorProposalSurface
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalSurface.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalSurface.lexAll s | return false
  return (IteratorProposalSurface.parse ts).isSome

theorem excluded_native : admitted r#"assert.sameValue(typeof Iterator.prototype.filter,'function');"# = false := by kernel_rfl
theorem excluded_static_member : admitted r#"assert.sameValue(typeof Iterator.windows,'function');"# = false := by kernel_rfl
theorem excluded_mutated : admitted r#"delete Iterator.prototype.chunks; assert.sameValue(typeof Iterator.prototype.chunks,'undefined');"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"assert.sameValue(typeof Iterator.prototype.includes,'function');true;"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalSurface.Boundary.excluded_native
#print axioms JsProof.Test262.IteratorProposalSurface.Boundary.excluded_static_member
#print axioms JsProof.Test262.IteratorProposalSurface.Boundary.excluded_mutated
#print axioms JsProof.Test262.IteratorProposalSurface.Boundary.excluded_extra

end JsProof.Test262.IteratorProposalSurface.Boundary
