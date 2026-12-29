import Test262IteratorProposalFirst
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalFirst.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalFirst.lexAll s | none
  let c ← IteratorProposalFirst.parse ts
  return IteratorProposalFirst.check c

theorem deferred : checked r#"let h=Iterator.prototype.windows.call({next:null},2);assert.throws(TypeError,function(){h.next();});"# = some true := by kernel_rfl
theorem chunk : checked r#"let h=Iterator.prototype.chunks.call({next:'bad'},3);assert.throws(TypeError,function(){h.next();});"# = some true := by kernel_rfl
theorem immediate : checked r#"assert.throws(TypeError,function(){Iterator.prototype.includes.call({next:false},2);});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalFirst.Ordinary.deferred
#print axioms JsProof.Test262.IteratorProposalFirst.Ordinary.chunk
#print axioms JsProof.Test262.IteratorProposalFirst.Ordinary.immediate

end JsProof.Test262.IteratorProposalFirst.Ordinary
