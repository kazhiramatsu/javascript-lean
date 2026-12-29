import Test262IteratorProposalFirst
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalFirst.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalFirst.lexAll s | none
  let c ← IteratorProposalFirst.parse ts
  return IteratorProposalFirst.check c

theorem range : checked r#"let h=Iterator.prototype.chunks.call({next:0},1);assert.throws(RangeError,function(){h.next();});"# = some false := by kernel_rfl
theorem early : checked r#"assert.throws(TypeError,function(){Iterator.prototype.windows.call({next:2},1);});"# = some false := by kernel_rfl
theorem invalid : checked r#"let h=Iterator.prototype.chunks.call({next:null},0);assert.throws(TypeError,function(){h.next();});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalFirst.Wrong.range
#print axioms JsProof.Test262.IteratorProposalFirst.Wrong.early
#print axioms JsProof.Test262.IteratorProposalFirst.Wrong.invalid

end JsProof.Test262.IteratorProposalFirst.Wrong
