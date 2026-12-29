import Test262IteratorProposalReenter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalReenter.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalReenter.lexAll s | none
  let c ← IteratorProposalReenter.parse ts
  return IteratorProposalReenter.check c

theorem chunked : checked r#"var visits=0;var iter;var box={get next(){return function(){visits++;iter.next();return {done:false,value:0};};}};iter=Iterator.prototype.chunks.call(box,3);assert.throws(TypeError,function(){iter.next();});assert.sameValue(visits,1);"# = some true := by kernel_rfl
theorem sliding : checked r#"var visits=0;var iter;var box={get next(){return function(){visits++;iter.next();return {done:false,value:0};};}};iter=Iterator.prototype.windows.call(box,3);assert.throws(TypeError,function(){iter.next();});assert.sameValue(visits,1);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalReenter.Ordinary.chunked
#print axioms JsProof.Test262.IteratorProposalReenter.Ordinary.sliding

end JsProof.Test262.IteratorProposalReenter.Ordinary
