import Test262IteratorProposalReenter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalReenter.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalReenter.lexAll s | return false
  return (IteratorProposalReenter.parse ts).isSome

theorem excluded_rebound : admitted r#"var visits=0;var iter;var box={get next(){return function(){visits++;box.next();return {done:false,value:0};};}};iter=Iterator.prototype.chunks.call(box,3);assert.throws(TypeError,function(){iter.next();});assert.sameValue(visits,1);"# = false := by kernel_rfl
theorem excluded_asi : admitted r#"var visits=0;var iter;var box={get next(){return function(){visits
++;iter.next();return {done:false,value:0};};}};iter=Iterator.prototype.chunks.call(box,3);assert.throws(TypeError,function(){iter.next();});assert.sameValue(visits,1);"# = false := by kernel_rfl
theorem excluded_getter : admitted r#"var visits=0;var iter;var box={get next(){return
function(){visits++;iter.next();return {done:false,value:0};};}};iter=Iterator.prototype.chunks.call(box,3);assert.throws(TypeError,function(){iter.next();});assert.sameValue(visits,1);"# = false := by kernel_rfl
theorem excluded_badgot : admitted r#"var visits=0;var iter;var box={get value(){return function(){visits++;iter.next();return {done:false,value:0};};}};iter=Iterator.prototype.chunks.call(box,3);assert.throws(TypeError,function(){iter.next();});assert.sameValue(visits,1);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalReenter.Boundary.excluded_rebound
#print axioms JsProof.Test262.IteratorProposalReenter.Boundary.excluded_asi
#print axioms JsProof.Test262.IteratorProposalReenter.Boundary.excluded_getter
#print axioms JsProof.Test262.IteratorProposalReenter.Boundary.excluded_badgot

end JsProof.Test262.IteratorProposalReenter.Boundary
