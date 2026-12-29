import Test262IteratorProposalOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalOrder.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalOrder.lexAll s | return false
  return (IteratorProposalOrder.parse ts).isSome

theorem excluded_wrong_log : admitted r#"let seq=[];assert.throws(TypeError,function(){Iterator.prototype.chunks.call(null,0);});Iterator.prototype.chunks.call({get next(){seq.pop('read');return function(){return {done:true,value:undefined};};}},2);assert.compareArray(seq,["read"]);"# = false := by kernel_rfl
theorem excluded_wrong_target : admitted r#"let seq=[];assert.throws(TypeError,function(){Iterator.prototype.chunks.call(null,0);});Iterator.prototype.chunks.call({get next(){alt.push('read');return function(){return {done:true,value:undefined};};}},2);assert.compareArray(seq,["read"]);"# = false := by kernel_rfl
theorem excluded_body : admitted r#"let seq=[];assert.throws(TypeError,function(){Iterator.prototype.chunks.call(null,0);});Iterator.prototype.chunks.call({get next(){seq.push('read');return function(){return {done:false,value:undefined};};}},2);assert.compareArray(seq,["read"]);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalOrder.Boundary.excluded_wrong_log
#print axioms JsProof.Test262.IteratorProposalOrder.Boundary.excluded_wrong_target
#print axioms JsProof.Test262.IteratorProposalOrder.Boundary.excluded_body

end JsProof.Test262.IteratorProposalOrder.Boundary
