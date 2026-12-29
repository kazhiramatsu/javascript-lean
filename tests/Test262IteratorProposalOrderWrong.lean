import Test262IteratorProposalOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalOrder.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalOrder.lexAll s | none
  let c ← IteratorProposalOrder.parse ts
  return IteratorProposalOrder.check c

theorem late : checked r#"let seq=[];assert.throws(TypeError,function(){Iterator.prototype.chunks.call(null,0);});assert.throws(RangeError,function(){Iterator.prototype.chunks.call({get next(){seq.push('read');return function(){return {done:true,value:undefined};};}},0);});assert.compareArray(seq,["read"]);"# = some false := by kernel_rfl
theorem priority : checked r#"let seq=[];assert.throws(TypeError,function(){Iterator.prototype.windows.call(null,0);});assert.throws(TypeError,function(){Iterator.prototype.windows.call({get next(){seq.push('read');return function(){return {done:true,value:undefined};};}},0,'x');});assert.compareArray(seq,[]);"# = some false := by kernel_rfl
theorem reset : checked r#"assert.throws(TypeError,function(){Iterator.prototype.includes.call(null,0);});let seq=[];Iterator.prototype.includes.call({get next(){seq.push('read');return function(){return {done:true,value:undefined};};},return(){seq.push('end');return {};}},2,4);assert.compareArray(seq,["read","end"]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalOrder.Wrong.late
#print axioms JsProof.Test262.IteratorProposalOrder.Wrong.priority
#print axioms JsProof.Test262.IteratorProposalOrder.Wrong.reset

end JsProof.Test262.IteratorProposalOrder.Wrong
