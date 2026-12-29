import Test262IteratorProposalOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalOrder.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalOrder.lexAll s | none
  let c ← IteratorProposalOrder.parse ts
  return IteratorProposalOrder.check c

theorem valid : checked r#"let seq=[];assert.throws(TypeError,function(){Iterator.prototype.chunks.call(null,0);});Iterator.prototype.chunks.call({get next(){seq.push('read');return function(){return {done:true,value:undefined};};}},2);assert.compareArray(seq,["read"]);"# = some true := by kernel_rfl
theorem invalid : checked r#"let seq=[];assert.throws(TypeError,function(){Iterator.prototype.windows.call(null,0);});assert.throws(TypeError,function(){Iterator.prototype.windows.call({get next(){seq.push('read');return function(){return {done:true,value:undefined};};}},2,'x');});assert.compareArray(seq,[]);"# = some true := by kernel_rfl
theorem early : checked r#"assert.throws(TypeError,function(){Iterator.prototype.includes.call(null,0);});let seq=[];assert.throws(TypeError,function(){Iterator.prototype.includes.call({get next(){seq.push('read');return function(){return {done:true,value:undefined};};},return(){seq.push('end');return {};}},5,NaN);});assert.compareArray(seq,["end"]);"# = some true := by kernel_rfl
theorem maximum : checked r#"assert.throws(TypeError,function(){Iterator.prototype.includes.call(null,0);});let seq=[];assert.throws(RangeError,function(){Iterator.prototype.includes.call({get next(){seq.push('read');return function(){return {done:true,value:undefined};};},return(){seq.push('end');return {};}},5,Number.MAX_SAFE_INTEGER+1);});assert.compareArray(seq,["end"]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalOrder.Ordinary.valid
#print axioms JsProof.Test262.IteratorProposalOrder.Ordinary.invalid
#print axioms JsProof.Test262.IteratorProposalOrder.Ordinary.early
#print axioms JsProof.Test262.IteratorProposalOrder.Ordinary.maximum

end JsProof.Test262.IteratorProposalOrder.Ordinary
