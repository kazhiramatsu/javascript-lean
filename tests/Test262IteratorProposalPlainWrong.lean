import Test262IteratorProposalPlain
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalPlain.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalPlain.lexAll s | none
  let c ← IteratorProposalPlain.parse ts
  return IteratorProposalPlain.check c

theorem wrong_gets : checked r#"let got=0;let box={__proto__:Iterator.prototype,get next(){++got;let i=0;return function(){if(i<0){return {done:true,value:undefined};}return {done:false,value:--i};};}};assert.sameValue(got,0);assert.sameValue(box.includes(0),false);assert.sameValue(got,2);"# = some false := by kernel_rfl
theorem wrong_order : checked r#"let box={get next(){let i=2;return function(){--i;return i>=0?{done:false,value:i}:{done:true,value:undefined};};}};let it=Iterator.prototype.chunks.call(box,2);let result=it.next();assert.compareArray(result.value,[0,1]);assert.sameValue(result.done,false);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalPlain.Wrong.wrong_gets
#print axioms JsProof.Test262.IteratorProposalPlain.Wrong.wrong_order

end JsProof.Test262.IteratorProposalPlain.Wrong
