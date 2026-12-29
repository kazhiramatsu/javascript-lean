import Test262IteratorProposalPlain
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalPlain.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalPlain.lexAll s | return false
  return (IteratorProposalPlain.parse ts).isSome

theorem excluded_spaced : admitted r#"let box={get next(){let i=2;return function(){- -i;return i>=0?{done:false,value:i}:{done:true,value:undefined};};}};let it=Iterator.prototype.windows.call(box,2);let result=it.next();assert.compareArray(result.value,[1,0]);assert.sameValue(result.done,false);"# = false := by kernel_rfl
theorem excluded_wrong_local : admitted r#"let box={get next(){let i=2;return function(){--i;return i>=0?{done:false,value:box}:{done:true,value:undefined};};}};let it=Iterator.prototype.windows.call(box,2);let result=it.next();assert.compareArray(result.value,[1,0]);assert.sameValue(result.done,false);"# = false := by kernel_rfl
theorem excluded_line : admitted r#"let box={get next(){let i=2;return function(){--i;return
i>=0?{done:false,value:i}:{done:true,value:undefined};};}};let it=Iterator.prototype.windows.call(box,2);let result=it.next();assert.compareArray(result.value,[1,0]);assert.sameValue(result.done,false);"# = false := by kernel_rfl
theorem excluded_counter : admitted r#"let got=0;let box={__proto__:Iterator.prototype,get next(){++box;let i=0;return function(){if(i<0){return {done:true,value:undefined};}return {done:false,value:--i};};}};assert.sameValue(got,0);assert.sameValue(box.includes(0),false);assert.sameValue(got,1);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalPlain.Boundary.excluded_spaced
#print axioms JsProof.Test262.IteratorProposalPlain.Boundary.excluded_wrong_local
#print axioms JsProof.Test262.IteratorProposalPlain.Boundary.excluded_line
#print axioms JsProof.Test262.IteratorProposalPlain.Boundary.excluded_counter

end JsProof.Test262.IteratorProposalPlain.Boundary
