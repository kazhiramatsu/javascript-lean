import Test262IteratorProposalCounts
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalCounts.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalCounts.lexAll s | none
  let c ← IteratorProposalCounts.parse ts
  return IteratorProposalCounts.check c

theorem skip_after_done : checked r#"let n=0;let r=0;let it={__proto__:Iterator.prototype,next(){++n;if(n<=2){return {done:false,value:n};}return {done:true,value:undefined};},return(){++r;return {};}};assert.sameValue(it.includes(2,Number.MAX_SAFE_INTEGER),false);assert.sameValue(n,3);assert.sameValue(r,1);"# = some false := by kernel_rfl
theorem late_hit : checked r#"let i=0;let stopped=false;let src={__proto__:Iterator.prototype,next(){++i;return {done:false,value:i};},return(){stopped=true;return {};}};assert.sameValue(src.includes(3),true);assert.sameValue(i,4);assert.sameValue(stopped,true);"# = some false := by kernel_rfl
theorem no_reset : checked r#"let n=0;let it={__proto__:Iterator.prototype,next(){if(n===0){++n;return {done:false,value:7};}else{return {done:true,value:undefined};}},get return(){throw new Test262Error('closed');}};assert.sameValue(it.includes(3),false);assert.throws(Test262Error,function(){it.includes(7);});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalCounts.Wrong.skip_after_done
#print axioms JsProof.Test262.IteratorProposalCounts.Wrong.late_hit
#print axioms JsProof.Test262.IteratorProposalCounts.Wrong.no_reset

end JsProof.Test262.IteratorProposalCounts.Wrong
