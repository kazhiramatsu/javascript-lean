import Test262IteratorProposalValidation
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalValidation.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalValidation.lexAll s | none
  let c ← IteratorProposalValidation.parse ts
  return IteratorProposalValidation.check c

theorem skipped_close : checked r#"let seen=false; let target={__proto__:Iterator.prototype,get next(){throw new Test262Error('read next');},return(){seen=true;return {};}};assert.throws(RangeError,function(){target.chunks(0);});assert.sameValue(seen,false,'close observation');"# = some false := by kernel_rfl
theorem mask_error : checked r#"let seen=0; let target={__proto__:Iterator.prototype,get next(){throw new Test262Error('read next');},get return(){
++seen;throw new Test262Error('close');}};assert.throws(TypeError,function(){target.chunks(-3);});assert.sameValue(seen,1,'close observation');"# = some false := by kernel_rfl
theorem count_error : checked r#"let seen=0; let target={__proto__:Iterator.prototype,get next(){throw new Test262Error('read next');},get return(){
++seen;throw new Test262Error('close');}};assert.throws(TypeError,function(){target.windows();});assert.sameValue(seen,0,'close observation');"# = some false := by kernel_rfl
theorem valid : checked r#"let seen=false; let target={__proto__:Iterator.prototype,get next(){throw new Test262Error('read next');},return(){seen=true;return {};}};assert.throws(TypeError,function(){target.includes(2,Infinity);});assert.sameValue(seen,true,'close observation');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalValidation.Wrong.skipped_close
#print axioms JsProof.Test262.IteratorProposalValidation.Wrong.mask_error
#print axioms JsProof.Test262.IteratorProposalValidation.Wrong.count_error
#print axioms JsProof.Test262.IteratorProposalValidation.Wrong.valid

end JsProof.Test262.IteratorProposalValidation.Wrong
