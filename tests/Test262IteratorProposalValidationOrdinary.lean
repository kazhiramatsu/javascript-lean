import Test262IteratorProposalValidation
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalValidation.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalValidation.lexAll s | none
  let c ← IteratorProposalValidation.parse ts
  return IteratorProposalValidation.check c

theorem masked : checked r#"let seen=0; let target={__proto__:Iterator.prototype,get next(){throw new Test262Error('read next');},get return(){
++seen;throw new Test262Error('close');}};assert.throws(RangeError,function(){target.windows(0,'bad');});assert.sameValue(seen,1,'close observation');"# = some true := by kernel_rfl
theorem repeated : checked r#"let seen=false; let target={__proto__:Iterator.prototype,get next(){throw new Test262Error('read next');},return(){seen=true;return {};}};assert.throws(TypeError,function(){target.chunks(NaN);});assert.sameValue(seen,true,'close observation');seen=false;assert.throws(RangeError,function(){target.includes(false,Number.MAX_SAFE_INTEGER+3);});assert.sameValue(seen,true,'close observation');seen=false;assert.throws(TypeError,function(){target.windows(1,'tiny');});assert.sameValue(seen,true,'close observation');"# = some true := by kernel_rfl
theorem fractions : checked r#"let seen=false; let target={__proto__:Iterator.prototype,get next(){throw new Test262Error('read next');},return(){seen=true;return {};}};assert.throws(TypeError,function(){target.includes(null,-0.1);});assert.sameValue(seen,true,'close observation');seen=false;assert.throws(TypeError,function(){target.windows(1.5);});assert.sameValue(seen,true,'close observation');"# = some true := by kernel_rfl
theorem counted : checked r#"let seen=0; let target={__proto__:Iterator.prototype,get next(){throw new Test262Error('read next');},get return(){
++seen;throw new Test262Error('close');}};assert.throws(RangeError,function(){target.includes(true,-Infinity);});assert.sameValue(seen,1,'close observation');assert.throws(TypeError,function(){target.windows();});assert.sameValue(seen,2,'close observation');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalValidation.Ordinary.masked
#print axioms JsProof.Test262.IteratorProposalValidation.Ordinary.repeated
#print axioms JsProof.Test262.IteratorProposalValidation.Ordinary.fractions
#print axioms JsProof.Test262.IteratorProposalValidation.Ordinary.counted

end JsProof.Test262.IteratorProposalValidation.Ordinary
