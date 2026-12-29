import Test262IteratorProposalValidation
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalValidation.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalValidation.lexAll s | return false
  return (IteratorProposalValidation.parse ts).isSome

theorem excluded_unbound : admitted r#"let seen=0; let target={__proto__:Iterator.prototype,get next(){throw new Test262Error('read next');},get return(){
++other;throw new Test262Error('close');}};assert.throws(RangeError,function(){target.windows(0,'bad');});assert.sameValue(seen,1,'close observation');"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"let Iterator=0; let target={__proto__:Iterator.prototype,get next(){throw new Test262Error('read next');},get return(){
++Iterator;throw new Test262Error('close');}};assert.throws(RangeError,function(){target.windows(0,'bad');});assert.sameValue(Iterator,1,'close observation');"# = false := by kernel_rfl
theorem excluded_getter_line : admitted r#"let seen=0; let target={__proto__:Iterator.prototype,get next(){throw
new Test262Error('read next');},get return(){
++seen;throw new Test262Error('close');}};assert.throws(RangeError,function(){target.windows(0,'bad');});assert.sameValue(seen,1,'close observation');"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"let seen=0; let target={__proto__:Iterator.prototype,get next(){throw new Test262Error('read next');},get return(){
++seen;throw new Test262Error('close');}};assert.throws(RangeError,function(){other.windows(0,'bad');});assert.sameValue(seen,1,'close observation');"# = false := by kernel_rfl
theorem excluded_bad_next : admitted r#"let seen=0; let target={__proto__:Iterator.prototype,next(){throw new Test262Error('read next');},get return(){
++seen;throw new Test262Error('close');}};assert.throws(RangeError,function(){target.windows(0,'bad');});assert.sameValue(seen,1,'close observation');"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"let seen=0; let target={__proto__:Iterator.prototype,get next(){throw new Test262Error('read next');},get return(){
++seen;throw new Test262Error('close');}};assert.throws(RangeError,function(){target.windows(0,'bad');});assert.sameValue(seen,1,'close observation');target.windows(1);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalValidation.Boundary.excluded_unbound
#print axioms JsProof.Test262.IteratorProposalValidation.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorProposalValidation.Boundary.excluded_getter_line
#print axioms JsProof.Test262.IteratorProposalValidation.Boundary.excluded_alias
#print axioms JsProof.Test262.IteratorProposalValidation.Boundary.excluded_bad_next
#print axioms JsProof.Test262.IteratorProposalValidation.Boundary.excluded_trailing

end JsProof.Test262.IteratorProposalValidation.Boundary
