import Test262IteratorProposalFirst
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalFirst.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalFirst.lexAll s | return false
  return (IteratorProposalFirst.parse ts).isSome

theorem excluded_alias : admitted r#"let h=Iterator.prototype.windows.call({next:null},2);assert.throws(TypeError,function(){hg.next();});"# = false := by kernel_rfl
theorem excluded_static : admitted r#"let h=Iterator.windows.call({next:null},2);assert.throws(TypeError,function(){h.next();});"# = false := by kernel_rfl
theorem excluded_hook : admitted r#"let h=Iterator.prototype.windows.call({get next(){return null;}},2);assert.throws(TypeError,function(){h.next();});"# = false := by kernel_rfl
theorem excluded_again : admitted r#"let h=Iterator.prototype.windows.call({next:null},2);assert.throws(TypeError,function(){h.next();});h.next();"# = false := by kernel_rfl
theorem excluded_bound : admitted r#"let Iterator=Iterator.prototype.windows.call({next:null},2);assert.throws(TypeError,function(){h.next();});"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalFirst.Boundary.excluded_alias
#print axioms JsProof.Test262.IteratorProposalFirst.Boundary.excluded_static
#print axioms JsProof.Test262.IteratorProposalFirst.Boundary.excluded_hook
#print axioms JsProof.Test262.IteratorProposalFirst.Boundary.excluded_again
#print axioms JsProof.Test262.IteratorProposalFirst.Boundary.excluded_bound

end JsProof.Test262.IteratorProposalFirst.Boundary
