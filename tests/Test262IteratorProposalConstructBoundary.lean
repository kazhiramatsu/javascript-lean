import Test262IteratorProposalConstruct
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalConstruct.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalConstruct.lexAll s | return false
  return (IteratorProposalConstruct.parse ts).isSome

theorem excluded_no_calls : admitted r#"function* source(){ yield 7; } let seq=source(); "# = false := by kernel_rfl
theorem excluded_wrong_receiver : admitted r#"function* source(){ yield 7; } let seq=source(); assert.throws(TypeError, ()=>{ new other.includes(2); });"# = false := by kernel_rfl
theorem excluded_instance : admitted r#"function* source(){ yield 7; } let seq=source(); assert.throws(TypeError, ()=>{ new (new class extends Iterator {}()).windows(2); });"# = false := by kernel_rfl
theorem excluded_rebinding : admitted r#"function* Iterator(){ yield 7; } let seq=Iterator(); assert.throws(TypeError, ()=>{ new seq.chunks(1); });"# = false := by kernel_rfl
theorem excluded_mutating : admitted r#"function* source(){ yield 7; } let seq=source(); assert.throws(TypeError, ()=>{ new seq.next(); });"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"function* source(){ yield
7; } let seq=source(); assert.throws(TypeError, ()=>{ new seq.chunks(3); });"# = false := by kernel_rfl
theorem excluded_forbidden : admitted r#"function* source(){ yield 7; } let seq=source(); assert.throws(TypeError, ()
=>{ new seq.windows(9); });"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalConstruct.Boundary.excluded_no_calls
#print axioms JsProof.Test262.IteratorProposalConstruct.Boundary.excluded_wrong_receiver
#print axioms JsProof.Test262.IteratorProposalConstruct.Boundary.excluded_instance
#print axioms JsProof.Test262.IteratorProposalConstruct.Boundary.excluded_rebinding
#print axioms JsProof.Test262.IteratorProposalConstruct.Boundary.excluded_mutating
#print axioms JsProof.Test262.IteratorProposalConstruct.Boundary.excluded_newline
#print axioms JsProof.Test262.IteratorProposalConstruct.Boundary.excluded_forbidden

end JsProof.Test262.IteratorProposalConstruct.Boundary
