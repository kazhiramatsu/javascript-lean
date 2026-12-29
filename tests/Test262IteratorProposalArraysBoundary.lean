import Test262IteratorProposalArrays
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalArrays.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalArrays.lexAll s | return false
  return (IteratorProposalArrays.parse ts).isSome

theorem excluded_order : admitted r#"let a=[x]; let x=1;assert.sameValue(a.values().includes(x),true);"# = false := by kernel_rfl
theorem excluded_binding : admitted r#"let q=[1];let q=[2];assert.sameValue(q.values().includes(1),true);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"let Symbol=[1];assert.sameValue(Symbol.values().includes(1),true);"# = false := by kernel_rfl
theorem excluded_coercion : admitted r#"let x={get toString(){ throw
new Test262Error(); },get valueOf(){ throw new Test262Error(); }};assert.sameValue([x].values().includes(x),true);"# = false := by kernel_rfl
theorem excluded_holes : admitted r#"assert.sameValue([,].values().includes(undefined),true);"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"assert.sameValue([f()].values().includes(2),true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalArrays.Boundary.excluded_order
#print axioms JsProof.Test262.IteratorProposalArrays.Boundary.excluded_binding
#print axioms JsProof.Test262.IteratorProposalArrays.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorProposalArrays.Boundary.excluded_coercion
#print axioms JsProof.Test262.IteratorProposalArrays.Boundary.excluded_holes
#print axioms JsProof.Test262.IteratorProposalArrays.Boundary.excluded_unknown

end JsProof.Test262.IteratorProposalArrays.Boundary
