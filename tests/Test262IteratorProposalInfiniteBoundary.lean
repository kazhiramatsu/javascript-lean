import Test262IteratorProposalInfinite
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalInfinite.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalInfinite.lexAll s | return false
  return (IteratorProposalInfinite.parse ts).isSome

theorem excluded_rebound : admitted r#"let stream=function*(){for(let j=0;;++j){yield stream;}};assert.sameValue(stream().includes(6),true);"# = false := by kernel_rfl
theorem excluded_prefix_gap : admitted r#"let stream=function*(){for(let j=0;;+ +j){yield j;}};assert.sameValue(stream().includes(6),true);"# = false := by kernel_rfl
theorem excluded_asi : admitted r#"let stream=function*(){for(let j=0;;++j){yield
j;}};assert.sameValue(stream().includes(6),true);"# = false := by kernel_rfl
theorem excluded_start : admitted r#"let stream=function*(){for(let j=1;;++j){yield j;}};assert.sameValue(stream().includes(6),true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalInfinite.Boundary.excluded_rebound
#print axioms JsProof.Test262.IteratorProposalInfinite.Boundary.excluded_prefix_gap
#print axioms JsProof.Test262.IteratorProposalInfinite.Boundary.excluded_asi
#print axioms JsProof.Test262.IteratorProposalInfinite.Boundary.excluded_start

end JsProof.Test262.IteratorProposalInfinite.Boundary
