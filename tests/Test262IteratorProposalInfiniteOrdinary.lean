import Test262IteratorProposalInfinite
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalInfinite.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalInfinite.lexAll s | none
  let c ← IteratorProposalInfinite.parse ts
  return IteratorProposalInfinite.check c

theorem first : checked r#"let stream=function*(){for(let j=0;;++j){yield j;}};assert.sameValue(stream().includes(0),true);"# = some true := by kernel_rfl
theorem later : checked r#"let stream=function*(){for(let j=0;;++j){yield j;}};assert.sameValue(stream().includes(6),true);"# = some true := by kernel_rfl
theorem farther : checked r#"let stream=function*(){for(let j=0;;++j){yield j;}};assert.sameValue(stream().includes(850),true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalInfinite.Ordinary.first
#print axioms JsProof.Test262.IteratorProposalInfinite.Ordinary.later
#print axioms JsProof.Test262.IteratorProposalInfinite.Ordinary.farther

end JsProof.Test262.IteratorProposalInfinite.Ordinary
