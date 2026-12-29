import Test262IteratorProposalArrays
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalArrays.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalArrays.lexAll s | none
  let c ← IteratorProposalArrays.parse ts
  return IteratorProposalArrays.check c

theorem zeroes : checked r#"let data=[+0,NaN];assert.sameValue(data.values().includes(-0),true);assert.sameValue(data.values().includes(NaN,1),true);"# = some true := by kernel_rfl
theorem skips : checked r#"assert.sameValue([9,8,7].values().includes(8,1),true);assert.sameValue([0,1,1,4].values().includes(1,3),false);assert.sameValue([0].values().includes(-0,-0),true);assert.sameValue([].values().includes(0,undefined),false);"# = some true := by kernel_rfl
theorem identity : checked r#"let x={get toString(){ throw new Test262Error(); },get valueOf(){ throw new Test262Error(); }};let batch=[x];assert.sameValue(batch.values().includes({get toString(){ throw new Test262Error(); },get valueOf(){ throw new Test262Error(); }}),false);assert.sameValue(batch.values().includes(x),true);"# = some true := by kernel_rfl
theorem symbols : checked r#"let x=Symbol('same');let batch=[x];assert.sameValue(batch.values().includes(Symbol('same')),false);assert.sameValue(batch.values().includes(x),true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalArrays.Ordinary.zeroes
#print axioms JsProof.Test262.IteratorProposalArrays.Ordinary.skips
#print axioms JsProof.Test262.IteratorProposalArrays.Ordinary.identity
#print axioms JsProof.Test262.IteratorProposalArrays.Ordinary.symbols

end JsProof.Test262.IteratorProposalArrays.Ordinary
