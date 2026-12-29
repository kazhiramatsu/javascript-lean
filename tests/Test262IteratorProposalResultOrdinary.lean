import Test262IteratorProposalResult
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalResult.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalResult.lexAll s | none
  let c ← IteratorProposalResult.parse ts
  return IteratorProposalResult.check c

theorem fresh : checked r#"function* seq(){yield 7;yield 8;}Iterator.prototype.includes.call(seq(),7);seq().chunks(1);"# = some true := by kernel_rfl
theorem helper : checked r#"assert((function*(){yield 4;})().windows(3) instanceof Iterator);"# = some true := by kernel_rfl
theorem step_done : checked r#"let it=(function*(){})();let r=it.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);assert.sameValue(it.includes(1),false);"# = some true := by kernel_rfl
theorem tag : checked r#"function* seq(){yield 3;}let it=seq();assert.sameValue(typeof it.includes(3),'boolean');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalResult.Ordinary.fresh
#print axioms JsProof.Test262.IteratorProposalResult.Ordinary.helper
#print axioms JsProof.Test262.IteratorProposalResult.Ordinary.step_done
#print axioms JsProof.Test262.IteratorProposalResult.Ordinary.tag

end JsProof.Test262.IteratorProposalResult.Ordinary
