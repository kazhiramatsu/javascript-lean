import Test262IteratorProposalResult
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalResult.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalResult.lexAll s | none
  let c ← IteratorProposalResult.parse ts
  return IteratorProposalResult.check c

theorem object_tag : checked r#"function* seq(){yield 3;}let it=seq();assert.sameValue(typeof it.includes(3),'object');"# = some false := by kernel_rfl
theorem instance_result : checked r#"assert((function*(){yield 4;})().includes(4) instanceof Iterator);"# = some false := by kernel_rfl
theorem stale_value : checked r#"let it=(function*(){yield 7;})();let r=it.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,false);assert.sameValue(it.includes(2),false);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalResult.Wrong.object_tag
#print axioms JsProof.Test262.IteratorProposalResult.Wrong.instance_result
#print axioms JsProof.Test262.IteratorProposalResult.Wrong.stale_value

end JsProof.Test262.IteratorProposalResult.Wrong
