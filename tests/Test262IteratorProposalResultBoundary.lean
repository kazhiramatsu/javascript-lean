import Test262IteratorProposalResult
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalResult.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalResult.lexAll s | return false
  return (IteratorProposalResult.parse ts).isSome

theorem excluded_receiver : admitted r#"function* seq(){yield 7;yield 8;}Iterator.prototype.includes.call(other(),7);seq().chunks(1);"# = false := by kernel_rfl
theorem excluded_ctor : admitted r#"assert((function*(){yield 4;})().windows(3) instanceof Array);"# = false := by kernel_rfl
theorem excluded_step : admitted r#"let it=(function*(){})();let r=it.next();assert.sameValue(s.value,undefined);assert.sameValue(r.done,true);assert.sameValue(it.includes(1),false);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalResult.Boundary.excluded_receiver
#print axioms JsProof.Test262.IteratorProposalResult.Boundary.excluded_ctor
#print axioms JsProof.Test262.IteratorProposalResult.Boundary.excluded_step

end JsProof.Test262.IteratorProposalResult.Boundary
