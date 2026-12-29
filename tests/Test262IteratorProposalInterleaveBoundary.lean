import Test262IteratorProposalInterleave
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalInterleave.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalInterleave.lexAll s | return false
  return (IteratorProposalInterleave.parse ts).isSome

theorem excluded_same_name : admitted r#"let seq=(function*(){for(let k=0;k<7;++k){yield k;}})();let seq=seq.chunks(3);seq.return();let {value,done}=view.next();assert.sameValue(value,undefined);assert.sameValue(done,true);"# = false := by kernel_rfl
theorem excluded_wrong_owner : admitted r#"let seq=(function*(){for(let k=0;k<7;++k){yield k;}})();let view=seq.chunks(3);unknown.return();let {value,done}=view.next();assert.sameValue(value,undefined);assert.sameValue(done,true);"# = false := by kernel_rfl
theorem excluded_stale : admitted r#"let seq=(function*(){for(let k=0;k<4;++k){yield k;}})();let view=seq.windows(2);let a=view.next();assert.compareArray(b.value,[0,1]);assert.sameValue(a.done,false);let {value,done}=seq.next();assert.sameValue(value,2);assert.sameValue(done,false);a=view.next();assert.compareArray(a.value,[1,3]);assert.sameValue(a.done,false);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalInterleave.Boundary.excluded_same_name
#print axioms JsProof.Test262.IteratorProposalInterleave.Boundary.excluded_wrong_owner
#print axioms JsProof.Test262.IteratorProposalInterleave.Boundary.excluded_stale

end JsProof.Test262.IteratorProposalInterleave.Boundary
