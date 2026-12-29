import Test262IteratorProposalInterleave
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalInterleave.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalInterleave.lexAll s | none
  let c ← IteratorProposalInterleave.parse ts
  return IteratorProposalInterleave.check c

theorem forgotten : checked r#"let seq=(function*(){for(let k=0;k<5;++k){yield k;}})();let view=seq.windows(2);let a=view.next();assert.compareArray(a.value,[0,1]);assert.sameValue(a.done,false);let {value,done}=seq.next();assert.sameValue(value,2);assert.sameValue(done,false);a=view.next();assert.compareArray(a.value,[3,4]);assert.sameValue(a.done,false);"# = some false := by kernel_rfl
theorem repeated : checked r#"let seq=(function*(){for(let k=0;k<5;++k){yield k;}})();let view=seq.chunks(2);let a=view.next();assert.compareArray(a.value,[0,1]);assert.sameValue(a.done,false);let {value,done}=seq.next();assert.sameValue(value,2);assert.sameValue(done,false);a=view.next();assert.compareArray(a.value,[2,3]);assert.sameValue(a.done,false);"# = some false := by kernel_rfl
theorem closed_done : checked r#"let seq=(function*(){for(let k=0;k<7;++k){yield k;}})();let view=seq.chunks(3);seq.return();let {value,done}=view.next();assert.sameValue(value,undefined);assert.sameValue(done,false);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalInterleave.Wrong.forgotten
#print axioms JsProof.Test262.IteratorProposalInterleave.Wrong.repeated
#print axioms JsProof.Test262.IteratorProposalInterleave.Wrong.closed_done

end JsProof.Test262.IteratorProposalInterleave.Wrong
