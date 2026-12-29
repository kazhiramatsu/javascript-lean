import Test262IteratorProposalForward
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalForward.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalForward.lexAll s | none
  let c ← IteratorProposalForward.parse ts
  return IteratorProposalForward.check c

theorem partial_tail : checked r#"function* stream(){yield 9;}class Cursor extends Iterator{get next(){let it=stream();return function(){return it.next();};}return(){throw new Test262Error();}}let groups=new Cursor().chunks(4);groups.next();"# = some true := by kernel_rfl
theorem short_input : checked r#"let reads=0;let runs=0;class Cursor extends Iterator{get next(){++reads;let it=(function*(){for(let j=0;j<2;++j){yield j;}})();return function(){++runs;return it.next();};}}let src=new Cursor();assert.sameValue(reads,0);assert.sameValue(runs,0);for(const x of src.windows(3));assert.sameValue(reads,1);assert.sameValue(runs,3);"# = some true := by kernel_rfl
theorem steps : checked r#"let reads=0;let runs=0;class Cursor extends Iterator{get next(){++reads;let it=(function*(){for(let j=0;j<2;++j){yield j;}})();return function(){++runs;return it.next();};}}let src=new Cursor();assert.sameValue(reads,0);assert.sameValue(runs,0);for(const x of src.chunks(1));assert.sameValue(reads,1);assert.sameValue(runs,3);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalForward.Ordinary.partial_tail
#print axioms JsProof.Test262.IteratorProposalForward.Ordinary.short_input
#print axioms JsProof.Test262.IteratorProposalForward.Ordinary.steps

end JsProof.Test262.IteratorProposalForward.Ordinary
