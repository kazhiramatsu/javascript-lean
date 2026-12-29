import Test262IteratorProposalForward
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalForward.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalForward.lexAll s | return false
  return (IteratorProposalForward.parse ts).isSome

theorem excluded_inverted : admitted r#"let reads=0;let runs=0;class Cursor extends Iterator{get next(){++runs;let it=(function*(){for(let j=0;j<2;++j){yield j;}})();return function(){++runs;return it.next();};}}let src=new Cursor();assert.sameValue(reads,0);assert.sameValue(runs,0);for(const x of src.windows(3));assert.sameValue(reads,1);assert.sameValue(runs,3);"# = false := by kernel_rfl
theorem excluded_hidden : admitted r#"let reads=0;let runs=0;class Cursor extends Iterator{get next(){++reads;let it=(function*(){for(let j=0;j<2;++j){yield j;}})();return function(){++runs;return it.next();};}}let src=new Cursor();assert.sameValue(reads,0);assert.sameValue(runs,0);for(const src of src.windows(3));assert.sameValue(reads,1);assert.sameValue(runs,3);"# = false := by kernel_rfl
theorem excluded_other : admitted r#"function* stream(){yield 9;}class Cursor extends Iterator{get next(){let it=stream();return function(){return this.next();};}return(){throw new Test262Error();}}let groups=new Cursor().chunks(4);groups.next();"# = false := by kernel_rfl
theorem excluded_line : admitted r#"function* stream(){yield 9;}class Cursor extends Iterator{get next(){let it=stream();return function(){return
it.next();};}return(){throw new Test262Error();}}let groups=new Cursor().chunks(4);groups.next();"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalForward.Boundary.excluded_inverted
#print axioms JsProof.Test262.IteratorProposalForward.Boundary.excluded_hidden
#print axioms JsProof.Test262.IteratorProposalForward.Boundary.excluded_other
#print axioms JsProof.Test262.IteratorProposalForward.Boundary.excluded_line

end JsProof.Test262.IteratorProposalForward.Boundary
