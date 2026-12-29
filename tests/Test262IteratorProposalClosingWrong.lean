import Test262IteratorProposalClosing
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalClosing.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalClosing.lexAll s | none
  let c ← IteratorProposalClosing.parse ts
  return IteratorProposalClosing.check c

theorem never : checked r#"class Ends extends Iterator{next(){return {done:true,value:undefined};}return(){throw new TypeError();}}let t=new Ends().chunks(1);t.next();assert.throws(TypeError,function(){t.return();});"# = some false := by kernel_rfl
theorem twice : checked r#"let n=0;class Repeats extends Iterator{next(){return {done:false,value:8};}return(){++n;return {};}}const t=new Repeats().chunks(1);t.return();t.return();assert.sameValue(n,2);"# = some false := by kernel_rfl
theorem wrong_type : checked r#"class Broken extends Iterator{next(){return null;}return(){throw new Test262Error();}}let t=new Broken().windows(1);assert.throws(Test262Error,function(){t.next();});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalClosing.Wrong.never
#print axioms JsProof.Test262.IteratorProposalClosing.Wrong.twice
#print axioms JsProof.Test262.IteratorProposalClosing.Wrong.wrong_type

end JsProof.Test262.IteratorProposalClosing.Wrong
