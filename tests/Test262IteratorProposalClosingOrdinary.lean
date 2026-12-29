import Test262IteratorProposalClosing
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalClosing.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalClosing.lexAll s | none
  let c ← IteratorProposalClosing.parse ts
  return IteratorProposalClosing.check c

theorem suspended : checked r#"let n=0;class Repeats extends Iterator{next(){return {done:false,value:3};}return(){++n;return {};}}let h=new Repeats().windows(2);h.next();h.return();h.return();assert.sameValue(n,1);"# = some true := by kernel_rfl
theorem stopped : checked r#"let a=0;let r=0;class Ends extends Iterator{next(){++a;throw new Test262Error();}return(){++r;return {};}}const h=new Ends().chunks(2);assert.throws(Test262Error,function(){h.next();});const v=h.return();assert.sameValue(v.done,true);assert.sameValue(v.value,undefined);assert.sameValue(a,1);assert.sameValue(r,0);"# = some true := by kernel_rfl
theorem before : checked r#"class Tail extends Iterator{next(){return {done:true,value:undefined};}get return(){throw new TypeError();}}let t=new Tail().windows(3);assert.throws(TypeError,function(){t.return();});t=new Tail().chunks(1);t.next();t.return();"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalClosing.Ordinary.suspended
#print axioms JsProof.Test262.IteratorProposalClosing.Ordinary.stopped
#print axioms JsProof.Test262.IteratorProposalClosing.Ordinary.before

end JsProof.Test262.IteratorProposalClosing.Ordinary
