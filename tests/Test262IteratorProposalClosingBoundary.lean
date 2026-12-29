import Test262IteratorProposalClosing
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalClosing.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalClosing.lexAll s | return false
  return (IteratorProposalClosing.parse ts).isSome

theorem excluded_immutable : admitted r#"class Tail extends Iterator{next(){return {done:true,value:undefined};}get return(){throw new TypeError();}}const t=new Tail().windows(3);assert.throws(TypeError,function(){t.return();});t=new Tail().chunks(1);t.next();t.return();"# = false := by kernel_rfl
theorem excluded_undeclared : admitted r#"let n=0;class Repeats extends Iterator{next(){return {done:false,value:3};}return(){++k;return {};}}let h=new Repeats().windows(2);h.next();h.return();h.return();assert.sameValue(n,1);"# = false := by kernel_rfl
theorem excluded_resultName : admitted r#"let a=0;let r=0;class Ends extends Iterator{next(){++a;throw new Test262Error();}return(){++r;return {};}}const h=new Ends().chunks(2);assert.throws(Test262Error,function(){h.next();});const v=h.return();assert.sameValue(v.done,true);assert.sameValue(h.value,undefined);assert.sameValue(a,1);assert.sameValue(r,0);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalClosing.Boundary.excluded_immutable
#print axioms JsProof.Test262.IteratorProposalClosing.Boundary.excluded_undeclared
#print axioms JsProof.Test262.IteratorProposalClosing.Boundary.excluded_resultName

end JsProof.Test262.IteratorProposalClosing.Boundary
