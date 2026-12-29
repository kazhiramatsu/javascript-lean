import Test262IteratorProposalInherited
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalInherited.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalInherited.lexAll s | return false
  return (IteratorProposalInherited.parse ts).isSome

theorem excluded_unknown : admitted r#"let n=0;class Root extends Iterator{return(){++n;return {};}}class C extends Root{next(){return {done:false,get value(){throw new Test262Error();}};}}const a=new XX().windows(3);assert.throws(Test262Error,function(){a.next();});assert.sameValue(n,0);"# = false := by kernel_rfl
theorem excluded_parent : admitted r#"let n=0;class Root extends Iterator{return(){++n;return {};}}class C extends Iterator{next(){return {done:false,get value(){throw new Test262Error();}};}}const a=new C().windows(3);assert.throws(Test262Error,function(){a.next();});assert.sameValue(n,0);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"let n=0;class Root extends Iterator{return(){++n;return {};}}class C extends Root{next(){return {done:false,get value(){throw new Test262Error();}};}}const n=new C().windows(3);assert.throws(Test262Error,function(){n.next();});assert.sameValue(n,0);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalInherited.Boundary.excluded_unknown
#print axioms JsProof.Test262.IteratorProposalInherited.Boundary.excluded_parent
#print axioms JsProof.Test262.IteratorProposalInherited.Boundary.excluded_shadow

end JsProof.Test262.IteratorProposalInherited.Boundary
