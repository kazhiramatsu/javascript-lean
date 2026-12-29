import Test262IteratorProposalInherited
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalInherited.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalInherited.lexAll s | none
  let c ← IteratorProposalInherited.parse ts
  return IteratorProposalInherited.check c

theorem from_value : checked r#"let n=0;class Root extends Iterator{return(){++n;return {};}}class C extends Root{next(){return {done:false,get value(){throw new Test262Error();}};}}const a=new C().windows(3);assert.throws(Test262Error,function(){a.next();});assert.sameValue(n,0);"# = some true := by kernel_rfl
theorem siblings : checked r#"let n=0;class Root extends Iterator{return(){++n;return {};}}class A extends Root{next(){return null;}}class B extends Root{next(){throw new Test262Error();}}const x=new B().chunks(2);assert.throws(Test262Error,function(){x.next();});assert.sameValue(n,0);const y=new A().windows(2);assert.throws(TypeError,function(){y.next();});assert.sameValue(n,0);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalInherited.Ordinary.from_value
#print axioms JsProof.Test262.IteratorProposalInherited.Ordinary.siblings

end JsProof.Test262.IteratorProposalInherited.Ordinary
