import Test262IteratorProposalInherited
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalInherited.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalInherited.lexAll s | none
  let c ← IteratorProposalInherited.parse ts
  return IteratorProposalInherited.check c

theorem wrong_counter : checked r#"let n=0;class Root extends Iterator{return(){++n;return {};}}class C extends Root{next(){return {get done(){throw new Test262Error();},value:9};}}const a=new C().windows(3);assert.throws(Test262Error,function(){a.next();});assert.sameValue(n,1);"# = some false := by kernel_rfl
theorem skip_value : checked r#"let n=0;class Root extends Iterator{return(){++n;return {};}}class C extends Root{next(){return {done:true,get value(){throw new Test262Error();}};}}const a=new C().windows(3);assert.throws(Test262Error,function(){a.next();});assert.sameValue(n,0);"# = some false := by kernel_rfl
theorem wrong_error : checked r#"let n=0;class Root extends Iterator{return(){++n;return {};}}class C extends Root{next(){return null;}}const a=new C().windows(3);assert.throws(Test262Error,function(){a.next();});assert.sameValue(n,0);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalInherited.Wrong.wrong_counter
#print axioms JsProof.Test262.IteratorProposalInherited.Wrong.skip_value
#print axioms JsProof.Test262.IteratorProposalInherited.Wrong.wrong_error

end JsProof.Test262.IteratorProposalInherited.Wrong
