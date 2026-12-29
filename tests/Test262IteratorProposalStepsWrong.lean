import Test262IteratorProposalSteps
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalSteps.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalSteps.lexAll s | none
  let c ← IteratorProposalSteps.parse ts
  return IteratorProposalSteps.check c

theorem wrong_type : checked r#"class Steps extends Iterator {next(){return null;} get return(){throw new TypeError();}} let f=new Steps().windows(2);assert.throws(Test262Error,function(){f.next();});"# = some false := by kernel_rfl
theorem never_get : checked r#"class Steps extends Iterator {next(){return {done:true,get value(){throw new Test262Error();}};} get return(){throw new TypeError();}} let f=new Steps().windows(2);assert.throws(Test262Error,function(){f.next();});"# = some false := by kernel_rfl
theorem checked_before_resume : checked r#"class Steps extends Iterator {get next(){throw new Test262Error();} get return(){throw new TypeError();}} let f=new Steps().windows(2);assert.throws(Test262Error,function(){f.next();});"# = some false := by kernel_rfl
theorem wrong_value : checked r#"let f={__proto__:Iterator.prototype,next(){return {done:true,get value(){throw new Test262Error();}};},get return(){throw new TypeError();}};assert.sameValue(f.includes(5),true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalSteps.Wrong.wrong_type
#print axioms JsProof.Test262.IteratorProposalSteps.Wrong.never_get
#print axioms JsProof.Test262.IteratorProposalSteps.Wrong.checked_before_resume
#print axioms JsProof.Test262.IteratorProposalSteps.Wrong.wrong_value

end JsProof.Test262.IteratorProposalSteps.Wrong
