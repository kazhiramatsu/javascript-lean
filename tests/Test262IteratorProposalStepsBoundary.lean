import Test262IteratorProposalSteps
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalSteps.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalSteps.lexAll s | return false
  return (IteratorProposalSteps.parse ts).isSome

theorem excluded_wrong_id : admitted r#"class Steps extends Iterator {next(){return {get done(){throw new Test262Error();},value:42};} get return(){throw new TypeError();}} let f=new Steps().windows(2);assert.throws(Test262Error,function(){other.next();});"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"class Iterator extends Iterator {next(){return {get done(){throw new Test262Error();},value:42};} get return(){throw new TypeError();}} let f=new Iterator().windows(2);assert.throws(Test262Error,function(){f.next();});"# = false := by kernel_rfl
theorem excluded_throw_line : admitted r#"class Steps extends Iterator {next(){return {get done(){throw
new Test262Error();},value:42};} get return(){throw new TypeError();}} let f=new Steps().windows(2);assert.throws(Test262Error,function(){f.next();});"# = false := by kernel_rfl
theorem excluded_return_line : admitted r#"class Steps extends Iterator {next(){return
{get done(){throw new Test262Error();},value:42};} get return(){throw new TypeError();}} let f=new Steps().windows(2);assert.throws(Test262Error,function(){f.next();});"# = false := by kernel_rfl
theorem excluded_explicit_fetch : admitted r#"class Steps extends Iterator {next(){return f.next();{get done(){throw new Test262Error();},value:42};} get return(){throw new TypeError();}} let f=new Steps().windows(2);assert.throws(Test262Error,function(){f.next();});"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"class Steps extends Iterator {next(){return {get done(){throw new Test262Error();},value:42};} get return(){throw new TypeError();}} let f=new Steps().windows(2);assert.throws(Test262Error,function(){f.next();});f.return();"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalSteps.Boundary.excluded_wrong_id
#print axioms JsProof.Test262.IteratorProposalSteps.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorProposalSteps.Boundary.excluded_throw_line
#print axioms JsProof.Test262.IteratorProposalSteps.Boundary.excluded_return_line
#print axioms JsProof.Test262.IteratorProposalSteps.Boundary.excluded_explicit_fetch
#print axioms JsProof.Test262.IteratorProposalSteps.Boundary.excluded_trailing

end JsProof.Test262.IteratorProposalSteps.Boundary
