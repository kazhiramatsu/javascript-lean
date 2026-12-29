import Test262IteratorProposalSteps
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalSteps.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalSteps.lexAll s | none
  let c ← IteratorProposalSteps.parse ts
  return IteratorProposalSteps.check c

theorem getter : checked r#"class Steps extends Iterator {get next(){throw new Test262Error();} get return(){throw new TypeError();}} let f=new Steps();assert.throws(Test262Error,function(){f.chunks(2);});"# = some true := by kernel_rfl
theorem later : checked r#"class Steps extends Iterator {next(){return {get done(){throw new Test262Error();},value:42};} get return(){throw new TypeError();}} let f=new Steps().windows(2);assert.throws(Test262Error,function(){f.next();});"# = some true := by kernel_rfl
theorem complete : checked r#"let f={__proto__:Iterator.prototype,next(){return {done:true,get value(){throw new Test262Error();}};},get return(){throw new TypeError();}};assert.sameValue(f.includes(5),false);"# = some true := by kernel_rfl
theorem ignored : checked r#"class Steps extends Iterator {next(){return {done:true,get value(){throw new Test262Error();}};} get return(){throw new TypeError();}} let f=new Steps().windows(2);f.next();"# = some true := by kernel_rfl
theorem primitive : checked r#"let f={__proto__:Iterator.prototype,next(){return null;},get return(){throw new TypeError();}};assert.throws(TypeError,function(){f.includes(5);});"# = some true := by kernel_rfl
theorem item_failure : checked r#"class Steps extends Iterator {next(){return {done:false,get value(){throw new Test262Error();}};} get return(){throw new TypeError();}} let f=new Steps().windows(2);assert.throws(Test262Error,function(){f.next();});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalSteps.Ordinary.getter
#print axioms JsProof.Test262.IteratorProposalSteps.Ordinary.later
#print axioms JsProof.Test262.IteratorProposalSteps.Ordinary.complete
#print axioms JsProof.Test262.IteratorProposalSteps.Ordinary.ignored
#print axioms JsProof.Test262.IteratorProposalSteps.Ordinary.primitive
#print axioms JsProof.Test262.IteratorProposalSteps.Ordinary.item_failure

end JsProof.Test262.IteratorProposalSteps.Ordinary
