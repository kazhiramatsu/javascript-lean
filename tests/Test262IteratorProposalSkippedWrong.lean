import Test262IteratorProposalSkipped
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalSkipped.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalSkipped.lexAll s | none
  let c ← IteratorProposalSkipped.parse ts
  return IteratorProposalSkipped.check c

theorem argument : checked r#"function testSkip(value,label){let done=false;let src={__proto__:Iterator.prototype,get next(){throw new Test262Error('skip');},return(){done=true;return {};},};assert.throws(TypeError,function(){src.includes(4,value);},label+' error');assert.sameValue(done,true,label+' close');}testSkip(1,'sample');"# = some false := by kernel_rfl
theorem not_closed : checked r#"function testSkip(value,label){let done=false;let src={__proto__:Iterator.prototype,get next(){throw new Test262Error('skip');},return(){done=true;return {};},};assert.throws(TypeError,function(){src.includes(4,value);},label+' error');assert.sameValue(done,false,label+' close');}testSkip(true,'sample');"# = some false := by kernel_rfl
theorem called : checked r#"let done=false;let src={__proto__:Iterator.prototype,get next(){throw new Test262Error('skip');},return(){done=true;return {};},};let did=false;assert.throws(TypeError,function(){src.includes(8,{valueOf(){did=true;return '8';}});});assert.sameValue(did,true);assert.sameValue(done,true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalSkipped.Wrong.argument
#print axioms JsProof.Test262.IteratorProposalSkipped.Wrong.not_closed
#print axioms JsProof.Test262.IteratorProposalSkipped.Wrong.called

end JsProof.Test262.IteratorProposalSkipped.Wrong
