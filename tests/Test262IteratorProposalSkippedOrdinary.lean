import Test262IteratorProposalSkipped
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalSkipped.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalSkipped.lexAll s | none
  let c ← IteratorProposalSkipped.parse ts
  return IteratorProposalSkipped.check c

theorem fresh : checked r#"function testSkip(value,label){let done=false;let src={__proto__:Iterator.prototype,get next(){throw new Test262Error('skip');},return(){done=true;return {};},};assert.throws(TypeError,function(){src.includes(4,value);},label+' error');assert.sameValue(done,true,label+' close');}testSkip(2n,'sample');testSkip(Symbol(),'symbol');testSkip([], 'array');"# = some true := by kernel_rfl
theorem rounded : checked r#"function testSkip(value,label){let done=false;let src={__proto__:Iterator.prototype,get next(){throw new Test262Error('skip');},return(){done=true;return {};},};assert.throws(RangeError,function(){src.includes(4,value);},label+' error');assert.sameValue(done,true,label+' close');}testSkip(Number.MAX_SAFE_INTEGER+3,'sample');"# = some true := by kernel_rfl
theorem hook : checked r#"let done=false;let src={__proto__:Iterator.prototype,get next(){throw new Test262Error('skip');},return(){done=true;return {};},};let did=false;assert.throws(TypeError,function(){src.includes(8,{toString(){did=true;return '8';}});});assert.sameValue(did,false);assert.sameValue(done,true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalSkipped.Ordinary.fresh
#print axioms JsProof.Test262.IteratorProposalSkipped.Ordinary.rounded
#print axioms JsProof.Test262.IteratorProposalSkipped.Ordinary.hook

end JsProof.Test262.IteratorProposalSkipped.Ordinary
