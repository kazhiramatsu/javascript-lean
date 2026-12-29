import Test262IteratorProposalSkipped
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalSkipped.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalSkipped.lexAll s | return false
  return (IteratorProposalSkipped.parse ts).isSome

theorem excluded_split : admitted r#"function testSkip(value,label){let done=false;let src={__proto__:Iterator.prototype,get next(){throw new Test262Error('skip');},return(){done=true;return {};},};assert.throws(TypeError,function(){src.includes(4,value);},label+' error');assert.sameValue(done,true,label+' close');}testSkip(2 n,'sample');"# = false := by kernel_rfl
theorem excluded_wrong_function : admitted r#"function testSkip(value,label){let done=false;let src={__proto__:Iterator.prototype,get next(){throw new Test262Error('skip');},return(){done=true;return {};},};assert.throws(TypeError,function(){src.includes(4,value);},label+' error');assert.sameValue(done,true,label+' close');}another(2n,'sample');"# = false := by kernel_rfl
theorem excluded_wrong_receiver : admitted r#"let done=false;let src={__proto__:Iterator.prototype,get next(){throw new Test262Error('skip');},return(){done=true;return {};},};let did=false;assert.throws(TypeError,function(){alt.includes(8,{toString(){did=true;return '8';}});});assert.sameValue(did,false);assert.sameValue(done,true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalSkipped.Boundary.excluded_split
#print axioms JsProof.Test262.IteratorProposalSkipped.Boundary.excluded_wrong_function
#print axioms JsProof.Test262.IteratorProposalSkipped.Boundary.excluded_wrong_receiver

end JsProof.Test262.IteratorProposalSkipped.Boundary
