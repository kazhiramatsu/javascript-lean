import Test262IteratorProposalCounts
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalCounts.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalCounts.lexAll s | return false
  return (IteratorProposalCounts.parse ts).isSome

theorem excluded_assign_split : admitted r#"let i=0;let stopped=false;let src={__proto__:Iterator.prototype,next(){+ +i;return {done:false,value:i};},return(){stopped=true;return {};}};assert.sameValue(src.includes(3),true);assert.sameValue(i,3);assert.sameValue(stopped,true);"# = false := by kernel_rfl
theorem excluded_unknown_flag : admitted r#"let i=0;let stopped=false;let src={__proto__:Iterator.prototype,next(){++i;return {done:false,value:i};},return(){closed=true;return {};}};assert.sameValue(src.includes(3),true);assert.sameValue(i,3);assert.sameValue(stopped,true);"# = false := by kernel_rfl
theorem excluded_phantom : admitted r#"let n=0;let r=0;let it={__proto__:Iterator.prototype,next(){++n;if(zz<=2){return {done:false,value:n};}return {done:true,value:undefined};},return(){++r;return {};}};assert.sameValue(it.includes(2,Infinity),false);assert.sameValue(n,3);assert.sameValue(r,0);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalCounts.Boundary.excluded_assign_split
#print axioms JsProof.Test262.IteratorProposalCounts.Boundary.excluded_unknown_flag
#print axioms JsProof.Test262.IteratorProposalCounts.Boundary.excluded_phantom

end JsProof.Test262.IteratorProposalCounts.Boundary
