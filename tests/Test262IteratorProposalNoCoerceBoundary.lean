import Test262IteratorProposalNoCoerce
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalNoCoerce.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalNoCoerce.lexAll s | return false
  return (IteratorProposalNoCoerce.parse ts).isSome

theorem excluded_shadow : admitted r#"let gen=(function*(){})();let saw=false;assert.throws(TypeError,()=>{gen.chunks({toString(){saw=true;return 9;}});});assert.sameValue(saw,false);let saw=false;assert.throws(TypeError,()=>{gen.chunks({valueOf(){saw=true;return 9;}});});assert.sameValue(saw,false);"# = false := by kernel_rfl
theorem excluded_wrong_name : admitted r#"let gen=(function*(){})();let saw=false;assert.throws(TypeError,()=>{gen.chunks({toString(){seen=true;return 9;}});});assert.sameValue(saw,false);let seen=false;assert.throws(TypeError,()=>{gen.chunks({valueOf(){seen=true;return 9;}});});assert.sameValue(seen,false);"# = false := by kernel_rfl
theorem excluded_global_method : admitted r#"let Symbol=(function*(){})();assert.throws(TypeError,()=>{Symbol.chunks(NaN);});"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"let gen=(function*(){})();let saw=false;assert.throws(TypeError,()
=>{gen.chunks({toString(){saw=true;return 9;}});});assert.sameValue(saw,false);let seen=false;assert.throws(TypeError,()=>{gen.chunks({valueOf(){seen=true;return 9;}});});assert.sameValue(seen,false);"# = false := by kernel_rfl
theorem excluded_mutated : admitted r#"let gen=(function*(){})();let saw=false;assert.throws(TypeError,()=>{gen.chunks({toString(){saw=true;return 9;}});});assert.sameValue(saw,false);let seen=false;assert.throws(TypeError,()=>{gen.chunks({valueOf(){seen=true;return 9;}});});assert.sameValue(seen,false);gen.next();"# = false := by kernel_rfl
theorem excluded_unsupported : admitted r#"let gen=(function*(){})();assert.throws(TypeError,()=>{gen.chunks(...[0]);});"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalNoCoerce.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorProposalNoCoerce.Boundary.excluded_wrong_name
#print axioms JsProof.Test262.IteratorProposalNoCoerce.Boundary.excluded_global_method
#print axioms JsProof.Test262.IteratorProposalNoCoerce.Boundary.excluded_restricted
#print axioms JsProof.Test262.IteratorProposalNoCoerce.Boundary.excluded_mutated
#print axioms JsProof.Test262.IteratorProposalNoCoerce.Boundary.excluded_unsupported

end JsProof.Test262.IteratorProposalNoCoerce.Boundary
