import Test262IteratorProposalNoCoerce
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalNoCoerce.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalNoCoerce.lexAll s | none
  let c ← IteratorProposalNoCoerce.parse ts
  return IteratorProposalNoCoerce.check c

theorem coercion : checked r#"let gen=(function*(){})();let done=false;assert.throws(TypeError,()=>{gen.chunks({valueOf(){done=true;return 9;}});});assert.sameValue(done,true);"# = some false := by kernel_rfl
theorem wrong_exception : checked r#"let gen=(function*(){})();assert.throws(RangeError,()=>{gen.chunks(null);});"# = some false := by kernel_rfl
theorem accepted : checked r#"let gen=(function*(){})();assert.throws(TypeError,()=>{gen.windows(3,'only-full');});"# = some false := by kernel_rfl
theorem range : checked r#"let gen=(function*(){})();assert.throws(TypeError,()=>{gen.chunks(-0);});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalNoCoerce.Wrong.coercion
#print axioms JsProof.Test262.IteratorProposalNoCoerce.Wrong.wrong_exception
#print axioms JsProof.Test262.IteratorProposalNoCoerce.Wrong.accepted
#print axioms JsProof.Test262.IteratorProposalNoCoerce.Wrong.range

end JsProof.Test262.IteratorProposalNoCoerce.Wrong
