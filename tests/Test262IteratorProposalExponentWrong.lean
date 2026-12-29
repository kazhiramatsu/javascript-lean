import Test262IteratorProposalExponent
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalExponent.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalExponent.lexAll s | none
  let c ← IteratorProposalExponent.parse ts
  return IteratorProposalExponent.check c

theorem wrong_size : checked r#"let cursor=(function*(){})();assert.throws(RangeError,()=>{cursor.chunks(2**32);});cursor.chunks(2**32);"# = some false := by kernel_rfl
theorem wrong_error : checked r#"let cursor=(function*(){})();assert.throws(TypeError,()=>{cursor.chunks(2**32);});cursor.chunks(2**32-1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalExponent.Wrong.wrong_size
#print axioms JsProof.Test262.IteratorProposalExponent.Wrong.wrong_error

end JsProof.Test262.IteratorProposalExponent.Wrong
