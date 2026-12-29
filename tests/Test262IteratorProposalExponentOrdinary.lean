import Test262IteratorProposalExponent
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalExponent.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalExponent.lexAll s | none
  let c ← IteratorProposalExponent.parse ts
  return IteratorProposalExponent.check c

theorem adjacent : checked r#"let cursor=(function*(){})();assert.throws(RangeError,()=>{cursor.chunks(2**32);});cursor.chunks(2**32-1);"# = some true := by kernel_rfl
theorem high : checked r#"let cursor=(function*(){})();assert.throws(RangeError,()=>{cursor.windows(2**53);});cursor.windows(7);"# = some true := by kernel_rfl
theorem signed : checked r#"let cursor=(function*(){})();assert.throws(RangeError,()=>{cursor.windows(-0);});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalExponent.Ordinary.adjacent
#print axioms JsProof.Test262.IteratorProposalExponent.Ordinary.high
#print axioms JsProof.Test262.IteratorProposalExponent.Ordinary.signed

end JsProof.Test262.IteratorProposalExponent.Ordinary
