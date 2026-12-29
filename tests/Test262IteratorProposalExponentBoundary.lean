import Test262IteratorProposalExponent
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalExponent.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalExponent.lexAll s | return false
  return (IteratorProposalExponent.parse ts).isSome

theorem excluded_split : admitted r#"let cursor=(function*(){})();assert.throws(RangeError,()=>{cursor.chunks(2* *32);});cursor.chunks(2**32-1);"# = false := by kernel_rfl
theorem excluded_base : admitted r#"let cursor=(function*(){})();assert.throws(RangeError,()=>{cursor.chunks(-2**32);});cursor.chunks(2**32-1);"# = false := by kernel_rfl
theorem excluded_exponent : admitted r#"let cursor=(function*(){})();assert.throws(RangeError,()=>{cursor.chunks(2**31);});cursor.chunks(2**32-1);"# = false := by kernel_rfl
theorem excluded_member : admitted r#"let cursor=(function*(){})();assert.throws(RangeError,()=>{cursor.windows(2**32);});cursor.chunks(2**32-1);"# = false := by kernel_rfl
theorem excluded_arrow : admitted r#"let cursor=(function*(){})();assert.throws(RangeError,()
=>{cursor.chunks(2**32);});cursor.chunks(2**32-1);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalExponent.Boundary.excluded_split
#print axioms JsProof.Test262.IteratorProposalExponent.Boundary.excluded_base
#print axioms JsProof.Test262.IteratorProposalExponent.Boundary.excluded_exponent
#print axioms JsProof.Test262.IteratorProposalExponent.Boundary.excluded_member
#print axioms JsProof.Test262.IteratorProposalExponent.Boundary.excluded_arrow

end JsProof.Test262.IteratorProposalExponent.Boundary
