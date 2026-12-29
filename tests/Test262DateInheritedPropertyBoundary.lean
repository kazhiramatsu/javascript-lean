import Test262DateInheritedProperty
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInheritedProperty.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateInheritedProperty.lexAll s | return false
  return (DateInheritedProperty.parse ts).isSome

theorem excluded_different_key : admitted r#"var record = {}; try { Date.prototype.writable = false; var now = new Date(); Object.defineProperty(record,"stamp",now); verifyProperty(record,"other",{writable:false}); } finally { delete Date.prototype.writable; }"# = false := by kernel_rfl
theorem excluded_other_delete : admitted r#"var record = {}; try { Date.prototype.writable = false; var now = new Date(); Object.defineProperty(record,"stamp",now); verifyProperty(record,"stamp",{writable:false}); } finally { delete Date.prototype.enumerable; }"# = false := by kernel_rfl
theorem excluded_explicit_time : admitted r#"var record = {}; try { Date.prototype.writable = false; var now = new Date(0); Object.defineProperty(record,"stamp",now); verifyProperty(record,"stamp",{writable:false}); } finally { delete Date.prototype.writable; }"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateInheritedProperty.Boundary.excluded_different_key
#print axioms JsProof.Test262.DateInheritedProperty.Boundary.excluded_other_delete
#print axioms JsProof.Test262.DateInheritedProperty.Boundary.excluded_explicit_time

end JsProof.Test262.DateInheritedProperty.Boundary
