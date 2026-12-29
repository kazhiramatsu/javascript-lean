import Test262DateInheritedProperty
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInheritedProperty.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateInheritedProperty.lexAll s | none
  let c ← DateInheritedProperty.parse ts
  return DateInheritedProperty.check c

theorem inherited_false : checked r#"var record = {}; try { Date.prototype.writable = false; var now = new Date(); Object.defineProperty(record,"stamp",now); verifyProperty(record,"stamp",{writable:false}); } finally { delete Date.prototype.writable; }"# = some true := by kernel_rfl
theorem inherited_true : checked r#"var record = {}; try { Date.prototype.writable = true; var now = new Date(); Object.defineProperty(record,"stamp",now); verifyProperty(record,"stamp",{writable:true}); } finally { delete Date.prototype.writable; }"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateInheritedProperty.Ordinary.inherited_false
#print axioms JsProof.Test262.DateInheritedProperty.Ordinary.inherited_true

end JsProof.Test262.DateInheritedProperty.Ordinary
