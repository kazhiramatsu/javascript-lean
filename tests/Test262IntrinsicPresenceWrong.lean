import Test262IntrinsicPresence
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IntrinsicPresence.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IntrinsicPresence.lexAll s | none
  let c ← IntrinsicPresence.parse ts
  return IntrinsicPresence.check c

theorem expected_missing : checked r#"assert.sameValue(Date.prototype.hasOwnProperty('setMonth'), false);"# = some false := by kernel_rfl
theorem visible_slot : checked r#"assert.sameValue(Number.prototype.propertyIsEnumerable('valueOf'), true);"# = some false := by kernel_rfl
theorem wrong_accessor : checked r#"assert.sameValue(RegExp.prototype.hasOwnProperty('dotAll'), false);"# = some false := by kernel_rfl
theorem wrong_constructor : checked r#"assert.sameValue(Error.prototype.hasOwnProperty('constructor'), false);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IntrinsicPresence.Wrong.expected_missing
#print axioms JsProof.Test262.IntrinsicPresence.Wrong.visible_slot
#print axioms JsProof.Test262.IntrinsicPresence.Wrong.wrong_accessor
#print axioms JsProof.Test262.IntrinsicPresence.Wrong.wrong_constructor

end JsProof.Test262.IntrinsicPresence.Wrong
