import Test262IntrinsicPresence
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IntrinsicPresence.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IntrinsicPresence.lexAll s | none
  let c ← IntrinsicPresence.parse ts
  return IntrinsicPresence.check c

theorem hidden_method : checked r#"assert.sameValue(Date.prototype.propertyIsEnumerable('getUTCSeconds'), false);"# = some true := by kernel_rfl
theorem method_key : checked r#"assert.sameValue(Math.hasOwnProperty('trunc'), true, 'standard property');"# = some true := by kernel_rfl
theorem accessor : checked r#"assert.sameValue(RegExp.prototype.hasOwnProperty('source'), true);"# = some true := by kernel_rfl
theorem ctor_hidden : checked r#"assert.sameValue(Boolean.prototype.propertyIsEnumerable('constructor'), false);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IntrinsicPresence.Ordinary.hidden_method
#print axioms JsProof.Test262.IntrinsicPresence.Ordinary.method_key
#print axioms JsProof.Test262.IntrinsicPresence.Ordinary.accessor
#print axioms JsProof.Test262.IntrinsicPresence.Ordinary.ctor_hidden

end JsProof.Test262.IntrinsicPresence.Ordinary
