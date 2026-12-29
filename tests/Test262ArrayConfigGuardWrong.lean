import Test262ArrayConfigGuard
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayConfigGuard.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := ArrayConfigGuard.lexAll s | none
  let c ← ArrayConfigGuard.parse ts
  return ArrayConfigGuard.check c

theorem allowed : checked r#"let sequence = [2,3,5]; assert.throws(TypeError, () => { Object.defineProperty(sequence, 'length', { value: 0, configurable: false }); });"# = some false := by kernel_rfl
theorem unchanged_allowed : checked r#"let sequence = [2,3,5]; assert.throws(TypeError, () => { Object.defineProperty(sequence, 'length', { configurable: false }); });"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArrayConfigGuard.Wrong.allowed
#print axioms JsProof.Test262.ArrayConfigGuard.Wrong.unchanged_allowed

end JsProof.Test262.ArrayConfigGuard.Wrong
