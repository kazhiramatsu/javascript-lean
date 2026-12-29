import Test262ArrayConfigGuard
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayConfigGuard.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ArrayConfigGuard.lexAll s | none
  let c ← ArrayConfigGuard.parse ts
  return ArrayConfigGuard.check c

theorem unchanged : checked r#"let sequence = [2,3,5]; assert.throws(TypeError, () => { Object.defineProperty(sequence, 'length', { configurable: true }); }); assert.throws(TypeError, () => { Object.defineProperty(sequence, 'length', { value: 0, configurable: true }); }); assert.throws(TypeError, () => { Object.defineProperty(sequence, 'length', { value: 3, configurable: true }); }); assert.throws(TypeError, () => { Object.defineProperty(sequence, 'length', { value: 4, configurable: true }); });"# = some true := by kernel_rfl
theorem growth : checked r#"let sequence = [2,3,5]; assert.throws(TypeError, () => { Object.defineProperty(sequence, 'length', { value: 15, configurable: true }); });"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ArrayConfigGuard.Ordinary.unchanged
#print axioms JsProof.Test262.ArrayConfigGuard.Ordinary.growth

end JsProof.Test262.ArrayConfigGuard.Ordinary
