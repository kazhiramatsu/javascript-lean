import Test262ArrayConfigGuard
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayConfigGuard.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ArrayConfigGuard.lexAll s | return false
  return (ArrayConfigGuard.parse ts).isSome

theorem excluded_line : admitted r#"let sequence = [2,3,5]; assert.throws(TypeError, ()
=> { Object.defineProperty(sequence, 'length', { value: 3, configurable: true }); });"# = false := by kernel_rfl
theorem excluded_wrong_key : admitted r#"let sequence = [2,3,5]; assert.throws(TypeError, () => { Object.defineProperty(sequence, '0', { value: 3, configurable: true }); });"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"let Object = [2,3,5]; assert.throws(TypeError, () => { Object.defineProperty(Object, 'length', { value: 3, configurable: true }); });"# = false := by kernel_rfl

#print axioms JsProof.Test262.ArrayConfigGuard.Boundary.excluded_line
#print axioms JsProof.Test262.ArrayConfigGuard.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.ArrayConfigGuard.Boundary.excluded_shadow

end JsProof.Test262.ArrayConfigGuard.Boundary
