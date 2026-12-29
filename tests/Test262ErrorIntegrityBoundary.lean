import Test262ErrorIntegrity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ErrorIntegrity.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ErrorIntegrity.lexAll s | return false
  return (ErrorIntegrity.parse ts).isSome

theorem excluded_read_other : admitted r#"var sample=new RangeError('boom');Object.freeze(sample);assert(Object.isFrozen(other));"# = false := by kernel_rfl
theorem excluded_changed_query : admitted r#"var sample=new RangeError('boom');Object.freeze(sample);assert(Object.isSealed(sample));"# = false := by kernel_rfl
theorem excluded_side_effect : admitted r#"var sample=new RangeError(read());Object.freeze(sample);assert(Object.isFrozen(sample));"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Object=new RangeError('boom');Object.freeze(Object);assert(Object.isFrozen(Object));"# = false := by kernel_rfl

#print axioms JsProof.Test262.ErrorIntegrity.Boundary.excluded_read_other
#print axioms JsProof.Test262.ErrorIntegrity.Boundary.excluded_changed_query
#print axioms JsProof.Test262.ErrorIntegrity.Boundary.excluded_side_effect
#print axioms JsProof.Test262.ErrorIntegrity.Boundary.excluded_shadow

end JsProof.Test262.ErrorIntegrity.Boundary
