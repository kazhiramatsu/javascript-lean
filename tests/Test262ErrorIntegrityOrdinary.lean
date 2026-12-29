import Test262ErrorIntegrity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ErrorIntegrity.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ErrorIntegrity.lexAll s | none
  let c ← ErrorIntegrity.parse ts
  return ErrorIntegrity.check c

theorem with_message : checked r#"var sample=new RangeError('boom');Object.freeze(sample);assert(Object.isFrozen(sample));"# = some true := by kernel_rfl
theorem seal_undefined : checked r#"var state=new URIError(undefined);Object.seal(state);assert(Object.isSealed(state),'sealed');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ErrorIntegrity.Ordinary.with_message
#print axioms JsProof.Test262.ErrorIntegrity.Ordinary.seal_undefined

end JsProof.Test262.ErrorIntegrity.Ordinary
