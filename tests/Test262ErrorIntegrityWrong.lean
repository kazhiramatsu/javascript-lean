import Test262ErrorIntegrity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ErrorIntegrity.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := ErrorIntegrity.lexAll s | none
  let c ← ErrorIntegrity.parse ts
  return ErrorIntegrity.check c

theorem not_frozen : checked r#"var sample=new RangeError('boom');Object.freeze(sample);assert(!Object.isFrozen(sample));"# = some false := by kernel_rfl
theorem not_sealed : checked r#"var state=new URIError(undefined);Object.seal(state);assert(!Object.isSealed(state),'sealed');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ErrorIntegrity.Wrong.not_frozen
#print axioms JsProof.Test262.ErrorIntegrity.Wrong.not_sealed

end JsProof.Test262.ErrorIntegrity.Wrong
