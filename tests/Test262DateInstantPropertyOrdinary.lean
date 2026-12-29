import Test262DateInstantProperty
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInstantProperty.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateInstantProperty.lexAll s | none
  let c ← DateInstantProperty.parse ts
  return DateInstantProperty.check c

theorem arity : checked r#"verifyProperty(Date.prototype.toTemporalInstant, "length", {configurable: true, enumerable: false, writable: false, value: 0});
"# = some true := by kernel_rfl
theorem method : checked r#"verifyProperty(Date.prototype, "toTemporalInstant", {enumerable: false, configurable: true, writable: true});
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateInstantProperty.Ordinary.arity
#print axioms JsProof.Test262.DateInstantProperty.Ordinary.method

end JsProof.Test262.DateInstantProperty.Ordinary
