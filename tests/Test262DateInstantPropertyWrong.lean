import Test262DateInstantProperty
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInstantProperty.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateInstantProperty.lexAll s | none
  let c ← DateInstantProperty.parse ts
  return DateInstantProperty.check c

theorem arity_one : checked r#"verifyProperty(Date.prototype.toTemporalInstant, "length", {configurable: true, enumerable: false, writable: false, value: 1});
"# = some false := by kernel_rfl
theorem hidden : checked r#"verifyProperty(Date.prototype, "toTemporalInstant", {enumerable: true, configurable: true, writable: true});
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateInstantProperty.Wrong.arity_one
#print axioms JsProof.Test262.DateInstantProperty.Wrong.hidden

end JsProof.Test262.DateInstantProperty.Wrong
