import Test262DateInstantProperty
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInstantProperty.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateInstantProperty.lexAll s | return false
  return (DateInstantProperty.parse ts).isSome

theorem excluded_repeat : admitted r#"verifyProperty(Date.prototype.toTemporalInstant, "length", {configurable: true, enumerable: false, writable: false, value: 0});
verifyProperty(Date.prototype.toTemporalInstant, "length", {configurable: true, enumerable: false, writable: false, value: 0});
"# = false := by kernel_rfl
theorem excluded_object_write : admitted r#"verifyProperty(Date.prototype, "toTemporalInstant", {enumerable: false, configurable: true, writable: true});
Date.prototype = 1;
"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"verifyProperty(Date.prototype.toTemporalInstant, "length", {configurable: true, enumerable: false, writable: false, value: 0, value: 0});
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateInstantProperty.Boundary.excluded_repeat
#print axioms JsProof.Test262.DateInstantProperty.Boundary.excluded_object_write
#print axioms JsProof.Test262.DateInstantProperty.Boundary.excluded_duplicate

end JsProof.Test262.DateInstantProperty.Boundary
