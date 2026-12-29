import Test262DateInstantConstructor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInstantConstructor.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateInstantConstructor.lexAll s | return false
  return (DateInstantConstructor.parse ts).isSome

theorem excluded_method : admitted r#"assert.sameValue(isConstructor(Date.prototype.toTemporalInstant), false);
var tick = new Date(243);
assert.throws(TypeError, function () { new tick.valueOf(); }, "not a constructor");
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"assert.sameValue(isConstructor(Date.prototype.toTemporalInstant), false);
var Date = new Date(243);
assert.throws(TypeError, function () { new Date.toTemporalInstant(); }, "not a constructor");
"# = false := by kernel_rfl
theorem excluded_scope : admitted r#"assert.sameValue(isConstructor(Date.prototype.toTemporalInstant), false);
var tick = new Date(243);
assert.throws(TypeError, function () { new other.toTemporalInstant(); }, "not a constructor");
"# = false := by kernel_rfl
theorem excluded_argument : admitted r#"assert.sameValue(isConstructor(Date.prototype.toTemporalInstant), false);
var tick = new Date(243);
assert.throws(TypeError, function () { new tick.toTemporalInstant(5); }, "not a constructor");
"# = false := by kernel_rfl
theorem excluded_ordinary_call : admitted r#"assert.sameValue(isConstructor(Date.prototype.toTemporalInstant), false);
var tick = new Date(243);
assert.throws(TypeError, function () { tick.toTemporalInstant(); }, "not a constructor");
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateInstantConstructor.Boundary.excluded_method
#print axioms JsProof.Test262.DateInstantConstructor.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateInstantConstructor.Boundary.excluded_scope
#print axioms JsProof.Test262.DateInstantConstructor.Boundary.excluded_argument
#print axioms JsProof.Test262.DateInstantConstructor.Boundary.excluded_ordinary_call

end JsProof.Test262.DateInstantConstructor.Boundary
