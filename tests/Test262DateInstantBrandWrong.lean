import Test262DateInstantBrand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInstantBrand.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateInstantBrand.lexAll s | none
  let c ← DateInstantBrand.parse ts
  return DateInstantBrand.check c

theorem receiver_range : checked r#"var toTemporalInstant = Date.prototype.toTemporalInstant;
var args = (function(){return arguments;}());
assert.sameValue(typeof toTemporalInstant, "function", "callable method");
assert.throws(RangeError, function(){toTemporalInstant.call(args);}, "entry 0");
"# = some false := by kernel_rfl
theorem wrong_typeof : checked r#"var toTemporalInstant = Date.prototype.toTemporalInstant;
var symbol = Symbol();
assert.sameValue(typeof toTemporalInstant, "object", "callable method");
assert.throws(TypeError, function(){toTemporalInstant.call(0);}, "entry 0");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateInstantBrand.Wrong.receiver_range
#print axioms JsProof.Test262.DateInstantBrand.Wrong.wrong_typeof

end JsProof.Test262.DateInstantBrand.Wrong
