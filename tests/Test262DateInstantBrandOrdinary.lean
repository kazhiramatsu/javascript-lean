import Test262DateInstantBrand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInstantBrand.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateInstantBrand.lexAll s | none
  let c ← DateInstantBrand.parse ts
  return DateInstantBrand.check c

theorem bigint_symbol : checked r#"var toTemporalInstant = Date.prototype.toTemporalInstant;
var symbol = Symbol();
assert.sameValue(typeof toTemporalInstant, "function", "callable method");
assert.throws(TypeError, function(){toTemporalInstant.call(12n);}, "entry 0");
assert.throws(TypeError, function(){toTemporalInstant.call(symbol);}, "entry 1");
assert.throws(TypeError, function(){toTemporalInstant.call("");}, "entry 2");
assert.throws(TypeError, function(){toTemporalInstant.call(Date.prototype);}, "entry 3");
"# = some true := by kernel_rfl
theorem preserved_receiver : checked r#"var toTemporalInstant = Date.prototype.toTemporalInstant;
var args = (function(){return arguments;}());
assert.sameValue(typeof toTemporalInstant, "function", "callable method");
assert.throws(TypeError, function(){toTemporalInstant.call(args);}, "entry 0");
assert.throws(TypeError, function(){toTemporalInstant.call([]);}, "entry 1");
assert.throws(TypeError, function(){toTemporalInstant.call(function(){});}, "entry 2");
assert.throws(TypeError, function(){toTemporalInstant.call(args);}, "entry 3");
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateInstantBrand.Ordinary.bigint_symbol
#print axioms JsProof.Test262.DateInstantBrand.Ordinary.preserved_receiver

end JsProof.Test262.DateInstantBrand.Ordinary
