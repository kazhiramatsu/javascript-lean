import Test262DateInstantBrand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInstantBrand.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateInstantBrand.lexAll s | return false
  return (DateInstantBrand.parse ts).isSome

theorem excluded_other_binding : admitted r#"var toTemporalInstant = Date.prototype.toTemporalInstant;
var args = (function(){return arguments;}());
assert.sameValue(typeof toTemporalInstant, "function", "callable method");
assert.throws(TypeError, function(){toTemporalInstant.call(symbol);}, "entry 0");
assert.throws(TypeError, function(){toTemporalInstant.call([]);}, "entry 1");
assert.throws(TypeError, function(){toTemporalInstant.call(function(){});}, "entry 2");
assert.throws(TypeError, function(){toTemporalInstant.call(args);}, "entry 3");
"# = false := by kernel_rfl
theorem excluded_line : admitted r#"var toTemporalInstant = Date.prototype.toTemporalInstant;
var args = (function(){return
arguments;}());
assert.sameValue(typeof toTemporalInstant, "function", "callable method");
assert.throws(TypeError, function(){toTemporalInstant.call(args);}, "entry 0");
assert.throws(TypeError, function(){toTemporalInstant.call([]);}, "entry 1");
assert.throws(TypeError, function(){toTemporalInstant.call(function(){});}, "entry 2");
assert.throws(TypeError, function(){toTemporalInstant.call(args);}, "entry 3");
"# = false := by kernel_rfl
theorem excluded_method : admitted r#"var toTemporalInstant = Date.prototype.valueOf;
var symbol = Symbol();
assert.sameValue(typeof toTemporalInstant, "function", "callable method");
assert.throws(TypeError, function(){toTemporalInstant.call(12n);}, "entry 0");
assert.throws(TypeError, function(){toTemporalInstant.call(symbol);}, "entry 1");
assert.throws(TypeError, function(){toTemporalInstant.call("");}, "entry 2");
assert.throws(TypeError, function(){toTemporalInstant.call(Date.prototype);}, "entry 3");
"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"var toTemporalInstant = Date.prototype.toTemporalInstant;
var symbol = Symbol();
assert.sameValue(typeof toTemporalInstant, "function", "callable method");
assert.throws(TypeError, function(){toTemporalInstant.call(new Date(0));}, "entry 0");
assert.throws(TypeError, function(){toTemporalInstant.call(symbol);}, "entry 1");
assert.throws(TypeError, function(){toTemporalInstant.call("");}, "entry 2");
assert.throws(TypeError, function(){toTemporalInstant.call(Date.prototype);}, "entry 3");
"# = false := by kernel_rfl
theorem excluded_argument : admitted r#"var toTemporalInstant = Date.prototype.toTemporalInstant;
var symbol = Symbol();
assert.sameValue(typeof toTemporalInstant, "function", "callable method");
assert.throws(TypeError, function(){toTemporalInstant.call(12n);}, "entry 0");
assert.throws(TypeError, function(){toTemporalInstant.call(symbol,17);}, "entry 1");
assert.throws(TypeError, function(){toTemporalInstant.call("");}, "entry 2");
assert.throws(TypeError, function(){toTemporalInstant.call(Date.prototype);}, "entry 3");
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateInstantBrand.Boundary.excluded_other_binding
#print axioms JsProof.Test262.DateInstantBrand.Boundary.excluded_line
#print axioms JsProof.Test262.DateInstantBrand.Boundary.excluded_method
#print axioms JsProof.Test262.DateInstantBrand.Boundary.excluded_receiver
#print axioms JsProof.Test262.DateInstantBrand.Boundary.excluded_argument

end JsProof.Test262.DateInstantBrand.Boundary
