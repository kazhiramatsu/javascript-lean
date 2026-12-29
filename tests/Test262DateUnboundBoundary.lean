import Test262DateUnbound
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateUnbound.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateUnbound.lexAll s | return false
  return (DateUnbound.parse ts).isSome

theorem excluded_this_arg : admitted r#"['valueOf', 'toString'].forEach(function(prop) {
  Object.defineProperty(this, prop, { get: function() {
    throw new Test262Error(prop + ': trap');
  }, });
});
var taken = Date.prototype.toJSON;
assert.throws(TypeError, function() { taken(); });
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"['valueOf', 'toString'].forEach(function(prop) {
  Object.defineProperty(this, prop, { get: function() {
    throw new Test262Error(prop + ': trap');
  }, });
}, this);
var Date = Date.prototype.toJSON;
assert.throws(TypeError, function() { Date(); });
"# = false := by kernel_rfl
theorem excluded_jump : admitted r#"['valueOf', 'toString'].forEach(function(prop) {
  Object.defineProperty(this, prop, { get: function() {
    throw
new Test262Error(prop + ': trap');
  }, });
}, this);
var taken = Date.prototype.toJSON;
assert.throws(TypeError, function() { taken(); });
"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"['toISOString', Symbol.toPrimitive, 'valueOf', 'valueOf'].forEach(function(prop) {
  Object.defineProperty(this, prop, { get: function() {
    throw new Test262Error(String(prop) + ': trap');
  }, });
}, this);
var taken = Date.prototype[Symbol.toPrimitive];
assert.throws(TypeError, function() { taken('number'); });
"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"['toISOString', Symbol.toPrimitive, 'valueOf', 'toString'].forEach(function(prop) {
  Object.defineProperty(this, prop, { get: function() {
    throw new Test262Error(String(prop) + ': trap');
  }, });
}, this);
var taken = Date.prototype[Symbol.toPrimitive];
assert.throws(TypeError, function() { taken.call(this, 'number'); });
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateUnbound.Boundary.excluded_this_arg
#print axioms JsProof.Test262.DateUnbound.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateUnbound.Boundary.excluded_jump
#print axioms JsProof.Test262.DateUnbound.Boundary.excluded_duplicate
#print axioms JsProof.Test262.DateUnbound.Boundary.excluded_receiver

end JsProof.Test262.DateUnbound.Boundary
