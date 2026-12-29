import Test262DateUnbound
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateUnbound.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateUnbound.lexAll s | none
  let c ← DateUnbound.parse ts
  return DateUnbound.check c

theorem wrong_hook : checked r#"['toISOString', Symbol.toPrimitive, 'valueOf', 'toString'].forEach(function(prop) {
  Object.defineProperty(this, prop, { get: function() {
    throw new Test262Error(String(prop) + ': trap');
  }, });
}, this);
var taken = Date.prototype[Symbol.toPrimitive];
assert.throws(RangeError, function() { taken('number'); });
"# = some false := by kernel_rfl
theorem wrong_box : checked r#"['valueOf', 'toString'].forEach(function(prop) {
  Object.defineProperty(this, prop, { get: function() {
    throw new Test262Error(prop + ': trap');
  }, });
}, this);
var taken = Date.prototype.toJSON;
assert.throws(RangeError, function() { taken(); });
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateUnbound.Wrong.wrong_hook
#print axioms JsProof.Test262.DateUnbound.Wrong.wrong_box

end JsProof.Test262.DateUnbound.Wrong
