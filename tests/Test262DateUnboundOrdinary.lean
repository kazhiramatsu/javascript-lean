import Test262DateUnbound
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateUnbound.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateUnbound.lexAll s | none
  let c ← DateUnbound.parse ts
  return DateUnbound.check c

theorem early_box : checked r#"['valueOf', 'toString'].forEach(function(prop) {
  Object.defineProperty(this, prop, { get: function() {
    throw new Test262Error(prop + ': trap');
  }, });
}, this);
var taken = Date.prototype.toJSON;
assert.throws(TypeError, function() { taken(); });
"# = some true := by kernel_rfl
theorem early_hook : checked r#"['toISOString', Symbol.toPrimitive, 'valueOf', 'toString'].forEach(function(prop) {
  Object.defineProperty(this, prop, { get: function() {
    throw new Test262Error(String(prop) + ': trap');
  }, });
}, this);
var taken = Date.prototype[Symbol.toPrimitive];
assert.throws(TypeError, function() { taken('number'); });
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateUnbound.Ordinary.early_box
#print axioms JsProof.Test262.DateUnbound.Ordinary.early_hook

end JsProof.Test262.DateUnbound.Ordinary
