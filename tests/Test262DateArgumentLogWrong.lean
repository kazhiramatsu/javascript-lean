import Test262DateArgumentLog
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateArgumentLog.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateArgumentLog.lexAll s | none
  let c ← DateArgumentLog.parse ts
  return DateArgumentLog.check c

theorem second : checked r#"var packet = {};
var seen = 0;
var received, supplied;
packet[Symbol.toPrimitive] = function () {
  seen += 1; received = this; supplied = arguments;
};
new Date(packet);
assert.sameValue(seen, 2, "counter");
assert.sameValue(received, packet, "context");
assert.sameValue(supplied.length, 1);
assert.sameValue(supplied[0], "default");
"# = some false := by kernel_rfl
theorem arity : checked r#"var packet = {};
var seen = 0;
var received, supplied;
packet[Symbol.toPrimitive] = function () {
  received = this; supplied = arguments; seen += 1;
};
new Date(packet);
assert.sameValue(seen, 1, "counter");
assert.sameValue(received, packet, "context");
assert.sameValue(supplied.length, 0);
assert.sameValue(supplied[0], "default");
"# = some false := by kernel_rfl
theorem hint : checked r#"var packet = {};
var seen = 0;
var received, supplied;
packet[Symbol.toPrimitive] = function () {
  seen += 1; received = this; supplied = arguments;
};
new Date(packet);
assert.sameValue(seen, 1, "counter");
assert.sameValue(received, packet, "context");
assert.sameValue(supplied.length, 1);
assert.sameValue(supplied[0], "number");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateArgumentLog.Wrong.second
#print axioms JsProof.Test262.DateArgumentLog.Wrong.arity
#print axioms JsProof.Test262.DateArgumentLog.Wrong.hint

end JsProof.Test262.DateArgumentLog.Wrong
