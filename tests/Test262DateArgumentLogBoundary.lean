import Test262DateArgumentLog
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateArgumentLog.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateArgumentLog.lexAll s | return false
  return (DateArgumentLog.parse ts).isSome

theorem excluded_receiver : admitted r#"var packet = {};
var seen = 0;
var received, supplied;
packet[Symbol.toPrimitive] = function () {
  received = this; supplied = arguments; seen += 1;
};
new Date(packet);
assert.sameValue(seen, 1, "counter");
assert.sameValue(received, supplied, "context");
assert.sameValue(supplied.length, 1);
assert.sameValue(supplied[0], "default");
"# = false := by kernel_rfl
theorem excluded_step : admitted r#"var packet = {};
var seen = 0;
var received, supplied;
packet[Symbol.toPrimitive] = function () {
  seen += 2; received = this; supplied = arguments;
};
new Date(packet);
assert.sameValue(seen, 1, "counter");
assert.sameValue(received, packet, "context");
assert.sameValue(supplied.length, 1);
assert.sameValue(supplied[0], "default");
"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var packet = {};
var seen = 0;
var received, received;
packet[Symbol.toPrimitive] = function () {
  received = this; received = arguments; seen += 1;
};
new Date(packet);
assert.sameValue(seen, 1, "counter");
assert.sameValue(received, packet, "context");
assert.sameValue(received.length, 1);
assert.sameValue(received[0], "default");
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Date = {};
var seen = 0;
var received, supplied;
Date[Symbol.toPrimitive] = function () {
  seen += 1; received = this; supplied = arguments;
};
new Date(Date);
assert.sameValue(seen, 1, "counter");
assert.sameValue(received, Date, "context");
assert.sameValue(supplied.length, 1);
assert.sameValue(supplied[0], "default");
"# = false := by kernel_rfl
theorem excluded_subscript : admitted r#"var packet = {};
var seen = 0;
var received, supplied;
packet[Symbol.toPrimitive] = function () {
  received = this; supplied = arguments; seen += 1;
};
new Date(packet);
assert.sameValue(seen, 1, "counter");
assert.sameValue(received, packet, "context");
assert.sameValue(supplied.length, 1);
assert.sameValue(supplied[1], "default");
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateArgumentLog.Boundary.excluded_receiver
#print axioms JsProof.Test262.DateArgumentLog.Boundary.excluded_step
#print axioms JsProof.Test262.DateArgumentLog.Boundary.excluded_alias
#print axioms JsProof.Test262.DateArgumentLog.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateArgumentLog.Boundary.excluded_subscript

end JsProof.Test262.DateArgumentLog.Boundary
