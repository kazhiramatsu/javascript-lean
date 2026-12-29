import Test262DateArgumentObject
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateArgumentObject.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateArgumentObject.lexAll s | return false
  return (DateArgumentObject.parse ts).isSome

theorem excluded_newline : admitted r#"var packet = {};
var answer;
packet[Symbol.toPrimitive] = function () { return answer; };
answer = [];
assert.throws(TypeError, function () { new Date(packet); }, "expected rejection");
answer = (function () { return
arguments; }());
assert.throws(TypeError, function () { new Date(packet); }, "expected rejection");
answer = {};
assert.throws(TypeError, function () { new Date(packet); }, "expected rejection");
"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var packet = {};
var packet;
packet[Symbol.toPrimitive] = function () { return packet; };
packet = [];
assert.throws(TypeError, function () { new Date(packet); }, "expected rejection");
packet = (function () { return arguments; }());
assert.throws(TypeError, function () { new Date(packet); }, "expected rejection");
packet = {};
assert.throws(TypeError, function () { new Date(packet); }, "expected rejection");
"# = false := by kernel_rfl
theorem excluded_array_item : admitted r#"var packet = {};
var answer;
packet[Symbol.toPrimitive] = function () { return answer; };
answer = [1];
assert.throws(TypeError, function () { new Date(packet); }, "expected rejection");
answer = (function () { return arguments; }());
assert.throws(TypeError, function () { new Date(packet); }, "expected rejection");
answer = {};
assert.throws(TypeError, function () { new Date(packet); }, "expected rejection");
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Object = {};
var answer;
Object[Symbol.toPrimitive] = function () { return answer; };
answer = [];
assert.throws(TypeError, function () { new Date(Object); }, "expected rejection");
answer = (function () { return arguments; }());
assert.throws(TypeError, function () { new Date(Object); }, "expected rejection");
answer = {};
assert.throws(TypeError, function () { new Date(Object); }, "expected rejection");
"# = false := by kernel_rfl
theorem excluded_fresh : admitted r#"var packet = {};
var answer;
packet[Symbol.toPrimitive] = function () { return answer; };
answer = [];
assert.throws(TypeError, function () { new Date(answer); }, "expected rejection");
answer = (function () { return arguments; }());
assert.throws(TypeError, function () { new Date(packet); }, "expected rejection");
answer = {};
assert.throws(TypeError, function () { new Date(packet); }, "expected rejection");
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateArgumentObject.Boundary.excluded_newline
#print axioms JsProof.Test262.DateArgumentObject.Boundary.excluded_alias
#print axioms JsProof.Test262.DateArgumentObject.Boundary.excluded_array_item
#print axioms JsProof.Test262.DateArgumentObject.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateArgumentObject.Boundary.excluded_fresh

end JsProof.Test262.DateArgumentObject.Boundary
