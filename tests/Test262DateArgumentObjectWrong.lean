import Test262DateArgumentObject
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateArgumentObject.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateArgumentObject.lexAll s | none
  let c ← DateArgumentObject.parse ts
  return DateArgumentObject.check c

theorem wrong_middle : checked r#"var packet = {};
var answer;
packet[Symbol.toPrimitive] = function () { return answer; };
answer = [];
assert.throws(TypeError, function () { new Date(packet); }, "expected rejection");
answer = (function () { return arguments; }());
assert.throws(RangeError, function () { new Date(packet); }, "expected rejection");
answer = {};
assert.throws(TypeError, function () { new Date(packet); }, "expected rejection");
"# = some false := by kernel_rfl
theorem wrong_only : checked r#"var packet = {};
var answer;
packet[Symbol.toPrimitive] = function () { return answer; };
answer = [];
assert.throws(RangeError, function () { new Date(packet); }, "expected rejection");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateArgumentObject.Wrong.wrong_middle
#print axioms JsProof.Test262.DateArgumentObject.Wrong.wrong_only

end JsProof.Test262.DateArgumentObject.Wrong
