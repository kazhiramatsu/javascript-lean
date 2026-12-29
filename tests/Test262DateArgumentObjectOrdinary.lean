import Test262DateArgumentObject
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateArgumentObject.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateArgumentObject.lexAll s | none
  let c ← DateArgumentObject.parse ts
  return DateArgumentObject.check c

theorem all_forms : checked r#"var packet = {};
var answer;
packet[Symbol.toPrimitive] = function () { return answer; };
answer = [];
assert.throws(TypeError, function () { new Date(packet); }, "expected rejection");
answer = (function () { return arguments; }());
assert.throws(TypeError, function () { new Date(packet); }, "expected rejection");
answer = {};
assert.throws(TypeError, function () { new Date(packet); }, "expected rejection");
"# = some true := by kernel_rfl
theorem bare_result : checked r#"var packet = {};
var answer;
packet[Symbol.toPrimitive] = function () { return answer; };
answer = {};
assert.throws(TypeError, function () { new Date(packet); }, "expected rejection");
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateArgumentObject.Ordinary.all_forms
#print axioms JsProof.Test262.DateArgumentObject.Ordinary.bare_result

end JsProof.Test262.DateArgumentObject.Ordinary
