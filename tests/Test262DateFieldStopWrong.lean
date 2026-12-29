import Test262DateFieldStop
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateFieldStop.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateFieldStop.lexAll s | none
  let c ← DateFieldStop.parse ts
  return DateFieldStop.check c

theorem wrong_order : checked r#"var boom={toString:function() {throw new Test262Error();}};
var last={toString:function() {seen += 1;}};
var seen=0;
assert.throws(Test262Error, function() {new Date(2030, boom, last);}, "conversion");
assert.sameValue(seen, 1, "counter");
assert.throws(Test262Error, function() {Date.UTC(boom, last);}, "conversion");
assert.sameValue(seen, 0, "counter");
"# = some false := by kernel_rfl
theorem wrong_exception : checked r#"var boom={toString:function() {throw new Test262Error();}};
var last={toString:function() {seen += 1;}};
var seen=0;
assert.throws(TypeError, function() {new Date(2030, boom, last);}, "conversion");
assert.sameValue(seen, 0, "counter");
assert.throws(Test262Error, function() {Date.UTC(boom, last);}, "conversion");
assert.sameValue(seen, 0, "counter");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateFieldStop.Wrong.wrong_order
#print axioms JsProof.Test262.DateFieldStop.Wrong.wrong_exception

end JsProof.Test262.DateFieldStop.Wrong
