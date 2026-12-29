import Test262DateJSONAbrupt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateJSONAbrupt.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateJSONAbrupt.lexAll s | none
  let c ← DateJSONAbrupt.parse ts
  return DateJSONAbrupt.check c

theorem wrong_iso : checked r#"var row = {toISOString() { throw new Test262Error(); }};
assert.throws(TypeError, function() { Date.prototype.toJSON.call(row); });
"# = some false := by kernel_rfl
theorem wrong_bare : checked r#"var borrow = Date.prototype.toJSON;
var x = Object.create(null);
assert.throws(Test262Error, function() { borrow.call(x); });
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateJSONAbrupt.Wrong.wrong_iso
#print axioms JsProof.Test262.DateJSONAbrupt.Wrong.wrong_bare

end JsProof.Test262.DateJSONAbrupt.Wrong
