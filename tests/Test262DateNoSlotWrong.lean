import Test262DateNoSlot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateNoSlot.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateNoSlot.lexAll s | none
  let c ← DateNoSlot.parse ts
  return DateNoSlot.check c

theorem wrong_range : checked r#"var stamp = new String("not a date");
assert.throws(RangeError, function(){ Date.prototype.getTime.call(stamp); });
assert.throws(TypeError, function(){ Date.prototype.toISOString.call(stamp); });
"# = some false := by kernel_rfl
theorem wrong_direct : checked r#"assert.throws(RangeError, function(){ Date.prototype.setFullYear(2020); });
assert.throws(TypeError, function(){ Date.prototype.getTime(); });
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateNoSlot.Wrong.wrong_range
#print axioms JsProof.Test262.DateNoSlot.Wrong.wrong_direct

end JsProof.Test262.DateNoSlot.Wrong
