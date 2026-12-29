import Test262DateNoSlot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateNoSlot.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateNoSlot.lexAll s | none
  let c ← DateNoSlot.parse ts
  return DateNoSlot.check c

theorem mixed : checked r#"assert.throws(TypeError, () => Date.prototype.toString());
assert.throws(TypeError, () => Date.prototype.toISOString.call(1555013011701));
assert.throws(TypeError, () => Date.prototype.toString.call({}));
assert.throws(TypeError, () => Date.prototype.toISOString.call([]));
assert.throws(TypeError, () => Date.prototype.toString.call("stamp"));
assert.throws(TypeError, () => Date.prototype.setFullYear.call(null, 2041));
"# = some true := by kernel_rfl
theorem boxed : checked r#"var stamp = new String("not a date");
assert.throws(TypeError, function(){ Date.prototype.getTime.call(stamp); });
assert.throws(TypeError, function(){ Date.prototype.toISOString.call(stamp); });
"# = some true := by kernel_rfl
theorem direct : checked r#"assert.throws(TypeError, function(){ Date.prototype.setFullYear(2020); });
assert.throws(TypeError, function(){ Date.prototype.getTime(); });
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateNoSlot.Ordinary.mixed
#print axioms JsProof.Test262.DateNoSlot.Ordinary.boxed
#print axioms JsProof.Test262.DateNoSlot.Ordinary.direct

end JsProof.Test262.DateNoSlot.Ordinary
