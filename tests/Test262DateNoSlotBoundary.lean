import Test262DateNoSlot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateNoSlot.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateNoSlot.lexAll s | return false
  return (DateNoSlot.parse ts).isSome

theorem excluded_jump : admitted r#"assert.throws(TypeError, ()
=> Date.prototype.toString());
assert.throws(TypeError, () => Date.prototype.toISOString.call(1555013011701));
assert.throws(TypeError, () => Date.prototype.toString.call({}));
assert.throws(TypeError, () => Date.prototype.toISOString.call([]));
assert.throws(TypeError, () => Date.prototype.toString.call("stamp"));
assert.throws(TypeError, () => Date.prototype.setFullYear.call(null, 2041));
"# = false := by kernel_rfl
theorem excluded_brand : admitted r#"assert.throws(TypeError, () => Date.prototype.toString());
assert.throws(TypeError, () => Date.prototype.toISOString.call(1555013011701));
assert.throws(TypeError, () => Date.prototype.toString.call(new Date(0)));
assert.throws(TypeError, () => Date.prototype.toISOString.call([]));
assert.throws(TypeError, () => Date.prototype.toString.call("stamp"));
assert.throws(TypeError, () => Date.prototype.setFullYear.call(null, 2041));
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Date = new String("not a date");
assert.throws(TypeError, function(){ Date.prototype.getTime.call(Date); });
assert.throws(TypeError, function(){ Date.prototype.toISOString.call(Date); });
"# = false := by kernel_rfl
theorem excluded_unbound : admitted r#"var stamp = new String("not a date");
assert.throws(TypeError, function(){ Date.prototype.getTime.call(unknown); });
assert.throws(TypeError, function(){ Date.prototype.toISOString.call(stamp); });
"# = false := by kernel_rfl
theorem excluded_other : admitted r#"assert.throws(TypeError, function(){ Date.prototype.setFullYear(2020); });
assert.throws(TypeError, function(){ Date.prototype.getYear(); });
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateNoSlot.Boundary.excluded_jump
#print axioms JsProof.Test262.DateNoSlot.Boundary.excluded_brand
#print axioms JsProof.Test262.DateNoSlot.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateNoSlot.Boundary.excluded_unbound
#print axioms JsProof.Test262.DateNoSlot.Boundary.excluded_other

end JsProof.Test262.DateNoSlot.Boundary
