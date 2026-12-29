import Test262DateTimeClipValue
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateTimeClipValue.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateTimeClipValue.lexAll s | none
  let c ← DateTimeClipValue.parse ts
  return DateTimeClipValue.check c

theorem boundary : checked r#"var edge = new Date(864e13);
assert.sameValue(edge.valueOf(), 8640000000000000, "clipped edge");
var tooSmall = new Date(-8.64E+15 + -1);
assert.throws(RangeError,function(){ tooSmall.toISOString(); });
var rounded = new Date(-3.05e-1);
assert.sameValue(rounded.valueOf(), 0, "clipped rounded");
"# = some true := by kernel_rfl
theorem values : checked r#"var missing = new Date(Number.NaN);
assert.sameValue(missing.valueOf(), NaN, "clipped missing");
var enabled = new Date(true);
assert.sameValue(enabled.valueOf(), 1, "clipped enabled");
var disabled = new Date(false);
assert.sameValue(disabled.valueOf(), 0, "clipped disabled");
var farAway = new Date(-Infinity);
assert.sameValue(farAway.valueOf(), NaN, "clipped farAway");
"# = some true := by kernel_rfl
theorem carry : checked r#"var t = new Date(0.99999999999999999);
assert.sameValue(t.valueOf(), 1, "clipped t");
var other = new Date(-0);
assert.sameValue(other.valueOf(), 0, "clipped other");
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateTimeClipValue.Ordinary.boundary
#print axioms JsProof.Test262.DateTimeClipValue.Ordinary.values
#print axioms JsProof.Test262.DateTimeClipValue.Ordinary.carry

end JsProof.Test262.DateTimeClipValue.Ordinary
