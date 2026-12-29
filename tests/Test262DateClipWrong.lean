import Test262DateClip
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateClip.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateClip.lexAll s | none
  let c ← DateClip.parse ts
  return DateClip.check c

theorem negative_zero : checked r#"var t = new Date(-0.9);
assert.sameValue(t.valueOf(), -0, "clipped t");
"# = some false := by kernel_rfl
theorem edge_range : checked r#"var t = new Date(8640000000000000);
assert.throws(RangeError,function(){ t.toISOString(); });
"# = some false := by kernel_rfl
theorem fraction : checked r#"var t = new Date(-8.99);
assert.sameValue(t.valueOf(), -9, "clipped t");
"# = some false := by kernel_rfl
theorem nan : checked r#"var t = new Date(Number.NaN);
assert.sameValue(t.valueOf(), Infinity, "clipped t");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateClip.Wrong.negative_zero
#print axioms JsProof.Test262.DateClip.Wrong.edge_range
#print axioms JsProof.Test262.DateClip.Wrong.fraction
#print axioms JsProof.Test262.DateClip.Wrong.nan

end JsProof.Test262.DateClip.Wrong
