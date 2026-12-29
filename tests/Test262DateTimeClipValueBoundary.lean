import Test262DateTimeClipValue
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateTimeClipValue.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateTimeClipValue.lexAll s | return false
  return (DateTimeClipValue.parse ts).isSome

theorem excluded_suffix : admitted r#"var t = new Date(1e2q);
assert.sameValue(t.valueOf(), 100, "clipped t");
"# = false := by kernel_rfl
theorem excluded_incomplete : admitted r#"var t = new Date(1.5e+);
assert.sameValue(t.valueOf(), 1, "clipped t");
"# = false := by kernel_rfl
theorem excluded_overwritten : admitted r#"var t = new Date(0);
assert.sameValue(t.valueOf(), 0, "clipped t");
var t = new Date(1);
assert.sameValue(t.valueOf(), 1, "clipped t");
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Number = new Date(0);
assert.sameValue(Number.valueOf(), 0, "clipped Number");
"# = false := by kernel_rfl
theorem excluded_increment : admitted r#"var t = new Date(1++1);
assert.sameValue(t.valueOf(), 2, "clipped t");
"# = false := by kernel_rfl
theorem excluded_wrong : admitted r#"var t = new Date(2);
assert.sameValue(other.valueOf(), 2, "clipped t");
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateTimeClipValue.Boundary.excluded_suffix
#print axioms JsProof.Test262.DateTimeClipValue.Boundary.excluded_incomplete
#print axioms JsProof.Test262.DateTimeClipValue.Boundary.excluded_overwritten
#print axioms JsProof.Test262.DateTimeClipValue.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateTimeClipValue.Boundary.excluded_increment
#print axioms JsProof.Test262.DateTimeClipValue.Boundary.excluded_wrong

end JsProof.Test262.DateTimeClipValue.Boundary
