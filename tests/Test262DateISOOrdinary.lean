import Test262DateISO
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateISO.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateISO.lexAll s | none
  let c ← DateISO.parse ts
  return DateISO.check c

theorem upper : checked r#"var instant = new Date(Date.UTC(1970, 0, 100000001, 0, 0, 0, -12));
assert.sameValue(instant.toISOString(), "+275760-09-12T23:59:59.988Z");
"# = some true := by kernel_rfl
theorem lower : checked r#"var instant = new Date(Date.UTC(1970, 0, -99999999, 0, 0, 0, 3));
assert.sameValue(instant.toISOString(), "-271821-04-20T00:00:00.003Z");
"# = some true := by kernel_rfl
theorem tail : checked r#"var output = (new Date(-2)).toISOString();
assert.sameValue(output[output.length - 1], "Z");
"# = some true := by kernel_rfl
theorem over_limit : checked r#"var clipped = new Date(Date.UTC(1970, 0, 100000001, 0, 0, 0, 8));
assert.throws(RangeError, function() { clipped.toISOString(); });
"# = some true := by kernel_rfl
theorem invalid_component : checked r#"var impossible = new Date(2000, 1, Infinity);
assert.throws(RangeError, function() { impossible.toISOString(); });
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateISO.Ordinary.upper
#print axioms JsProof.Test262.DateISO.Ordinary.lower
#print axioms JsProof.Test262.DateISO.Ordinary.tail
#print axioms JsProof.Test262.DateISO.Ordinary.over_limit
#print axioms JsProof.Test262.DateISO.Ordinary.invalid_component

end JsProof.Test262.DateISO.Ordinary
