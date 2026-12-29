import Test262DateISO
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateISO.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateISO.lexAll s | return false
  return (DateISO.parse ts).isSome

theorem excluded_offset : admitted r#"var output = (new Date(-2)).toISOString();
assert.sameValue(output[output.length - 2], "Z");
"# = false := by kernel_rfl
theorem excluded_renamed : admitted r#"var instant = new Date(Date.UTC(1970, 0, 100000001, 0, 0, 0, -12));
assert.sameValue(stamp.toISOString(), "+275760-09-12T23:59:59.988Z");
"# = false := by kernel_rfl
theorem excluded_local : admitted r#"var instant = new Date(other.UTC(1970, 0, 100000001, 0, 0, 0, -12));
assert.sameValue(instant.toISOString(), "+275760-09-12T23:59:59.988Z");
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Date = new Date(2000, 1, Infinity);
assert.throws(RangeError, function() { Date.toISOString(); });
"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var impossible = new Date(2000, 1, Infinity);
assert.throws(RangeError, function() { impossible.toISOString(); });
impossible.getTime();"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateISO.Boundary.excluded_offset
#print axioms JsProof.Test262.DateISO.Boundary.excluded_renamed
#print axioms JsProof.Test262.DateISO.Boundary.excluded_local
#print axioms JsProof.Test262.DateISO.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateISO.Boundary.excluded_trailing

end JsProof.Test262.DateISO.Boundary
