import Test262DateRoundTrip
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateRoundTrip.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateRoundTrip.lexAll s | return false
  return (DateRoundTrip.parse ts).isSome

theorem excluded_other : admitted r#"const stamp = new Date(1);
assert.sameValue(stamp.valueOf(), Date.parse(stamp.toISOString()), "UTC origin");
assert.sameValue(stamp.valueOf(), Date.parse(stamp.toString()), "UTC origin");
assert.sameValue(stamp.valueOf(), Date.parse(stamp.toUTCString()), "UTC origin");
"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"const stamp = new Date(0);
assert.sameValue(stamp.valueOf(), Date.parse(stamp.toISOString()), "UTC origin");
assert.sameValue(stamp.valueOf(), Date.parse(other.toString()), "UTC origin");
assert.sameValue(stamp.valueOf(), Date.parse(stamp.toUTCString()), "UTC origin");
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"const Date = new Date(0);
assert.sameValue(Date.valueOf(), Date.parse(Date.toISOString()), "UTC origin");
assert.sameValue(Date.valueOf(), Date.parse(Date.toString()), "UTC origin");
assert.sameValue(Date.valueOf(), Date.parse(Date.toUTCString()), "UTC origin");
"# = false := by kernel_rfl
theorem excluded_locale : admitted r#"const stamp = new Date(0);
assert.sameValue(stamp.valueOf(), Date.parse(stamp.toISOString()), "UTC origin");
assert.sameValue(stamp.valueOf(), Date.parse(stamp.toLocaleString()), "UTC origin");
assert.sameValue(stamp.valueOf(), Date.parse(stamp.toUTCString()), "UTC origin");
"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"const stamp = new Date(0);
assert.sameValue(stamp.valueOf(), Date.parse(stamp.toISOString()), "UTC origin");
assert.sameValue(stamp.valueOf(), Date.parse(stamp), "UTC origin");
assert.sameValue(stamp.valueOf(), Date.parse(stamp.toUTCString()), "UTC origin");
"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"const stamp = new Date(0);
assert.sameValue(stamp.valueOf(), Date.parse(stamp.toISOString()), "UTC origin");
assert.sameValue(stamp.valueOf(), Date.parse(stamp.toString()), "UTC origin");
assert.sameValue(stamp.valueOf(), Date.parse(stamp.toUTCString()), "UTC origin");
stamp = new Date(0);
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateRoundTrip.Boundary.excluded_other
#print axioms JsProof.Test262.DateRoundTrip.Boundary.excluded_alias
#print axioms JsProof.Test262.DateRoundTrip.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateRoundTrip.Boundary.excluded_locale
#print axioms JsProof.Test262.DateRoundTrip.Boundary.excluded_missing
#print axioms JsProof.Test262.DateRoundTrip.Boundary.excluded_extra

end JsProof.Test262.DateRoundTrip.Boundary
