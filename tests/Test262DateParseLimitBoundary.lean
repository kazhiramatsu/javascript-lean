import Test262DateParseLimit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateParseLimit.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateParseLimit.lexAll s | return false
  return (DateParseLimit.parse ts).isSome

theorem excluded_binding : admitted r#"const beforeText = "1969-12-31T23:59:59.999Z";
const beforeDate = new Date(-1);
assert.sameValue(beforeDate.toISOString(), beforeText, "rendered");
assert.sameValue(Date.parse(unknownText), beforeDate.valueOf(), "parsed");
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"const Date = "1969-12-31T23:59:59.999Z";
const beforeDate = new Date(-1);
assert.sameValue(beforeDate.toISOString(), Date, "rendered");
assert.sameValue(Date.parse(Date), beforeDate.valueOf(), "parsed");
"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"const beforeText = "1969-12-31T23:59:59.999Z";
const beforeDate = new Date(-1);
assert.sameValue(beforeDate.toISOString(), beforeText, "rendered");
assert.sameValue(Date.parse(beforeText), beforeDate.valueOf(), "parsed");
const beforeText = "1969-12-31T23:59:59.999Z";
const beforeDate = new Date(-1);
assert.sameValue(beforeDate.toISOString(), beforeText, "rendered");
assert.sameValue(Date.parse(beforeText), beforeDate.valueOf(), "parsed");
"# = false := by kernel_rfl
theorem excluded_other : admitted r#"const beforeText = "1969-12-31T23:59:59.999Z";
const beforeDate = new Date(-1);
assert.sameValue(beforeDate.toISOString(), beforeText, "rendered");
assert.sameValue(Date.parse(beforeText), beforeDate.getTime(), "parsed");
"# = false := by kernel_rfl
theorem excluded_reverse : admitted r#"const farFuture = "+275761-03-12T12:30Z";
const farPast = "-272100-06-18T20:45Z";
assert.sameValue(Date.parse(farFuture), NaN, "later");
assert.sameValue(Date.parse(farFuture), NaN, "earlier");
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateParseLimit.Boundary.excluded_binding
#print axioms JsProof.Test262.DateParseLimit.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateParseLimit.Boundary.excluded_duplicate
#print axioms JsProof.Test262.DateParseLimit.Boundary.excluded_other
#print axioms JsProof.Test262.DateParseLimit.Boundary.excluded_reverse

end JsProof.Test262.DateParseLimit.Boundary
