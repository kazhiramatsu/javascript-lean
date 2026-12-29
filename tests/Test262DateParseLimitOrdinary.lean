import Test262DateParseLimit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateParseLimit.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateParseLimit.lexAll s | none
  let c ← DateParseLimit.parse ts
  return DateParseLimit.check c

theorem two_sides : checked r#"const beforeText = "1969-12-31T23:59:59.999Z";
const beforeDate = new Date(-1);
assert.sameValue(beforeDate.toISOString(), beforeText, "rendered");
assert.sameValue(Date.parse(beforeText), beforeDate.valueOf(), "parsed");
const leapText = "2000-02-29T00:00:00.000Z";
const leapDate = new Date(951782400000);
assert.sameValue(leapDate.toISOString(), leapText, "rendered");
assert.sameValue(Date.parse(leapText), leapDate.valueOf(), "parsed");
const farFuture = "+275761-03-12T12:30Z";
const farPast = "-272100-06-18T20:45Z";
assert.sameValue(Date.parse(farFuture), NaN, "later");
assert.sameValue(Date.parse(farPast), NaN, "earlier");
"# = some true := by kernel_rfl
theorem leap : checked r#"const leapText = "2000-02-29T00:00:00.000Z";
const leapDate = new Date(951782400000);
assert.sameValue(leapDate.toISOString(), leapText, "rendered");
assert.sameValue(Date.parse(leapText), leapDate.valueOf(), "parsed");
"# = some true := by kernel_rfl
theorem outside : checked r#"const farFuture = "+275761-03-12T12:30Z";
const farPast = "-272100-06-18T20:45Z";
assert.sameValue(Date.parse(farFuture), NaN, "later");
assert.sameValue(Date.parse(farPast), NaN, "earlier");
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateParseLimit.Ordinary.two_sides
#print axioms JsProof.Test262.DateParseLimit.Ordinary.leap
#print axioms JsProof.Test262.DateParseLimit.Ordinary.outside

end JsProof.Test262.DateParseLimit.Ordinary
