import Test262DateParseLimit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateParseLimit.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateParseLimit.lexAll s | none
  let c ← DateParseLimit.parse ts
  return DateParseLimit.check c

theorem millisecond : checked r#"const beforeText = "1969-12-31T23:59:59.998Z";
const beforeDate = new Date(-1);
assert.sameValue(beforeDate.toISOString(), beforeText, "rendered");
assert.sameValue(Date.parse(beforeText), beforeDate.valueOf(), "parsed");
"# = some false := by kernel_rfl
theorem finite : checked r#"const oldDate = "-006400-08-09T16:00Z";
assert.sameValue(Date.parse(oldDate), NaN);
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateParseLimit.Wrong.millisecond
#print axioms JsProof.Test262.DateParseLimit.Wrong.finite

end JsProof.Test262.DateParseLimit.Wrong
