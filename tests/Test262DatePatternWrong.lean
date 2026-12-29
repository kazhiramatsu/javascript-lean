import Test262DatePattern
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DatePattern.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DatePattern.lexAll s | none
  let c ← DatePattern.parse ts
  return DatePattern.check c

theorem weekday : checked r#"let pat = /^(Thu|Sat) Jan [0-9]{2} [0-9]{4}$/
let answer = pat.exec(new Date(0).toDateString());
assert.notSameValue(null, answer);
// The matcher is reused.
answer = pat.exec(new Date("2012-01-01T00:00:00Z").toDateString());
assert.notSameValue(null, answer);
"# = some false := by kernel_rfl
theorem exact : checked r#"let form = /^Thu, 01 Jan 1970 [0-9]{2}:00:00 GMT$/;
let outcome = form.exec(new Date(0).toUTCString());
assert.notSameValue(null, outcome);
assert.sameValue("Thu, 01 Jan 1970 00:01:00 GMT", new Date(0).toUTCString());
"# = some false := by kernel_rfl
theorem wrong_null : checked r#"let pat = /^(Thu|Sun|Sat) Jan [0-9]{2} [0-9]{4}$/
let answer = pat.exec(new Date(0).toDateString());
assert.sameValue(null, answer);
// The matcher is reused.
answer = pat.exec(new Date("2012-01-01T00:00:00Z").toDateString());
assert.notSameValue(null, answer);
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DatePattern.Wrong.weekday
#print axioms JsProof.Test262.DatePattern.Wrong.exact
#print axioms JsProof.Test262.DatePattern.Wrong.wrong_null

end JsProof.Test262.DatePattern.Wrong
