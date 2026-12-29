import Test262DatePattern
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DatePattern.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DatePattern.lexAll s | return false
  return (DatePattern.parse ts).isSome

theorem excluded_asi : admitted r#"let pat = /^(Thu|Sun|Sat) Jan [0-9]{2} [0-9]{4}$/ let answer = pat.exec(new Date(0).toDateString());
assert.notSameValue(null, answer);
// The matcher is reused.
answer = pat.exec(new Date("2012-01-01T00:00:00Z").toDateString());
assert.notSameValue(null, answer);
"# = false := by kernel_rfl
theorem excluded_stateful : admitted r#"let pat = /^(Thu|Sun|Sat) Jan [0-9]{2} [0-9]{4}$/g
let answer = pat.exec(new Date(0).toDateString());
assert.notSameValue(null, answer);
// The matcher is reused.
answer = pat.exec(new Date("2012-01-01T00:00:00Z").toDateString());
assert.notSameValue(null, answer);
"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"let pat = /^(Thu|Sun|Sat) Jan [0-9]{2} [0-9]{4}$/
let pat = pat.exec(new Date(0).toDateString());
assert.notSameValue(null, pat);
// The matcher is reused.
pat = pat.exec(new Date("2012-01-01T00:00:00Z").toDateString());
assert.notSameValue(null, pat);
"# = false := by kernel_rfl
theorem excluded_method : admitted r#"let pat = /^(Thu|Sun|Sat) Jan [0-9]{2} [0-9]{4}$/
let answer = pat.test(new Date(0).toDateString());
assert.notSameValue(null, answer);
// The matcher is reused.
answer = pat.exec(new Date("2012-01-01T00:00:00Z").toDateString());
assert.notSameValue(null, answer);
"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"let form = /^Thu, 01 Jan 1970 [0-9]{2}:00:00 GMT$/;
let outcome = Date.exec(new Date(0).toUTCString());
assert.notSameValue(null, outcome);
assert.sameValue("Thu, 01 Jan 1970 00:00:00 GMT", new Date(0).toUTCString());
"# = false := by kernel_rfl
theorem excluded_zone : admitted r#"let form = /^Thu, 01 Jan 1970 [0-9]{2}:00:00 GMT$/;
let outcome = form.exec(new Date(0).toString());
assert.notSameValue(null, outcome);
assert.sameValue("Thu, 01 Jan 1970 00:00:00 GMT", new Date(0).toUTCString());
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DatePattern.Boundary.excluded_asi
#print axioms JsProof.Test262.DatePattern.Boundary.excluded_stateful
#print axioms JsProof.Test262.DatePattern.Boundary.excluded_alias
#print axioms JsProof.Test262.DatePattern.Boundary.excluded_method
#print axioms JsProof.Test262.DatePattern.Boundary.excluded_unknown
#print axioms JsProof.Test262.DatePattern.Boundary.excluded_zone

end JsProof.Test262.DatePattern.Boundary
