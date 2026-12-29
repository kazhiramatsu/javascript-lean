import Test262DatePatternZone
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DatePatternZone.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DatePatternZone.lexAll s | return false
  return (DatePatternZone.parse ts).isSome

theorem excluded_change : admitted r#"let re = /^(Thu|Fri) Jan 01 1970 00:00:00 GMT[+-][0-9]{4}( \(.+\))?$/
let value = re.exec(new Date(0).toUTCString());
assert.notSameValue(null, value);
value = re.exec(new Date("1970-01-01T00:00:00Z").toString());
assert.notSameValue(null, value);
"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"let re = /^(Thu|Fri) Jan 01 1970 00:00:00 GMT[+-][0-9]{4}( \(.+\))?$/
const value = re.exec(new Date(0).toString());
assert.notSameValue(null, value);
value = re.exec(new Date("1970-01-01T00:00:00Z").toString());
assert.notSameValue(null, value);
"# = false := by kernel_rfl
theorem excluded_asi : admitted r#"let re = /^(Thu|Fri) Jan 01 1970 00:00:00 GMT[+-][0-9]{4}( \(.+\))?$/ let value = re.exec(new Date(0).toString());
assert.notSameValue(null, value);
value = re.exec(new Date("1970-01-01T00:00:00Z").toString());
assert.notSameValue(null, value);
"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"let clock = /^01:02:03 GMT\+0000( \(.+\))?$/;
let clock = clock.exec(new Date("1971-02-03T01:02:03Z").toTimeString());
assert.notSameValue(null, clock);
"# = false := by kernel_rfl
theorem excluded_global : admitted r#"let re = /^(Thu|Fri) Jan 01 1970 00:00:00 GMT[+-][0-9]{4}( \(.+\))?$/g
let value = re.exec(new Date(0).toString());
assert.notSameValue(null, value);
value = re.exec(new Date("1970-01-01T00:00:00Z").toString());
assert.notSameValue(null, value);
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DatePatternZone.Boundary.excluded_change
#print axioms JsProof.Test262.DatePatternZone.Boundary.excluded_missing
#print axioms JsProof.Test262.DatePatternZone.Boundary.excluded_asi
#print axioms JsProof.Test262.DatePatternZone.Boundary.excluded_alias
#print axioms JsProof.Test262.DatePatternZone.Boundary.excluded_global

end JsProof.Test262.DatePatternZone.Boundary
