import Test262DatePatternZone
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DatePatternZone.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DatePatternZone.lexAll s | none
  let c ← DatePatternZone.parse ts
  return DatePatternZone.check c

theorem wrong_clock : checked r#"let clock = /^01:02:04 GMT\+0000( \(.+\))?$/;
let result = clock.exec(new Date("1971-02-03T01:02:03Z").toTimeString());
assert.notSameValue(null, result);
"# = some false := by kernel_rfl
theorem wrong_sign : checked r#"let re = /^(Thu|Fri) Jan 01 1970 00:00:00 GMT[-][0-9]{4}( \(.+\))?$/
let value = re.exec(new Date(0).toString());
assert.notSameValue(null, value);
value = re.exec(new Date("1970-01-01T00:00:00Z").toString());
assert.notSameValue(null, value);
"# = some false := by kernel_rfl
theorem wrong_result : checked r#"let clock = /^01:02:03 GMT\+0000( \(.+\))?$/;
let result = clock.exec(new Date("1971-02-03T01:02:03Z").toTimeString());
assert.sameValue(null, result);
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DatePatternZone.Wrong.wrong_clock
#print axioms JsProof.Test262.DatePatternZone.Wrong.wrong_sign
#print axioms JsProof.Test262.DatePatternZone.Wrong.wrong_result

end JsProof.Test262.DatePatternZone.Wrong
