import Test262DateReduced
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateReduced.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateReduced.lexAll s | none
  let c ← DateReduced.parse ts
  return DateReduced.check c

theorem day_offset : checked r#"const adjustment = new Date(0).getTimezoneOffset() * 60000;
assert.sameValue(Date.parse("1970-01-01T00:00"), adjustment, "midnight");
assert.sameValue(Date.parse("1970-01-02"), 0);
"# = some false := by kernel_rfl
theorem midnight : checked r#"const adjustment = new Date(0).getTimezoneOffset() * 60000;
assert.sameValue(Date.parse("1970-01-01T01:00"), adjustment, "midnight");
assert.sameValue(Date.parse("1970-01-02"), 86400000);
"# = some false := by kernel_rfl
theorem century : checked r#"var agrees = false;
var targetStamp = "1927-01-01T00:00:00.000Z";
var instant = new Date("0027");
var actualStamp = instant.toISOString();
agrees = actualStamp === targetStamp;
assert(agrees, "default substitutions");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateReduced.Wrong.day_offset
#print axioms JsProof.Test262.DateReduced.Wrong.midnight
#print axioms JsProof.Test262.DateReduced.Wrong.century

end JsProof.Test262.DateReduced.Wrong
