import Test262DateReduced
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateReduced.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateReduced.lexAll s | return false
  return (DateReduced.parse ts).isSome

theorem excluded_loose : admitted r#"var agrees = false;
var targetStamp = "0027-01-01T00:00:00.000Z";
var instant = new Date("0027");
var actualStamp = instant.toISOString();
agrees = actualStamp == targetStamp;
assert(agrees, "default substitutions");
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var agrees = false;
var Date = "0027-01-01T00:00:00.000Z";
var instant = new Date("0027");
var actualStamp = instant.toISOString();
agrees = actualStamp === Date;
assert(agrees, "default substitutions");
"# = false := by kernel_rfl
theorem excluded_stale : admitted r#"var agrees = false;
var targetStamp = "0027-01-01T00:00:00.000Z";
var instant = new Date("0027");
var actualStamp = instant.toISOString();
agrees = targetStamp === targetStamp;
assert(agrees, "default substitutions");
"# = false := by kernel_rfl
theorem excluded_unit : admitted r#"const adjustment = new Date(0).getTimezoneOffset() * 600;
assert.sameValue(Date.parse("1970-01-01T00:00"), adjustment, "midnight");
assert.sameValue(Date.parse("1970-01-02"), 86400000);
"# = false := by kernel_rfl
theorem excluded_ignored : admitted r#"const adjustment = new Date(0).getTimezoneOffset() * 60000;
assert.sameValue(Date.parse("1970-01-01T00:00"), 0, "midnight");
assert.sameValue(Date.parse("1970-01-02"), 86400000);
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateReduced.Boundary.excluded_loose
#print axioms JsProof.Test262.DateReduced.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateReduced.Boundary.excluded_stale
#print axioms JsProof.Test262.DateReduced.Boundary.excluded_unit
#print axioms JsProof.Test262.DateReduced.Boundary.excluded_ignored

end JsProof.Test262.DateReduced.Boundary
