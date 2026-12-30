import Test262DateYearZero
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateYearZero.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateYearZero.lexAll s | return false
  return (DateYearZero.parse ts).isSome

theorem excluded_allowed : admitted r#"const samples = ["+000000-01-02T03:04:05Z", "-000000-07-10T11:12", "-000000-02-29T23:01-02:30"];
for (const entry of samples) {
  assert.sameValue(Date.parse(entry), NaN, "invalid expanded year");
}
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"const samples = ["-000000-01-02T03:04:05Z", "-000000-07-10T11:12", "-000000-02-29T23:01-02:30"];
for (const Date of samples) {
  assert.sameValue(+new Date(Date), NaN, "invalid expanded year");
}
"# = false := by kernel_rfl
theorem excluded_month : admitted r#"const samples = ["-000000-00-02T03:04:05Z", "-000000-07-10T11:12", "-000000-02-29T23:01-02:30"];
for (const entry of samples) {
  assert.sameValue(+new Date(entry), NaN, "invalid expanded year");
}
"# = false := by kernel_rfl
theorem excluded_day : admitted r#"const samples = ["-000000-01-02T03:04:05Z", "-000000-07-10T11:12", "-000000-02-30T23:01-02:30"];
for (const entry of samples) {
  assert.sameValue(Date.parse(entry), NaN, "invalid expanded year");
}
"# = false := by kernel_rfl
theorem excluded_clock : admitted r#"const samples = ["-000000-01-02T03:04:05Z", "-000000-07-10T11:82", "-000000-02-29T23:01-02:30"];
for (const entry of samples) {
  assert.sameValue(Date.parse(entry), NaN, "invalid expanded year");
}
"# = false := by kernel_rfl
theorem excluded_offset : admitted r#"const samples = ["-000000-01-02T03:04:05Z", "-000000-07-10T11:12", "-000000-02-29T23:01-25:30"];
for (const entry of samples) {
  assert.sameValue(+new Date(entry), NaN, "invalid expanded year");
}
"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"const samples = ["-000000-01-02T03:04:05Z", "-000000-07-10T11:12", "-000000-02-29T23:01-02:30"];
for (const entry of samples) {
  assert.sameValue(new Date(entry), NaN, "invalid expanded year");
}
"# = false := by kernel_rfl
theorem excluded_eager : admitted r#"const samples = ["-000000-01-02T03:04:05Z", "-000000-07-10T11:12", "-000000-02-29T23:01-02:30"];
for (const entry of examples) {
  assert.sameValue(+new Date(entry), NaN, "invalid expanded year");
}
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateYearZero.Boundary.excluded_allowed
#print axioms JsProof.Test262.DateYearZero.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateYearZero.Boundary.excluded_month
#print axioms JsProof.Test262.DateYearZero.Boundary.excluded_day
#print axioms JsProof.Test262.DateYearZero.Boundary.excluded_clock
#print axioms JsProof.Test262.DateYearZero.Boundary.excluded_offset
#print axioms JsProof.Test262.DateYearZero.Boundary.excluded_missing
#print axioms JsProof.Test262.DateYearZero.Boundary.excluded_eager

end JsProof.Test262.DateYearZero.Boundary
