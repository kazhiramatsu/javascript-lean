import Test262DateYearZero
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateYearZero.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateYearZero.lexAll s | none
  let c ← DateYearZero.parse ts
  return DateYearZero.check c

theorem direct : checked r#"const samples = ["-000000-01-02T03:04:05Z", "-000000-07-10T11:12", "-000000-02-29T23:01-02:30"];
for (const entry of samples) {
  assert.sameValue(Date.parse(entry), NaN, "invalid expanded year");
}
"# = some true := by kernel_rfl
theorem numeric : checked r#"const samples = ["-000000-01-02T03:04:05Z", "-000000-07-10T11:12", "-000000-02-29T23:01-02:30"];
for (const entry of samples) {
  assert.sameValue(+new Date(entry), NaN, "invalid expanded year");
}
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateYearZero.Ordinary.direct
#print axioms JsProof.Test262.DateYearZero.Ordinary.numeric

end JsProof.Test262.DateYearZero.Ordinary
