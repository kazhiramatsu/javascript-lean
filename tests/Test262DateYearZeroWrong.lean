import Test262DateYearZero
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateYearZero.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateYearZero.lexAll s | none
  let c ← DateYearZero.parse ts
  return DateYearZero.check c

theorem zero_value : checked r#"const samples = ["-000000-01-02T03:04:05Z", "-000000-07-10T11:12", "-000000-02-29T23:01-02:30"];
for (const entry of samples) {
  assert.sameValue(+new Date(entry), 0, "invalid expanded year");
}
"# = some false := by kernel_rfl
theorem zero_parse : checked r#"const samples = ["-000000-01-02T03:04:05Z", "-000000-07-10T11:12", "-000000-02-29T23:01-02:30"];
for (const entry of samples) {
  assert.sameValue(Date.parse(entry), 0, "invalid expanded year");
}
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateYearZero.Wrong.zero_value
#print axioms JsProof.Test262.DateYearZero.Wrong.zero_parse

end JsProof.Test262.DateYearZero.Wrong
