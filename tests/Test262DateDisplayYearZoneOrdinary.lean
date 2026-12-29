import Test262DateDisplayYearZone
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateDisplayYearZone.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateDisplayYearZone.lexAll s | none
  let c ← DateDisplayYearZone.parse ts
  return DateDisplayYearZone.check c

theorem tz_year : checked r#"var early = (new Date("-000025-05-01T00:00Z")).toString();
var future = (new Date("+010010-11-25T08:15Z")).toString();
assert.sameValue(early.split(" ")[3], "-0025", "year field");
assert.sameValue(future.split(" ")[3], "10010", "year field");
"# = some true := by kernel_rfl
theorem positive : checked r#"var nowish = (new Date("1789-07-14T12:00:00.000Z")).toString();
assert.sameValue(nowish.split(" ")[3], "1789", "year field");
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateDisplayYearZone.Ordinary.tz_year
#print axioms JsProof.Test262.DateDisplayYearZone.Ordinary.positive

end JsProof.Test262.DateDisplayYearZone.Ordinary
