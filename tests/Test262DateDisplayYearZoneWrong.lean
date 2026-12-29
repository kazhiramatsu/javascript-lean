import Test262DateDisplayYearZone
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateDisplayYearZone.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateDisplayYearZone.lexAll s | none
  let c ← DateDisplayYearZone.parse ts
  return DateDisplayYearZone.check c

theorem wrong_sign : checked r#"var early = (new Date("-000025-05-01T00:00Z")).toString();
assert.sameValue(early.split(" ")[3], "+0025", "year field");
"# = some false := by kernel_rfl
theorem wrong_padding : checked r#"var early = (new Date("-000025-05-01T00:00Z")).toString();
assert.sameValue(early.split(" ")[3], "-000025", "year field");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateDisplayYearZone.Wrong.wrong_sign
#print axioms JsProof.Test262.DateDisplayYearZone.Wrong.wrong_padding

end JsProof.Test262.DateDisplayYearZone.Wrong
