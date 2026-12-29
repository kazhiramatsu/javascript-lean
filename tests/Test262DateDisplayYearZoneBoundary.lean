import Test262DateDisplayYearZone
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateDisplayYearZone.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateDisplayYearZone.lexAll s | return false
  return (DateDisplayYearZone.parse ts).isSome

theorem excluded_group : admitted r#"var early = (new Date("-000025-05-01T00:00Z")).toDateString();
assert.sameValue(early.split(" ")[3], "-0025", "year field");
"# = false := by kernel_rfl
theorem excluded_space : admitted r#"var early = (new Date("-000025-05-01T00:00Z")).toString();
assert.sameValue(early.split("  ")[3], "-0025", "year field");
"# = false := by kernel_rfl
theorem excluded_clock : admitted r#"var early = (new Date("-000025-05-01T00:00Z")).toTimeString();
assert.sameValue(early.split(" ")[3], "-0025", "year field");
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Date = (new Date("-000025-05-01T00:00Z")).toString();
assert.sameValue(Date.split(" ")[3], "-0025", "year field");
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateDisplayYearZone.Boundary.excluded_group
#print axioms JsProof.Test262.DateDisplayYearZone.Boundary.excluded_space
#print axioms JsProof.Test262.DateDisplayYearZone.Boundary.excluded_clock
#print axioms JsProof.Test262.DateDisplayYearZone.Boundary.excluded_shadow

end JsProof.Test262.DateDisplayYearZone.Boundary
