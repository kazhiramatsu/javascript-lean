import Test262DateDisplayYear
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateDisplayYear.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateDisplayYear.lexAll s | return false
  return (DateDisplayYear.parse ts).isSome

theorem excluded_group : admitted r#"var early = (new Date("-000025-05-01T00:00Z")).toString();
assert.sameValue(early.split(" ")[3], "-0025", "year field");
"# = false := by kernel_rfl
theorem excluded_space : admitted r#"var early = (new Date("-000025-05-01T00:00Z")).toDateString();
assert.sameValue(early.split("  ")[3], "-0025", "year field");
"# = false := by kernel_rfl
theorem excluded_index : admitted r#"var early = (new Date("-000025-05-01T00:00Z")).toDateString();
assert.sameValue(early.split(" ")[4], "-0025", "year field");
"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"var early = (new Date("-000025-05-01T00:00Z")).toDateString();
assert.sameValue(absent.split(" ")[3], "-0025", "year field");
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Date = (new Date("-000025-05-01T00:00Z")).toDateString();
assert.sameValue(Date.split(" ")[3], "-0025", "year field");
"# = false := by kernel_rfl
theorem excluded_late : admitted r#"var early = (new Date("-000025-05-01T00:00Z")).toDateString();
assert.sameValue(early.split(" ")[3], "-0025", "year field");
var after = {};
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateDisplayYear.Boundary.excluded_group
#print axioms JsProof.Test262.DateDisplayYear.Boundary.excluded_space
#print axioms JsProof.Test262.DateDisplayYear.Boundary.excluded_index
#print axioms JsProof.Test262.DateDisplayYear.Boundary.excluded_unknown
#print axioms JsProof.Test262.DateDisplayYear.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateDisplayYear.Boundary.excluded_late

end JsProof.Test262.DateDisplayYear.Boundary
