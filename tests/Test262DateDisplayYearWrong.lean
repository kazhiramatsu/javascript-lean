import Test262DateDisplayYear
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateDisplayYear.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateDisplayYear.lexAll s | none
  let c ← DateDisplayYear.parse ts
  return DateDisplayYear.check c

theorem year_padding : checked r#"var early = (new Date("-000025-05-01T00:00Z")).toDateString();
assert.sameValue(early.split(" ")[3], "-25", "year field");
"# = some false := by kernel_rfl
theorem sign : checked r#"var early = (new Date("-000025-05-01T00:00Z")).toDateString();
assert.sameValue(early.split(" ")[3], "0025", "year field");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateDisplayYear.Wrong.year_padding
#print axioms JsProof.Test262.DateDisplayYear.Wrong.sign

end JsProof.Test262.DateDisplayYear.Wrong
