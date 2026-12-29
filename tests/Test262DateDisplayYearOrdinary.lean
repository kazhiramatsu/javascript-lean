import Test262DateDisplayYear
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateDisplayYear.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateDisplayYear.lexAll s | none
  let c ← DateDisplayYear.parse ts
  return DateDisplayYear.check c

theorem eras : checked r#"var early = (new Date("-000025-05-01T00:00Z")).toDateString();
var future = (new Date("+010010-11-25T08:15Z")).toDateString();
var nowish = (new Date("1789-07-14T12:00:00.000Z")).toDateString();
var old = (new Date("-053217-07-02T02:14Z")).toDateString();
assert.sameValue(early.split(" ")[3], "-0025", "year field");
assert.sameValue(future.split(" ")[3], "10010", "year field");
assert.sameValue(nowish.split(" ")[3], "1789", "year field");
assert.sameValue(old.split(" ")[3], "-53217", "year field");
"# = some true := by kernel_rfl
theorem universal : checked r#"var early = (new Date("-000025-05-01T00:00Z")).toUTCString();
var future = (new Date("+010010-11-25T08:15Z")).toUTCString();
assert.sameValue(early.split(" ")[3], "-0025", "year field");
assert.sameValue(future.split(" ")[3], "10010", "year field");
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateDisplayYear.Ordinary.eras
#print axioms JsProof.Test262.DateDisplayYear.Ordinary.universal

end JsProof.Test262.DateDisplayYear.Ordinary
