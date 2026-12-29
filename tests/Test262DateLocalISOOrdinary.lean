import Test262DateLocalISO
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateLocalISO.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateLocalISO.lexAll s | none
  let c ← DateLocalISO.parse ts
  return DateLocalISO.check c

theorem leap : checked r#"var origin = new Date(2024, 2, 0, 7, 1, 2, 30);
var changed = new Date(origin.getTime() - origin.getTimezoneOffset() * 60000);
assert.sameValue(changed.toISOString(), "2024-02-29T07:01:02.030Z");
"# = some true := by kernel_rfl
theorem carry : checked r#"var origin = new Date(99, 12);
var changed = new Date(origin.getTime() - origin.getTimezoneOffset() * 60000);
assert.sameValue(changed.toISOString(), "2000-01-01T00:00:00.000Z");
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateLocalISO.Ordinary.leap
#print axioms JsProof.Test262.DateLocalISO.Ordinary.carry

end JsProof.Test262.DateLocalISO.Ordinary
