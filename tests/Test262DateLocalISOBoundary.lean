import Test262DateLocalISO
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateLocalISO.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateLocalISO.lexAll s | return false
  return (DateLocalISO.parse ts).isSome

theorem excluded_same : admitted r#"var origin = new Date(2024, 2, 0, 7, 1, 2, 30);
var origin = new Date(origin.getTime() - origin.getTimezoneOffset() * 60000);
assert.sameValue(origin.toISOString(), "2024-02-29T07:01:02.030Z");
"# = false := by kernel_rfl
theorem excluded_wrong : admitted r#"var origin = new Date(2024, 2, 0, 7, 1, 2, 30);
var changed = new Date(origin.getTime() - elsewhere.getTimezoneOffset() * 60000);
assert.sameValue(changed.toISOString(), "2024-02-29T07:01:02.030Z");
"# = false := by kernel_rfl
theorem excluded_units : admitted r#"var origin = new Date(2024, 2, 0, 7, 1, 2, 30);
var changed = new Date(origin.getTime() - origin.getTimezoneOffset() * 3600);
assert.sameValue(changed.toISOString(), "2024-02-29T07:01:02.030Z");
"# = false := by kernel_rfl
theorem excluded_unused : admitted r#"var origin = new Date(2024, 2, 0, 7, 1, 2, 30);
var changed = new Date(origin.getTime() - origin.getTimezoneOffset() * 60000);
assert.sameValue(origin.toISOString(), "2024-02-29T07:01:02.030Z");
"# = false := by kernel_rfl
theorem excluded_sign : admitted r#"var origin = new Date(2024, 2, 0, 7, 1, 2, 30);
var changed = new Date(origin.getTime() + origin.getTimezoneOffset() * 60000);
assert.sameValue(changed.toISOString(), "2024-02-29T07:01:02.030Z");
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Date = new Date(2024, 2, 0, 7, 1, 2, 30);
var changed = new Date(Date.getTime() - Date.getTimezoneOffset() * 60000);
assert.sameValue(changed.toISOString(), "2024-02-29T07:01:02.030Z");
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateLocalISO.Boundary.excluded_same
#print axioms JsProof.Test262.DateLocalISO.Boundary.excluded_wrong
#print axioms JsProof.Test262.DateLocalISO.Boundary.excluded_units
#print axioms JsProof.Test262.DateLocalISO.Boundary.excluded_unused
#print axioms JsProof.Test262.DateLocalISO.Boundary.excluded_sign
#print axioms JsProof.Test262.DateLocalISO.Boundary.excluded_shadow

end JsProof.Test262.DateLocalISO.Boundary
