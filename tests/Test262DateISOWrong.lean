import Test262DateISO
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateISO.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateISO.lexAll s | none
  let c ← DateISO.parse ts
  return DateISO.check c

theorem wrong_sign : checked r#"var instant = new Date(Date.UTC(1970, 0, 100000001, 0, 0, 0, -12));
assert.sameValue(instant.toISOString(), "-275760-09-12T23:59:59.988Z");
"# = some false := by kernel_rfl
theorem wrong_millis : checked r#"var instant = new Date(Date.UTC(1970, 0, -99999999, 0, 0, 0, 3));
assert.sameValue(instant.toISOString(), "-271821-04-20T00:00:00.002Z");
"# = some false := by kernel_rfl
theorem wrong_class : checked r#"var clipped = new Date(Date.UTC(1970, 0, 100000001, 0, 0, 0, 8));
assert.throws(TypeError, function() { clipped.toISOString(); });
"# = some false := by kernel_rfl
theorem wrong_tail : checked r#"var output = (new Date(-2)).toISOString();
assert.sameValue(output[output.length - 1], "z");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateISO.Wrong.wrong_sign
#print axioms JsProof.Test262.DateISO.Wrong.wrong_millis
#print axioms JsProof.Test262.DateISO.Wrong.wrong_class
#print axioms JsProof.Test262.DateISO.Wrong.wrong_tail

end JsProof.Test262.DateISO.Wrong
