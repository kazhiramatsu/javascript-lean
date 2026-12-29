import Test262DateRoundTrip
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateRoundTrip.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateRoundTrip.lexAll s | none
  let c ← DateRoundTrip.parse ts
  return DateRoundTrip.check c

theorem formats : checked r#"const stamp = new Date(0);
assert.sameValue(stamp.valueOf(), Date.parse(stamp.toISOString()), "UTC origin");
assert.sameValue(stamp.valueOf(), Date.parse(stamp.toString()), "UTC origin");
assert.sameValue(stamp.valueOf(), Date.parse(stamp.toUTCString()), "UTC origin");
"# = some true := by kernel_rfl
theorem iso : checked r#"const stamp = new Date(0);
assert.sameValue(stamp.valueOf(), Date.parse(stamp.toISOString()), "UTC origin");
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateRoundTrip.Ordinary.formats
#print axioms JsProof.Test262.DateRoundTrip.Ordinary.iso

end JsProof.Test262.DateRoundTrip.Ordinary
