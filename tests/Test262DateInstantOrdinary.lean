import Test262DateInstant
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInstant.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateInstant.lexAll s | none
  let c ← DateInstant.parse ts
  return DateInstant.check c

theorem endpoints : checked r#"assert.sameValue(new Date(-8.64e15).toTemporalInstant().epochNanoseconds, -8_640_000_000_000_000_000_000n, "epoch");
assert.sameValue(new Date(8_640_000_000_000_000).toTemporalInstant().epochNanoseconds, 8640000000000000000000n, "epoch");
assert.sameValue(new Date(1_004).toTemporalInstant().epochNanoseconds, 1_004_000_000n, "epoch");
"# = some true := by kernel_rfl
theorem nan : checked r#"var clock = new Date(NaN);
assert.throws(RangeError, function(){clock.toTemporalInstant();}, "invalid");
"# = some true := by kernel_rfl
theorem clip : checked r#"var clock = new Date(8_640_000_000_000_001);
assert.throws(RangeError, function(){clock.toTemporalInstant();}, "invalid");
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateInstant.Ordinary.endpoints
#print axioms JsProof.Test262.DateInstant.Ordinary.nan
#print axioms JsProof.Test262.DateInstant.Ordinary.clip

end JsProof.Test262.DateInstant.Ordinary
