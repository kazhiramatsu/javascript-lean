import Test262DateInstantConstructor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInstantConstructor.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateInstantConstructor.lexAll s | none
  let c ← DateInstantConstructor.parse ts
  return DateInstantConstructor.check c

theorem positive_time : checked r#"assert.sameValue(isConstructor(Date.prototype.toTemporalInstant), false);
var tick = new Date(243);
assert.throws(TypeError, function () { new tick.toTemporalInstant(); }, "not a constructor");
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateInstantConstructor.Ordinary.positive_time

end JsProof.Test262.DateInstantConstructor.Ordinary
