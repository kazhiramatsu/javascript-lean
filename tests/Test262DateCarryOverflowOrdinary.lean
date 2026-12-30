import Test262DateCarryOverflow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateCarryOverflow.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateCarryOverflow.lexAll s | none
  let c ← DateCarryOverflow.parse ts
  return DateCarryOverflow.check c

theorem signed_overflow : checked r#"assert.sameValue(Date.UTC(Number.MAX_VALUE,1.7e308),NaN);
assert.sameValue(new Date(-Number.MAX_VALUE,-Number.MAX_VALUE).getTime(),NaN);
var d = new Date(0);
d.setUTCFullYear(1.7e308,1.7e308);
assert.sameValue(d.getTime(),NaN);
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateCarryOverflow.Ordinary.signed_overflow

end JsProof.Test262.DateCarryOverflow.Ordinary
