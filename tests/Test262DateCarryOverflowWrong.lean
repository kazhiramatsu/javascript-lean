import Test262DateCarryOverflow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateCarryOverflow.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateCarryOverflow.lexAll s | none
  let c ← DateCarryOverflow.parse ts
  return DateCarryOverflow.check c

theorem wrong_utc : checked r#"assert.sameValue(Date.UTC(Number.MAX_VALUE,1.7e308),0);
assert.sameValue(new Date(-Number.MAX_VALUE,-Number.MAX_VALUE).getTime(),NaN);
var d = new Date(0);
d.setUTCFullYear(1.7e308,1.7e308);
assert.sameValue(d.getTime(),NaN);
"# = some false := by kernel_rfl
theorem wrong_direct : checked r#"assert.sameValue(Date.UTC(Number.MAX_VALUE,1.7e308),NaN);
assert.sameValue(new Date(-Number.MAX_VALUE,-Number.MAX_VALUE).getTime(),0);
var d = new Date(0);
d.setUTCFullYear(1.7e308,1.7e308);
assert.sameValue(d.getTime(),NaN);
"# = some false := by kernel_rfl
theorem wrong_final : checked r#"assert.sameValue(Date.UTC(Number.MAX_VALUE,1.7e308),NaN);
assert.sameValue(new Date(-Number.MAX_VALUE,-Number.MAX_VALUE).getTime(),NaN);
var d = new Date(0);
d.setUTCFullYear(1.7e308,1.7e308);
assert.sameValue(d.getTime(),0);
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateCarryOverflow.Wrong.wrong_utc
#print axioms JsProof.Test262.DateCarryOverflow.Wrong.wrong_direct
#print axioms JsProof.Test262.DateCarryOverflow.Wrong.wrong_final

end JsProof.Test262.DateCarryOverflow.Wrong
