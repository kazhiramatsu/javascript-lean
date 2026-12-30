import Test262DateCarryOverflow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateCarryOverflow.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateCarryOverflow.lexAll s | return false
  return (DateCarryOverflow.parse ts).isSome

theorem excluded_bad_receiver : admitted r#"assert.sameValue(Date.UTC(Number.MAX_VALUE,1.7e308),NaN);
assert.sameValue(new Date(-Number.MAX_VALUE,-Number.MAX_VALUE).getTime(),NaN);
var d = new Date(0);
d.setUTCFullYear(1.7e308,1.7e308);
assert.sameValue(this.getTime(),NaN);
"# = false := by kernel_rfl
theorem excluded_wrong_method : admitted r#"assert.sameValue(Date.UTC(Number.MAX_VALUE,1.7e308),NaN);
assert.sameValue(new Date(-Number.MAX_VALUE,-Number.MAX_VALUE).getTime(),NaN);
var d = new Date(0);
d.setMonth(1.7e308,1.7e308);
assert.sameValue(d.getTime(),NaN);
"# = false := by kernel_rfl
theorem excluded_init : admitted r#"assert.sameValue(Date.UTC(Number.MAX_VALUE,1.7e308),NaN);
assert.sameValue(new Date(-Number.MAX_VALUE,-Number.MAX_VALUE).getTime(),NaN);
var d = new Date(1);
d.setUTCFullYear(1.7e308,1.7e308);
assert.sameValue(d.getTime(),NaN);
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"assert.sameValue(Date.UTC(Number.MAX_VALUE,1.7e308),NaN);
assert.sameValue(new Date(-Number.MAX_VALUE,-Number.MAX_VALUE).getTime(),NaN);
var Number = new Date(0);
d.setUTCFullYear(1.7e308,1.7e308);
assert.sameValue(d.getTime(),NaN);
"# = false := by kernel_rfl
theorem excluded_wrong_property : admitted r#"assert.sameValue(Date.UTC(Number.MIN_VALUE,1.7e308),NaN);
assert.sameValue(new Date(-Number.MAX_VALUE,-Number.MAX_VALUE).getTime(),NaN);
var d = new Date(0);
d.setUTCFullYear(1.7e308,1.7e308);
assert.sameValue(d.getTime(),NaN);
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateCarryOverflow.Boundary.excluded_bad_receiver
#print axioms JsProof.Test262.DateCarryOverflow.Boundary.excluded_wrong_method
#print axioms JsProof.Test262.DateCarryOverflow.Boundary.excluded_init
#print axioms JsProof.Test262.DateCarryOverflow.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateCarryOverflow.Boundary.excluded_wrong_property

end JsProof.Test262.DateCarryOverflow.Boundary
