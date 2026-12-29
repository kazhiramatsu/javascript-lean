import Test262DateJSONResult
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateJSONResult.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateJSONResult.lexAll s | none
  let c ← DateJSONResult.parse ts
  return DateJSONResult.check c

theorem swap : checked r#"var calendar = new Date(2);
assert.sameValue(calendar.toJSON(), calendar.toISOString());
var token = {};
assert.sameValue(Date.prototype.toJSON.call({toISOString: function(){return token;},}), calendar);
"# = some false := by kernel_rfl
theorem direct : checked r#"var calendar = new Date(11);
assert.sameValue(calendar.toJSON(), calendar.toISOString());
var token = {};
assert.sameValue(Date.prototype.toJSON.call({toISOString: function(){return calendar;},}), token);
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateJSONResult.Wrong.swap
#print axioms JsProof.Test262.DateJSONResult.Wrong.direct

end JsProof.Test262.DateJSONResult.Wrong
