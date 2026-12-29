import Test262DateJSONResult
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateJSONResult.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateJSONResult.lexAll s | none
  let c ← DateJSONResult.parse ts
  return DateJSONResult.check c

theorem own : checked r#"var calendar = new Date(-123);
assert.sameValue(calendar.toJSON(), calendar.toISOString());
var token = {};
assert.sameValue(Date.prototype.toJSON.call({toISOString: function(){return token;},}), token);
"# = some true := by kernel_rfl
theorem date : checked r#"var calendar = new Date(7.9);
assert.sameValue(calendar.toJSON(), calendar.toISOString());
var token = {};
assert.sameValue(Date.prototype.toJSON.call({toISOString: function(){return calendar;}}), calendar);
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateJSONResult.Ordinary.own
#print axioms JsProof.Test262.DateJSONResult.Ordinary.date

end JsProof.Test262.DateJSONResult.Ordinary
