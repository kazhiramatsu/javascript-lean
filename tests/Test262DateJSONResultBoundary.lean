import Test262DateJSONResult
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateJSONResult.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateJSONResult.lexAll s | return false
  return (DateJSONResult.parse ts).isSome

theorem excluded_early : admitted r#"var calendar = new Date(-123);
assert.sameValue(calendar.toJSON(), calendar.toISOString());
var token = {};
assert.sameValue(Date.prototype.toJSON.call({toISOString: function(){return
 token;},}), token);
"# = false := by kernel_rfl
theorem excluded_late : admitted r#"var calendar = new Date(-123);
assert.sameValue(calendar.toJSON(), calendar.toISOString());
var token = {};
assert.sameValue(Date.prototype.toJSON.call({toISOString: function(){return hidden;},}), token);
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var calendar = new Date(-123);
assert.sameValue(calendar.toJSON(), calendar.toISOString());
var Date = {};
assert.sameValue(Date.prototype.toJSON.call({toISOString: function(){return Date;},}), Date);
"# = false := by kernel_rfl
theorem excluded_field : admitted r#"var calendar = new Date(-123);
assert.sameValue(calendar.toJSON(), calendar.toISOString());
var token = {};
assert.sameValue(Date.prototype.toJSON.call({toJSON: function(){return token;},}), token);
"# = false := by kernel_rfl
theorem excluded_method : admitted r#"var calendar = new Date(-123);
assert.sameValue(calendar.toJSON(), calendar.toISOString());
var token = {};
assert.sameValue(Date.prototype.toJSON.apply({toISOString: function(){return token;},}), token);
"# = false := by kernel_rfl
theorem excluded_other : admitted r#"var calendar = new Date(-123);
assert.sameValue(calendar.toJSON(), calendar.toString());
var token = {};
assert.sameValue(Date.prototype.toJSON.call({toISOString: function(){return token;},}), token);
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateJSONResult.Boundary.excluded_early
#print axioms JsProof.Test262.DateJSONResult.Boundary.excluded_late
#print axioms JsProof.Test262.DateJSONResult.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateJSONResult.Boundary.excluded_field
#print axioms JsProof.Test262.DateJSONResult.Boundary.excluded_method
#print axioms JsProof.Test262.DateJSONResult.Boundary.excluded_other

end JsProof.Test262.DateJSONResult.Boundary
