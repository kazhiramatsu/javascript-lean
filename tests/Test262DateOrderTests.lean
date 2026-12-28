import Test262DateOrder
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000

namespace JsProof.Test262.DateOrder.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := TemporalLex.lexAll body | none
  return check (← parse ts)

theorem orderRepeated : checked r#"var date = new Date(NaN); var effects = [];
var argQ = {valueOf: function () { effects.push('first'); return 0; }};
var argZ = {valueOf: function () { effects.push('last'); return 0; }};
var returnValue = date.setMinutes(argZ, argQ, argZ);
var expectedEffects = ['last', 'first', 'last'];
assert.compareArray(effects, expectedEffects);
assert.sameValue(returnValue, NaN);
assert.sameValue(date.getTime(), NaN);"# = some true := by kernel_rfl

theorem orderWrong : checked r#"var date = new Date(NaN); var effects = [];
var argQ = {valueOf: function () { effects.push('first'); return 0; }};
var argZ = {valueOf: function () { effects.push('last'); return 0; }};
var returnValue = date.setMinutes(argZ, argQ, argZ);
var expectedEffects = ['first', 'last', 'last'];
assert.compareArray(effects, expectedEffects);
assert.sameValue(returnValue, NaN);
assert.sameValue(date.getTime(), NaN);"# = some false := by kernel_rfl

theorem orderTruncated : checked r#"var date = new Date(NaN); var effects = [];
var argQ = {valueOf: function () { effects.push('first'); return 0; }};
var argZ = {valueOf: function () { effects.push('last'); return 0; }};
var returnValue = date.setUTCSeconds(argZ, argQ, argZ);
var expectedEffects = ['last', 'first'];
assert.compareArray(effects, expectedEffects);
assert.sameValue(returnValue, NaN);
assert.sameValue(date.getTime(), NaN);"# = some true := by kernel_rfl

theorem orderExcess : checked r#"var date = new Date(NaN); var effects = [];
var argQ = {valueOf: function () { effects.push('first'); return 0; }};
var argZ = {valueOf: function () { effects.push('last'); return 0; }};
var returnValue = date.setUTCSeconds(argZ, argQ, argZ);
var expectedEffects = ['last', 'first', 'last'];
assert.compareArray(effects, expectedEffects);
assert.sameValue(returnValue, NaN);
assert.sameValue(date.getTime(), NaN);"# = some false := by kernel_rfl

theorem orderCount : checked r#"var date = new Date(NaN); var callCount = 0;
var argZ = {valueOf: function () { callCount += 1; return 0; }};
var returnValue = date.setDate(argZ, argZ);
assert.sameValue(callCount, 1);
assert.sameValue(returnValue, NaN);
assert.sameValue(date.getTime(), NaN);"# = some true := by kernel_rfl

theorem orderDouble : checked r#"var date = new Date(NaN); var callCount = 0;
var argZ = {valueOf: function () { callCount += 1; return 0; }};
var returnValue = date.setMilliseconds(argZ);
assert.sameValue(callCount, 2);
assert.sameValue(returnValue, NaN);
assert.sameValue(date.getTime(), NaN);"# = some false := by kernel_rfl

theorem orderNoYear : checked r#"var date = new Date(NaN); var callCount = 0;
var argZ = {valueOf: function () { callCount += 1; return 0; }};
var returnValue = date.setUTCFullYear(argZ);
assert.sameValue(callCount, 1);
assert.sameValue(returnValue, NaN);
assert.sameValue(date.getTime(), NaN);"# = some false := by kernel_rfl

theorem orderReturnBreak : checked r#"var date = new Date(NaN); var effects = [];
var argQ = {valueOf: function () { effects.push('first'); return
0; }};
var argZ = {valueOf: function () { effects.push('last'); return 0; }};
var returnValue = date.setMinutes(argZ, argQ, argZ);
var expectedEffects = ['last', 'first', 'last'];
assert.compareArray(effects, expectedEffects);
assert.sameValue(returnValue, NaN);
assert.sameValue(date.getTime(), NaN);"# = none := by kernel_rfl

theorem orderShadows : checked r#"var date = new Date(NaN); var effects = [];
var date = {valueOf: function () { effects.push('first'); return 0; }};
var argZ = {valueOf: function () { effects.push('last'); return 0; }};
var returnValue = date.setMinutes(argZ, date, argZ);
var expectedEffects = ['last', 'first', 'last'];
assert.compareArray(effects, expectedEffects);
assert.sameValue(returnValue, NaN);
assert.sameValue(date.getTime(), NaN);"# = none := by kernel_rfl

theorem orderDuplicate : checked r#"var date = new Date(NaN); var effects = [];
var argZ = {valueOf: function () { effects.push('first'); return 0; }};
var argZ = {valueOf: function () { effects.push('last'); return 0; }};
var returnValue = date.setMinutes(argZ, argZ, argZ);
var expectedEffects = ['last', 'first', 'last'];
assert.compareArray(effects, expectedEffects);
assert.sameValue(returnValue, NaN);
assert.sameValue(date.getTime(), NaN);"# = none := by kernel_rfl

theorem orderMutation : checked r#"var date = new Date(NaN); var effects = [];
var argQ = {valueOf: function () { effects.push('first'); date.setTime(0); return 0; }};
var argZ = {valueOf: function () { effects.push('last'); return 0; }};
var returnValue = date.setMinutes(argZ, argQ, argZ);
var expectedEffects = ['last', 'first', 'last'];
assert.compareArray(effects, expectedEffects);
assert.sameValue(returnValue, NaN);
assert.sameValue(date.getTime(), NaN);"# = none := by kernel_rfl

end JsProof.Test262.DateOrder.Controls

#print axioms JsProof.Test262.DateOrder.verified
#print axioms JsProof.Test262.DateOrder.pass
#print axioms JsProof.Test262.DateOrder.conversion
#print axioms JsProof.Test262.DateOrder.created
#print axioms JsProof.Test262.DateOrder.installed
#print axioms JsProof.Test262.DateOrder.invoked
#print axioms JsProof.Test262.DateOrder.observed
#print axioms JsProof.Test262.DateOrder.items
#print axioms JsProof.Test262.DateOrder.read_time
#print axioms JsProof.Test262.DateOrder.Controls.orderRepeated
#print axioms JsProof.Test262.DateOrder.Controls.orderWrong
#print axioms JsProof.Test262.DateOrder.Controls.orderTruncated
#print axioms JsProof.Test262.DateOrder.Controls.orderExcess
#print axioms JsProof.Test262.DateOrder.Controls.orderCount
#print axioms JsProof.Test262.DateOrder.Controls.orderDouble
#print axioms JsProof.Test262.DateOrder.Controls.orderNoYear
#print axioms JsProof.Test262.DateOrder.Controls.orderReturnBreak
#print axioms JsProof.Test262.DateOrder.Controls.orderShadows
#print axioms JsProof.Test262.DateOrder.Controls.orderDuplicate
#print axioms JsProof.Test262.DateOrder.Controls.orderMutation
