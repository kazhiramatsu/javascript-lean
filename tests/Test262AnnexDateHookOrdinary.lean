import Test262AnnexDateHook
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexDateHook.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := AnnexDateHook.lexAll s | none
  let c ← AnnexDateHook.parse ts
  return AnnexDateHook.check c

theorem clock : checked r#"var dt = new Date(2);
dt.setHours(5,6,7,8);
var valueOfCalled = 0;
var value = {
  valueOf() {
    valueOfCalled++;
    // Nested write
    dt.setTime(NaN);
    return 9;
  }
};
var result = dt.setYear(value);
assert.sameValue(valueOfCalled, 1, 'coercions');
assert.notSameValue(result, NaN, 'finite return');
assert.sameValue(result, dt.getTime(), 'saved');
assert.sameValue(dt.getYear(), 9, 'relative year');
assert.sameValue(dt.getHours(), 5, 'reading Hours');
assert.sameValue(dt.getMinutes(), 6, 'reading Minutes');
assert.sameValue(dt.getSeconds(), 7, 'reading Seconds');
assert.sameValue(dt.getMilliseconds(), 8, 'reading Milliseconds');"# = some true := by kernel_rfl
theorem inner_millis : checked r#"var dt = new Date(0);
dt.setHours(5,6,7,8);
var valueOfCalled = 0;
var value = {
  valueOf() {
    valueOfCalled++;
    // Nested write
    dt.setTime(48 * 60 * 60 * 1000);
    return 88;
  }
};
var result = dt.setYear(value);
assert.sameValue(valueOfCalled, 1, 'coercions');
assert.notSameValue(result, NaN, 'finite return');
assert.sameValue(result, dt.getTime(), 'saved');
assert.sameValue(dt.getYear(), 88, 'relative year');
assert.sameValue(dt.getHours(), 5, 'reading Hours');
assert.sameValue(dt.getMinutes(), 6, 'reading Minutes');
assert.sameValue(dt.getSeconds(), 7, 'reading Seconds');
assert.sameValue(dt.getMilliseconds(), 8, 'reading Milliseconds');"# = some true := by kernel_rfl
theorem reset_invalid : checked r#"var dt = new Date(NaN);
var valueOfCalled = 0;
var value = {
  valueOf() {
    valueOfCalled++;
    // Nested write
    dt.setTime(12 * 3600000);
    return 73;
  }
};
var result = dt.setYear(value);
assert.sameValue(valueOfCalled, 1, 'coercions');
assert.notSameValue(result, NaN, 'finite return');
assert.sameValue(result, dt.getTime(), 'saved');
assert.sameValue(dt.getYear(), 73, 'relative year');
assert.sameValue(dt.getHours(), 0, 'reading Hours');"# = some true := by kernel_rfl
theorem absolute_year : checked r#"var dt = new Date(0);
var valueOfCalled = 0;
var value = {
  valueOf() {
    valueOfCalled++;
    // Nested write
    dt.setTime(1);
    return 106;
  }
};
var result = dt.setYear(value);
assert.sameValue(valueOfCalled, 1, 'coercions');
assert.notSameValue(result, NaN, 'finite return');
assert.sameValue(result, dt.getTime(), 'saved');
assert.sameValue(dt.getYear(), -1794, 'relative year');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.AnnexDateHook.Ordinary.clock
#print axioms JsProof.Test262.AnnexDateHook.Ordinary.inner_millis
#print axioms JsProof.Test262.AnnexDateHook.Ordinary.reset_invalid
#print axioms JsProof.Test262.AnnexDateHook.Ordinary.absolute_year

end JsProof.Test262.AnnexDateHook.Ordinary
