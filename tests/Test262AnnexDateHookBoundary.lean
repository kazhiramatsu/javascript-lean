import Test262AnnexDateHook
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexDateHook.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := AnnexDateHook.lexAll s | return false
  return (AnnexDateHook.parse ts).isSome

theorem excluded_return_line : admitted r#"var dt = new Date(2);
dt.setHours(5,6,7,8);
var valueOfCalled = 0;
var value = {
  valueOf() {
    valueOfCalled++;
    // Nested write
    dt.setTime(NaN);
    return
9;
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
assert.sameValue(dt.getMilliseconds(), 8, 'reading Milliseconds');"# = false := by kernel_rfl
theorem excluded_increment_line : admitted r#"var dt = new Date(2);
dt.setHours(5,6,7,8);
var valueOfCalled = 0;
var value = {
  valueOf() {
    valueOfCalled
++;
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
assert.sameValue(dt.getMilliseconds(), 8, 'reading Milliseconds');"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var dt = new Date(2);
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
var result = dt.setYear(value, 1);
assert.sameValue(valueOfCalled, 1, 'coercions');
assert.notSameValue(result, NaN, 'finite return');
assert.sameValue(result, dt.getTime(), 'saved');
assert.sameValue(dt.getYear(), 9, 'relative year');
assert.sameValue(dt.getHours(), 5, 'reading Hours');
assert.sameValue(dt.getMinutes(), 6, 'reading Minutes');
assert.sameValue(dt.getSeconds(), 7, 'reading Seconds');
assert.sameValue(dt.getMilliseconds(), 8, 'reading Milliseconds');"# = false := by kernel_rfl
theorem excluded_dynamic : admitted r#"var dt = new Date(2);
dt.setHours(5,6,7,8);
var valueOfCalled = 0;
var value = {
  valueOf() {
    valueOfCalled++;
    // Nested write
    dt.setTime(f());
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
assert.sameValue(dt.getMilliseconds(), 8, 'reading Milliseconds');"# = false := by kernel_rfl
theorem excluded_rebound : admitted r#"var dt = new Date(2);
dt.setHours(5,6,7,8);
var valueOfCalled = 0;
var value = {
  valueOf() {
    valueOfCalled++;
    // Nested write
    var dt = new Date(); dt.setTime(NaN);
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
assert.sameValue(dt.getMilliseconds(), 8, 'reading Milliseconds');"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var dt = new Date(2);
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
assert.sameValue(dt.getMilliseconds(), 8, 'reading Milliseconds');
throw 1;"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"var dt = new Date(2);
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
assert.sameValue(dt.getYear, 9, 'relative year');
assert.sameValue(dt.getHours(), 5, 'reading Hours');
assert.sameValue(dt.getMinutes(), 6, 'reading Minutes');
assert.sameValue(dt.getSeconds(), 7, 'reading Seconds');
assert.sameValue(dt.getMilliseconds(), 8, 'reading Milliseconds');"# = false := by kernel_rfl

#print axioms JsProof.Test262.AnnexDateHook.Boundary.excluded_return_line
#print axioms JsProof.Test262.AnnexDateHook.Boundary.excluded_increment_line
#print axioms JsProof.Test262.AnnexDateHook.Boundary.excluded_extra
#print axioms JsProof.Test262.AnnexDateHook.Boundary.excluded_dynamic
#print axioms JsProof.Test262.AnnexDateHook.Boundary.excluded_rebound
#print axioms JsProof.Test262.AnnexDateHook.Boundary.excluded_trailing
#print axioms JsProof.Test262.AnnexDateHook.Boundary.excluded_missing

end JsProof.Test262.AnnexDateHook.Boundary
