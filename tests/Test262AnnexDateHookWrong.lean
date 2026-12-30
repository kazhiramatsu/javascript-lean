import Test262AnnexDateHook
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexDateHook.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := AnnexDateHook.lexAll s | none
  let c ← AnnexDateHook.parse ts
  return AnnexDateHook.check c

theorem wrong_count : checked r#"var dt = new Date(1);
var valueOfCalled = 0;
var value = {
  valueOf() {
    valueOfCalled++;
    // Nested write
    dt.setTime(3);
    return 79;
  }
};
var result = dt.setYear(value);
assert.sameValue(valueOfCalled, 2, 'coercions');
assert.notSameValue(result, NaN, 'finite return');
assert.sameValue(result, dt.getTime(), 'saved');
assert.sameValue(dt.getYear(), 79, 'relative year');"# = some false := by kernel_rfl
theorem inner_wins : checked r#"var dt = new Date(1);
dt.setHours(5,6,7,8);
var valueOfCalled = 0;
var value = {
  valueOf() {
    valueOfCalled++;
    // Nested write
    dt.setTime(NaN);
    return 70;
  }
};
var result = dt.setYear(value);
assert.sameValue(valueOfCalled, 1, 'coercions');
assert.notSameValue(result, NaN, 'finite return');
assert.sameValue(result, dt.getTime(), 'saved');
assert.sameValue(dt.getYear(), 70, 'relative year');
assert.sameValue(dt.getHours(), 0, 'reading Hours');"# = some false := by kernel_rfl
theorem year_as_absolute : checked r#"var dt = new Date(5);
var valueOfCalled = 0;
var value = {
  valueOf() {
    valueOfCalled++;
    // Nested write
    dt.setTime(4);
    return 4;
  }
};
var result = dt.setYear(value);
assert.sameValue(valueOfCalled, 1, 'coercions');
assert.notSameValue(result, NaN, 'finite return');
assert.sameValue(result, dt.getTime(), 'saved');
assert.sameValue(dt.getYear(), -1896, 'relative year');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.AnnexDateHook.Wrong.wrong_count
#print axioms JsProof.Test262.AnnexDateHook.Wrong.inner_wins
#print axioms JsProof.Test262.AnnexDateHook.Wrong.year_as_absolute

end JsProof.Test262.AnnexDateHook.Wrong
