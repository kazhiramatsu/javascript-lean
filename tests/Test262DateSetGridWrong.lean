import Test262DateSetGrid
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateSetGrid.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateSetGrid.lexAll s | none
  let c ← DateSetGrid.parse ts
  return DateSetGrid.check c

theorem return_zero : checked r#"var options = [Infinity, -Infinity];
for (var pos = 0; pos < options.length; pos++) {
  var d = new Date(2001, 5);
  var ret = d.setTime(options[pos]);
  assert.sameValue(ret, 0, "set " + options[pos] + " numerically");
  assert.sameValue(d.getTime(), NaN, "read " + options[pos] + " again");
}
"# = some false := by kernel_rfl
theorem slot_zero : checked r#"var parts = [7];
var unbounded = [-Infinity, NaN, Infinity];
for (var count = 0; count < parts.length; count++) {
  for (var choice = 0; choice < unbounded.length; choice++) {
    var moment = new Date(1984, 1, 29);
    var copy = parts.slice(0, count + 1);
    copy[count] = unbounded[choice];
    var observed = moment.setUTCHours.apply(moment, copy);
    assert.sameValue(observed, NaN, "call with " + copy.join(" & ") + " completed");
    assert.sameValue(moment.getTime(), 0, "slot after " + copy.join("+") + " changed");
  }
}
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateSetGrid.Wrong.return_zero
#print axioms JsProof.Test262.DateSetGrid.Wrong.slot_zero

end JsProof.Test262.DateSetGrid.Wrong
