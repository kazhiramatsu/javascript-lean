import Test262DateSetGrid
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateSetGrid.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateSetGrid.lexAll s | return false
  return (DateSetGrid.parse ts).isSome

theorem excluded_increment : admitted r#"var options = [Infinity, -Infinity];
for (var pos = 0; pos < options.length; pos
++) {
  var d = new Date(2001, 5);
  var ret = d.setTime(options[pos]);
  assert.sameValue(ret, NaN, "set " + options[pos] + " numerically");
  assert.sameValue(d.getTime(), NaN, "read " + options[pos] + " again");
}
"# = false := by kernel_rfl
theorem excluded_as_receiver : admitted r#"var parts = [15, 32, 12, 820];
var unbounded = [-Infinity, NaN, Infinity];
for (var count = 0; count < parts.length; count++) {
  for (var choice = 0; choice < unbounded.length; choice++) {
    var moment = new Date(1984, 1, 29);
    var copy = parts.slice(0, count + 1);
    copy[count] = unbounded[choice];
    var observed = moment.setUTCHours.apply(copy, copy);
    assert.sameValue(observed, NaN, "call with " + copy.join(" & ") + " completed");
    assert.sameValue(moment.getTime(), NaN, "slot after " + copy.join("+") + " changed");
  }
}
"# = false := by kernel_rfl
theorem excluded_wrong_element : admitted r#"var parts = [15, 32, 12, 820];
var unbounded = [-Infinity, NaN, Infinity];
for (var count = 0; count < parts.length; count++) {
  for (var choice = 0; choice < unbounded.length; choice++) {
    var moment = new Date(1984, 1, 29);
    var copy = parts.slice(0, count + 1);
    copy[choice] = unbounded[choice];
    var observed = moment.setUTCHours.apply(moment, copy);
    assert.sameValue(observed, NaN, "call with " + copy.join(" & ") + " completed");
    assert.sameValue(moment.getTime(), NaN, "slot after " + copy.join("+") + " changed");
  }
}
"# = false := by kernel_rfl
theorem excluded_slice_end : admitted r#"var parts = [15, 32, 12, 820];
var unbounded = [-Infinity, NaN, Infinity];
for (var count = 0; count < parts.length; count++) {
  for (var choice = 0; choice < unbounded.length; choice++) {
    var moment = new Date(1984, 1, 29);
    var copy = parts.slice(0, count + 2);
    copy[count] = unbounded[choice];
    var observed = moment.setUTCHours.apply(moment, copy);
    assert.sameValue(observed, NaN, "call with " + copy.join(" & ") + " completed");
    assert.sameValue(moment.getTime(), NaN, "slot after " + copy.join("+") + " changed");
  }
}
"# = false := by kernel_rfl
theorem excluded_bound : admitted r#"var parts = [15, 32, 12, 820];
var unbounded = [-Infinity, NaN, Infinity];
for (var count = 0; count < parts.length; count++) {
  for (var choice = 0; choice < parts.length; choice++) {
    var moment = new Date(1984, 1, 29);
    var copy = parts.slice(0, count + 1);
    copy[count] = unbounded[choice];
    var observed = moment.setUTCHours.apply(moment, copy);
    assert.sameValue(observed, NaN, "call with " + copy.join(" & ") + " completed");
    assert.sameValue(moment.getTime(), NaN, "slot after " + copy.join("+") + " changed");
  }
}
"# = false := by kernel_rfl
theorem excluded_mixed_message : admitted r#"var parts = [15, 32, 12, 820];
var unbounded = [-Infinity, NaN, Infinity];
for (var count = 0; count < parts.length; count++) {
  for (var choice = 0; choice < unbounded.length; choice++) {
    var moment = new Date(1984, 1, 29);
    var copy = parts.slice(0, count + 1);
    copy[count] = unbounded[choice];
    var observed = moment.setUTCHours.apply(moment, copy);
    assert.sameValue(observed, NaN, "call with " + copy.join(" & ") + " completed");
    assert.sameValue(moment.getTime(), NaN, "slot after " + parts.join("+") + " changed");
  }
}
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var NaN = [15, 32, 12, 820];
var unbounded = [-Infinity, NaN, Infinity];
for (var count = 0; count < NaN.length; count++) {
  for (var choice = 0; choice < unbounded.length; choice++) {
    var moment = new Date(1984, 1, 29);
    var copy = NaN.slice(0, count + 1);
    copy[count] = unbounded[choice];
    var observed = moment.setUTCHours.apply(moment, copy);
    assert.sameValue(observed, NaN, "call with " + copy.join(" & ") + " completed");
    assert.sameValue(moment.getTime(), NaN, "slot after " + copy.join("+") + " changed");
  }
}
"# = false := by kernel_rfl
theorem excluded_same_name : admitted r#"var parts = [15, 32, 12, 820];
var unbounded = [-Infinity, NaN, Infinity];
for (var count = 0; count < parts.length; count++) {
  for (var choice = 0; choice < unbounded.length; choice++) {
    var moment = new Date(1984, 1, 29);
    var copy = parts.slice(0, count + 1);
    copy[count] = unbounded[choice];
    var moment = moment.setUTCHours.apply(moment, copy);
    assert.sameValue(moment, NaN, "call with " + copy.join(" & ") + " completed");
    assert.sameValue(moment.getTime(), NaN, "slot after " + copy.join("+") + " changed");
  }
}
"# = false := by kernel_rfl
theorem excluded_extension : admitted r#"var options = [Infinity, -Infinity];
for (var pos = 0; pos < options.length; pos++) {
  var d = new Date(2001, 5);
  var ret = d.setTime(options[pos]);
  assert.sameValue(ret, NaN, "set " + options[pos] + " numerically");
  assert.sameValue(d.getTime(), NaN, "read " + options[pos] + " again");
}
d.setTime(17);
"# = false := by kernel_rfl
theorem excluded_setter : admitted r#"var options = [Infinity, -Infinity];
for (var pos = 0; pos < options.length; pos++) {
  var d = new Date(2001, 5);
  var ret = d.getTime(options[pos]);
  assert.sameValue(ret, NaN, "set " + options[pos] + " numerically");
  assert.sameValue(d.getTime(), NaN, "read " + options[pos] + " again");
}
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateSetGrid.Boundary.excluded_increment
#print axioms JsProof.Test262.DateSetGrid.Boundary.excluded_as_receiver
#print axioms JsProof.Test262.DateSetGrid.Boundary.excluded_wrong_element
#print axioms JsProof.Test262.DateSetGrid.Boundary.excluded_slice_end
#print axioms JsProof.Test262.DateSetGrid.Boundary.excluded_bound
#print axioms JsProof.Test262.DateSetGrid.Boundary.excluded_mixed_message
#print axioms JsProof.Test262.DateSetGrid.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateSetGrid.Boundary.excluded_same_name
#print axioms JsProof.Test262.DateSetGrid.Boundary.excluded_extension
#print axioms JsProof.Test262.DateSetGrid.Boundary.excluded_setter

end JsProof.Test262.DateSetGrid.Boundary
