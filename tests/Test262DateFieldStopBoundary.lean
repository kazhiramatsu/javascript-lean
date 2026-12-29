import Test262DateFieldStop
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateFieldStop.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateFieldStop.lexAll s | return false
  return (DateFieldStop.parse ts).isSome

theorem excluded_restricted : admitted ("var boom={toString:function() {throw\r\n" ++ r#"new Test262Error();}};
var last={toString:function() {seen += 1;}};
var seen=0;
assert.throws(Test262Error, function() {new Date(2030, boom, last);}, "conversion");
assert.sameValue(seen, 0, "counter");
assert.throws(Test262Error, function() {Date.UTC(boom, last);}, "conversion");
assert.sameValue(seen, 0, "counter");
"#) = false := by kernel_rfl
theorem excluded_receiver : admitted r#"var boom={toString:function() {throw new Test262Error();}};
var last={toString:function() {seen += 1;}};
var seen=0;
assert.throws(Test262Error, function() {new Date(2030, last, boom);}, "conversion");
assert.sameValue(seen, 0, "counter");
assert.throws(Test262Error, function() {Date.UTC(boom, last);}, "conversion");
assert.sameValue(seen, 0, "counter");
"# = false := by kernel_rfl
theorem excluded_overshoot : admitted r#"var boom={toString:function() {throw new Test262Error();}};
var last={toString:function() {seen += 1;}};
var seen=0;
assert.throws(Test262Error, function() {new Date(2010,0,1,2,3,4,boom,last);}, "conversion");
"# = false := by kernel_rfl
theorem excluded_sole_new : admitted r#"var boom={toString:function() {throw new Test262Error();}};
var last={toString:function() {seen += 1;}};
var seen=0;
assert.throws(Test262Error, function() {new Date(boom);}, "conversion");
"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var boom={toString:function() {throw new Test262Error();}};
var boom={toString:function() {seen += 1;}};
var seen=0;
assert.throws(Test262Error, function() {new Date(2030, boom, boom);}, "conversion");
assert.sameValue(seen, 0, "counter");
assert.throws(Test262Error, function() {Date.UTC(boom, boom);}, "conversion");
assert.sameValue(seen, 0, "counter");
"# = false := by kernel_rfl
theorem excluded_late_read : admitted r#"var boom={toString:function() {throw new Test262Error();}};
var last={toString:function() {other += 1;}};
var seen=0;
assert.throws(Test262Error, function() {new Date(2030, boom, last);}, "conversion");
assert.sameValue(seen, 0, "counter");
assert.throws(Test262Error, function() {Date.UTC(boom, last);}, "conversion");
assert.sameValue(seen, 0, "counter");
"# = false := by kernel_rfl
theorem excluded_side_effect : admitted r#"var boom={toString:function() {throw new Test262Error();}};
var last={toString:function() {seen += 1;}};
var seen=1;
assert.throws(Test262Error, function() {new Date(2030, boom, last);}, "conversion");
assert.sameValue(seen, 0, "counter");
assert.throws(Test262Error, function() {Date.UTC(boom, last);}, "conversion");
assert.sameValue(seen, 0, "counter");
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateFieldStop.Boundary.excluded_restricted
#print axioms JsProof.Test262.DateFieldStop.Boundary.excluded_receiver
#print axioms JsProof.Test262.DateFieldStop.Boundary.excluded_overshoot
#print axioms JsProof.Test262.DateFieldStop.Boundary.excluded_sole_new
#print axioms JsProof.Test262.DateFieldStop.Boundary.excluded_alias
#print axioms JsProof.Test262.DateFieldStop.Boundary.excluded_late_read
#print axioms JsProof.Test262.DateFieldStop.Boundary.excluded_side_effect

end JsProof.Test262.DateFieldStop.Boundary
