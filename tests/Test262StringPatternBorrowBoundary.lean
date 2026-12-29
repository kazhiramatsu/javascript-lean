import Test262StringPatternBorrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternBorrow.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringPatternBorrow.lexAll s | return false
  return (StringPatternBorrow.parse ts).isSome

theorem excluded_assignment : admitted r#"var rx=/71/;
rx.lastIndex=1;
var code=9007199254740993;
Number.prototype.match=String.prototype.search;
if (code.match(rx)[0] !== "71") {
  throw new Test262Error("mismatch: " + code.match(rx)[0]);
}
if (code.match(rx).length !== 1) {
  throw new Test262Error("mismatch: " + code.match(rx).length);
}
if (code.match(rx).index !== 3) {
  throw new Test262Error("mismatch: " + code.match(rx).index);
}
if (code.match(rx).input !== String(code)) {
  throw new Test262Error("mismatch: " + code.match(rx).input);
}
"# = false := by kernel_rfl
theorem excluded_unbound : admitted r#"var rx=/71/;
rx.lastIndex=1;
var code=9007199254740993;
Number.prototype.match=String.prototype.match;
if (code.match(rx)[0] !== "71") {
  throw new Test262Error("mismatch: " + code.match(rx)[0]);
}
if (code.match(rx).length !== 1) {
  throw new Test262Error("mismatch: " + code.match(rx).length);
}
if (code.match(rx).index !== 3) {
  throw new Test262Error("mismatch: " + code.match(rx).index);
}
if (code.match(rx).input !== String(other)) {
  throw new Test262Error("mismatch: " + code.match(rx).input);
}
"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var rx=/71/;
rx.lastIndex=1;
var rx=9007199254740993;
Number.prototype.match=String.prototype.match;
if (rx.match(rx)[0] !== "71") {
  throw new Test262Error("mismatch: " + rx.match(rx)[0]);
}
if (rx.match(rx).length !== 1) {
  throw new Test262Error("mismatch: " + rx.match(rx).length);
}
if (rx.match(rx).index !== 3) {
  throw new Test262Error("mismatch: " + rx.match(rx).index);
}
if (rx.match(rx).input !== String(rx)) {
  throw new Test262Error("mismatch: " + rx.match(rx).input);
}
"# = false := by kernel_rfl
theorem excluded_wrongReceiver : admitted r#"var boxVal = new Boolean;
other.search = String.prototype.search;
if (boxVal.search(function() { return false; }()) !== 0) { throw new Test262Error("borrow mismatch " + boxVal.search(function() { return false; }())); }
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Boolean = new Object(false);
Boolean.match = String.prototype.match;
if (Boolean.match(false)[0] !== "false") { throw new Test262Error("borrow mismatch " + Boolean.match(false)[0]); }
"# = false := by kernel_rfl
theorem excluded_tooMany : admitted r#"var rx=/00$/;
var code=900719925474099200012;
Number.prototype.match=String.prototype.match;
if (code.match(rx)[0] !== "00") {
  throw new Test262Error("mismatch: " + code.match(rx)[0]);
}
"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"var boxVal = new Boolean;
boxVal.search = String.prototype.search;
if (boxVal.search(function() { return
false; }()) !== 0) { throw new Test262Error("borrow mismatch " + boxVal.search(function() { return false; }())); }
"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var boxVal = new Object(false);
boxVal.match = String.prototype.match;
if (boxVal.match(false)[0] !== "false") { throw new Test262Error("borrow mismatch " + boxVal.match(false)[0]); }
boxVal.match();"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringPatternBorrow.Boundary.excluded_assignment
#print axioms JsProof.Test262.StringPatternBorrow.Boundary.excluded_unbound
#print axioms JsProof.Test262.StringPatternBorrow.Boundary.excluded_alias
#print axioms JsProof.Test262.StringPatternBorrow.Boundary.excluded_wrongReceiver
#print axioms JsProof.Test262.StringPatternBorrow.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringPatternBorrow.Boundary.excluded_tooMany
#print axioms JsProof.Test262.StringPatternBorrow.Boundary.excluded_restricted
#print axioms JsProof.Test262.StringPatternBorrow.Boundary.excluded_trailing

end JsProof.Test262.StringPatternBorrow.Boundary
