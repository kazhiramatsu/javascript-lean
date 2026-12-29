import Test262StringPatternCursor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternCursor.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringPatternCursor.lexAll s | return false
  return (StringPatternCursor.parse ts).isSome

theorem excluded_tooEarly : admitted r#"var wanted=["3","4"];
var rx=/\d/g;
rx.lastIndex=textVal.length;
var textVal="a3b4";
if (textVal.match(rx).length !== wanted.length) {
  throw new Test262Error("mismatch: " + textVal.match(rx).length);
}
for (var idx=0; idx<wanted.length; idx++) {
  if (textVal.match(rx)[idx] !== wanted[idx]) {
  throw new Test262Error("bad row " + idx + ": " + textVal.match(rx)[idx]);
}
}
"# = false := by kernel_rfl
theorem excluded_other : admitted r#"var textVal="a3b4";
var wanted=["3","4"];
var rx=/\d/g;
other.lastIndex=textVal.length;
if (textVal.match(rx).length !== wanted.length) {
  throw new Test262Error("mismatch: " + textVal.match(rx).length);
}
for (var idx=0; idx<wanted.length; idx++) {
  if (textVal.match(rx)[idx] !== wanted[idx]) {
  throw new Test262Error("bad row " + idx + ": " + textVal.match(rx)[idx]);
}
}
"# = false := by kernel_rfl
theorem excluded_name : admitted r#"var textVal="a3b4";
var wanted=["3","4"];
var textVal=/\d/g;
textVal.lastIndex=textVal.length;
if (textVal.match(textVal).length !== wanted.length) {
  throw new Test262Error("mismatch: " + textVal.match(textVal).length);
}
for (var idx=0; idx<wanted.length; idx++) {
  if (textVal.match(textVal)[idx] !== wanted[idx]) {
  throw new Test262Error("bad row " + idx + ": " + textVal.match(textVal)[idx]);
}
}
"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var textVal="a3b4";
var wanted=["3","4"];
var rx=/\d/g;
rx.lastIndex=textVal.length;
if (textVal.match(rx).length !== wanted.length) {
  throw new Test262Error("mismatch: " + textVal.match(rx).length);
}
for (var idx=0; idx<wanted.length; idx++) {
  if (textVal.match(rx)[idx] !== wanted[idx]) {
  throw new Test262Error("bad row " + idx + ": " + textVal.match(rx)[idx]);
}
}
rx.lastIndex=0;"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"var textVal="a3b4";
var wanted=["4","4",undefined];
var rx=/(4)(z)?$/;
rx.lastIndex=textVal.lastIndexOf("4") + 1;
if (textVal.match(wrong).index !== textVal.lastIndexOf("4")) {
  throw new Test262Error("mismatch: " + textVal.match(wrong).index);
}
for (var idx=0; idx<wanted.length; idx++) {
  if (textVal.match(wrong)[idx] !== wanted[idx]) {
  throw new Test262Error("bad row " + idx + ": " + textVal.match(wrong)[idx]);
}
}
"# = false := by kernel_rfl
theorem excluded_arithmetic : admitted r#"var textVal="a3b4";
var wanted=["4","4",undefined];
var rx=/(4)(z)?$/;
rx.lastIndex=textVal.lastIndexOf("4") + 2;
if (textVal.match(rx).index !== textVal.lastIndexOf("4")) {
  throw new Test262Error("mismatch: " + textVal.match(rx).index);
}
for (var idx=0; idx<wanted.length; idx++) {
  if (textVal.match(rx)[idx] !== wanted[idx]) {
  throw new Test262Error("bad row " + idx + ": " + textVal.match(rx)[idx]);
}
}
"# = false := by kernel_rfl
theorem excluded_line : admitted r#"var textVal="a3b4";
var wanted=["3","4"];
var rx=/\d/g;
rx.lastIndex=textVal.length;
if (textVal.match(rx).length !== wanted.length) {
  throw new Test262Error("mismatch: " + textVal.match(rx).length);
}
for (var idx=0; idx<wanted.length; idx
++) {
  if (textVal.match(rx)[idx] !== wanted[idx]) {
  throw new Test262Error("bad row " + idx + ": " + textVal.match(rx)[idx]);
}
}
"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringPatternCursor.Boundary.excluded_tooEarly
#print axioms JsProof.Test262.StringPatternCursor.Boundary.excluded_other
#print axioms JsProof.Test262.StringPatternCursor.Boundary.excluded_name
#print axioms JsProof.Test262.StringPatternCursor.Boundary.excluded_extra
#print axioms JsProof.Test262.StringPatternCursor.Boundary.excluded_missing
#print axioms JsProof.Test262.StringPatternCursor.Boundary.excluded_arithmetic
#print axioms JsProof.Test262.StringPatternCursor.Boundary.excluded_line

end JsProof.Test262.StringPatternCursor.Boundary
