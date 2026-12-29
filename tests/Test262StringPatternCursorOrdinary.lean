import Test262StringPatternCursor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternCursor.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringPatternCursor.lexAll s | none
  let c ← StringPatternCursor.parse ts
  return StringPatternCursor.check c

theorem beforeSubject : checked r#"var wanted=["3","4"];
var rx=/\d/g;
rx.lastIndex=0;
var textVal="a3b4";
if (textVal.match(rx).length !== wanted.length) {
  throw new Test262Error("mismatch: " + textVal.match(rx).length);
}
for (var idx=0; idx<wanted.length; idx++) {
  if (textVal.match(rx)[idx] !== wanted[idx]) {
  throw new Test262Error("bad row " + idx + ": " + textVal.match(rx)[idx]);
}
}
"# = some true := by kernel_rfl
theorem globalEnd : checked r#"var textVal="a3b4";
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
"# = some true := by kernel_rfl
theorem plusOne : checked r#"var textVal="a3b4";
var wanted=["4","4",undefined];
var rx=/(4)(z)?$/;
rx.lastIndex=textVal.lastIndexOf("4") + 1;
if (textVal.match(rx).index !== textVal.lastIndexOf("4")) {
  throw new Test262Error("mismatch: " + textVal.match(rx).index);
}
for (var idx=0; idx<wanted.length; idx++) {
  if (textVal.match(rx)[idx] !== wanted[idx]) {
  throw new Test262Error("bad row " + idx + ": " + textVal.match(rx)[idx]);
}
}
"# = some true := by kernel_rfl
theorem emptyCursor : checked r#"var wanted=["3","4"];
var textVal="a3b4";
var rx=/\d/g;
if (textVal.match(rx).length !== wanted.length) {
  throw new Test262Error("mismatch: " + textVal.match(rx).length);
}
for (var idx=0; idx<wanted.length; idx++) {
  if (textVal.match(rx)[idx] !== wanted[idx]) {
  throw new Test262Error("bad row " + idx + ": " + textVal.match(rx)[idx]);
}
}
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringPatternCursor.Ordinary.beforeSubject
#print axioms JsProof.Test262.StringPatternCursor.Ordinary.globalEnd
#print axioms JsProof.Test262.StringPatternCursor.Ordinary.plusOne
#print axioms JsProof.Test262.StringPatternCursor.Ordinary.emptyCursor

end JsProof.Test262.StringPatternCursor.Ordinary
