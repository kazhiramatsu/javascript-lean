import Test262StringPatternMatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternMatch.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringPatternMatch.lexAll s | return false
  return (StringPatternMatch.parse ts).isSome

theorem excluded_skip : admitted r#"var wanted=["3","3"];
var textVal = "s33t";
if (textVal.match(/\d/g).length !== 2) {
  throw new Test262Error("mismatch: " + textVal.match(/\d/g).length);
}
for (var idx=1; idx<wanted.length; idx++) {
  if (textVal.match(/\d/g)[idx] !== wanted[idx]) {
  throw new Test262Error("bad row " + idx + ": " + textVal.match(/\d/g)[idx]);
}
}
"# = false := by kernel_rfl
theorem excluded_length : admitted r#"var wanted=["3","3"];
var textVal = "s33t";
if (textVal.match(/\d/g).length !== 2) {
  throw new Test262Error("mismatch: " + textVal.match(/\d/g).length);
}
for (var idx=0; idx<textVal.length; idx++) {
  if (textVal.match(/\d/g)[idx] !== wanted[idx]) {
  throw new Test262Error("bad row " + idx + ": " + textVal.match(/\d/g)[idx]);
}
}
"# = false := by kernel_rfl
theorem excluded_reverse : admitted r#"var wanted=["3","3"];
var textVal = "s33t";
if (textVal.match(/\d/g).length !== 2) {
  throw new Test262Error("mismatch: " + textVal.match(/\d/g).length);
}
for (var idx=0; idx<wanted.length; idx++) {
  if (textVal.match(/\d/g)[0] !== wanted[idx]) {
  throw new Test262Error("bad row " + idx + ": " + textVal.match(/\d/g)[idx]);
}
}
"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"var wanted=["3","3"];
var textVal = "s33t";
if (textVal.match(/\d/g).length !== 2) {
  throw new Test262Error("mismatch: " + textVal.match(/\d/g).length);
}
for (var idx=0; idx<wanted.length; idx
++) {
  if (textVal.match(/\d/g)[idx] !== wanted[idx]) {
  throw new Test262Error("bad row " + idx + ": " + textVal.match(/\d/g)[idx]);
}
}
"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var wanted=["3","3"];
var textVal = "s33t";
if (textVal.match(/\d/g).length !== 2) {
  throw new Test262Error("mismatch: " + textVal.match(/\d/g).length);
}
for (var idx=0; idx<wanted.length; idx++) {
  if (textVal.match(/\d/g)[idx] !== wanted[idx]) {
  throw new Test262Error("bad row " + idx + ": " + textVal.match(/\d/g)[idx]);
}
}
textVal.match();"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var wanted=["3","3"];
var textVal = "s33t";
if (textVal.match(/\d/g).length !== 2) {
  throw new Test262Error("mismatch: " + textVal.match(/\d/g).length);
}
for (var textVal=0; textVal<wanted.length; textVal++) {
  if (textVal.match(/\d/g)[textVal] !== wanted[textVal]) {
  throw new Test262Error("bad row " + textVal + ": " + textVal.match(/\d/g)[textVal]);
}
}
"# = false := by kernel_rfl
theorem excluded_syntaxError : admitted r#"var textVal = "t4";
if (textVal.match(/([\d]{1})([-\ ]?[\d]{1})?$/u)[2] !== void 0) {
  throw new Test262Error("mismatch: " + textVal.match(/([\d]{1})([-\ ]?[\d]{1})?$/u)[2]);
}
if (textVal.match(/([\d]{1})([-\ ]?[\d]{1})?$/u).index !== 1) {
  throw new Test262Error("mismatch: " + textVal.match(/([\d]{1})([-\ ]?[\d]{1})?$/u).index);
}
"# = false := by kernel_rfl
theorem excluded_call : admitted r#"var textVal = "t4";
if (textVal.search(/([\d]{1})([-\ ]?[\d]{1})?$/)[2] !== void 0) {
  throw new Test262Error("mismatch: " + textVal.match(/([\d]{1})([-\ ]?[\d]{1})?$/)[2]);
}
if (textVal.match(/([\d]{1})([-\ ]?[\d]{1})?$/).index !== 1) {
  throw new Test262Error("mismatch: " + textVal.match(/([\d]{1})([-\ ]?[\d]{1})?$/).index);
}
"# = false := by kernel_rfl
theorem excluded_err : admitted r#"var textVal = "s33t";
if (textVal.match(3)[0] !== "3") {
  throw
new Test262Error("mismatch: " + textVal.match(3)[0]);
}
if (textVal.match(3).input !== textVal) {
  throw new Test262Error("mismatch: " + textVal.match(3).input);
}
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var undefined = "s33t";
if (undefined.match(3)[0] !== "3") {
  throw new Test262Error("mismatch: " + undefined.match(3)[0]);
}
if (undefined.match(3).input !== undefined) {
  throw new Test262Error("mismatch: " + undefined.match(3).input);
}
"# = false := by kernel_rfl
theorem excluded_misspelled : admitted r#"var textVal = "s33t";
if (textVal.match(3)[0] !== "3") {
  throw new Test262Error("mismatch: " + textVal.match(3)[0]);
}
if (textVal.match(3).other !== textVal) {
  throw new Test262Error("mismatch: " + textVal.match(3).input);
}
"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringPatternMatch.Boundary.excluded_skip
#print axioms JsProof.Test262.StringPatternMatch.Boundary.excluded_length
#print axioms JsProof.Test262.StringPatternMatch.Boundary.excluded_reverse
#print axioms JsProof.Test262.StringPatternMatch.Boundary.excluded_newline
#print axioms JsProof.Test262.StringPatternMatch.Boundary.excluded_trailing
#print axioms JsProof.Test262.StringPatternMatch.Boundary.excluded_duplicate
#print axioms JsProof.Test262.StringPatternMatch.Boundary.excluded_syntaxError
#print axioms JsProof.Test262.StringPatternMatch.Boundary.excluded_call
#print axioms JsProof.Test262.StringPatternMatch.Boundary.excluded_err
#print axioms JsProof.Test262.StringPatternMatch.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringPatternMatch.Boundary.excluded_misspelled

end JsProof.Test262.StringPatternMatch.Boundary
