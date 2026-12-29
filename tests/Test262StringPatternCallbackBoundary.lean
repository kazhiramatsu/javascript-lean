import Test262StringPatternCallback
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternCallback.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringPatternCallback.lexAll s | return false
  return (StringPatternCallback.parse ts).isSome

theorem excluded_missing : admitted r#"var baseText = "q8/w3";
var frameRx = /([a-z])([0-9])/;
if (baseText.replace(frameRx, foldRows) !== "8q/w3") {
  throw new Test262Error("unexpected: " + baseText.replace(frameRx, foldRows));
}
function other() {
  return arguments[2] + arguments[1];
}
"# = false := by kernel_rfl
theorem excluded_declaration : admitted r#"var baseText = "q8/w3";
var frameRx = /([a-z])([0-9])/;
if (baseText.replace(frameRx, frameRx) !== "8q/w3") {
  throw new Test262Error("unexpected: " + baseText.replace(frameRx, frameRx));
}
function frameRx() {
  return arguments[2] + arguments[1];
}
"# = false := by kernel_rfl
theorem excluded_line : admitted r#"var baseText = "q8/w3";
var frameRx = /([a-z])([0-9])/;
if (baseText.replace(frameRx, foldRows) !== "8q/w3") {
  throw new Test262Error("unexpected: " + baseText.replace(frameRx, foldRows));
}
function foldRows() {
  return
arguments[2] + arguments[1];
}
"# = false := by kernel_rfl
theorem excluded_formal : admitted r#"var baseText = "q8/w3";
var frameRx = /([a-z])([0-9])/;
if (baseText.replace(frameRx, foldRows) !== "8q/w3") {
  throw new Test262Error("unexpected: " + baseText.replace(frameRx, foldRows));
}
function foldRows(x) {
  return arguments[2] + arguments[1];
}
"# = false := by kernel_rfl
theorem excluded_update : admitted r#"var baseText = "q8/w3";
var frameRx = /([a-z])([0-9])/;
if (baseText.replace(frameRx, foldRows) !== "8q/w3") {
  throw new Test262Error("unexpected: " + baseText.replace(frameRx, foldRows));
}
function foldRows() {
  return arguments[2]++ + arguments[1];
}
"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var baseText = "q8/w3";
var frameRx = /([a-z])([0-9])/;
if (baseText.replace(frameRx, foldRows) !== "8q/w3") {
  throw new Test262Error("unexpected: " + baseText.replace(frameRx, foldRows));
}
function foldRows() {
  return arguments[2] + arguments[1];
}
foldRows();"# = false := by kernel_rfl
theorem excluded_name : admitted r#"var baseText = "q8/w3";
var frameRx = /([a-z])([0-9])/;
if (baseText.replace(frameRx, arguments) !== "8q/w3") {
  throw new Test262Error("unexpected: " + baseText.replace(frameRx, arguments));
}
function arguments() {
  return arguments[2] + arguments[1];
}
"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringPatternCallback.Boundary.excluded_missing
#print axioms JsProof.Test262.StringPatternCallback.Boundary.excluded_declaration
#print axioms JsProof.Test262.StringPatternCallback.Boundary.excluded_line
#print axioms JsProof.Test262.StringPatternCallback.Boundary.excluded_formal
#print axioms JsProof.Test262.StringPatternCallback.Boundary.excluded_update
#print axioms JsProof.Test262.StringPatternCallback.Boundary.excluded_trailing
#print axioms JsProof.Test262.StringPatternCallback.Boundary.excluded_name

end JsProof.Test262.StringPatternCallback.Boundary
