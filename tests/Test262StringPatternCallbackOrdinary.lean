import Test262StringPatternCallback
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternCallback.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringPatternCallback.lexAll s | none
  let c ← StringPatternCallback.parse ts
  return StringPatternCallback.check c

theorem single : checked r#"var baseText = "q8/w3";
var frameRx = /([a-z])([0-9])/;
if (baseText.replace(frameRx, foldRows) !== "8q/w3") {
  throw new Test262Error("unexpected: " + baseText.replace(frameRx, foldRows));
}
function foldRows() {
  return arguments[2] + arguments[1];
}
"# = some true := by kernel_rfl
theorem many : checked r#"var baseText = "d2..e78";
var frameRx = /([a-z]+)([0-9]+)/g;
if (baseText.replace(frameRx, foldRows) !== "2d..78e") {
  throw new Test262Error("unexpected: " + baseText.replace(frameRx, foldRows));
}
function foldRows() {
  return arguments[2] + arguments[1];
}
"# = some true := by kernel_rfl
theorem casePair : checked r#"var baseText = "QR8+x6";
var frameRx = /([a-z]+)([0-9]+)/ig;
if (baseText.replace(frameRx, foldRows) !== "8QR+6x") {
  throw new Test262Error("unexpected: " + baseText.replace(frameRx, foldRows));
}
function foldRows() {
  return arguments[2] + arguments[1];
}
"# = some true := by kernel_rfl
theorem twice : checked r#"var baseText = "p0";
var frameRx = /(p)(0)/;
if (baseText.replace(frameRx, foldRows) !== "00") {
  throw new Test262Error("unexpected: " + baseText.replace(frameRx, foldRows));
}
function foldRows() {
  return arguments[2] + arguments[2];
}
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringPatternCallback.Ordinary.single
#print axioms JsProof.Test262.StringPatternCallback.Ordinary.many
#print axioms JsProof.Test262.StringPatternCallback.Ordinary.casePair
#print axioms JsProof.Test262.StringPatternCallback.Ordinary.twice

end JsProof.Test262.StringPatternCallback.Ordinary
