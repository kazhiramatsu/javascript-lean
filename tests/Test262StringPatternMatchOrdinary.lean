import Test262StringPatternMatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternMatch.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringPatternMatch.lexAll s | none
  let c ← StringPatternMatch.parse ts
  return StringPatternMatch.check c

theorem digits : checked r#"var wanted=["3","3"];
var textVal = "s33t";
if (textVal.match(/\d/g).length !== 2) {
  throw new Test262Error("mismatch: " + textVal.match(/\d/g).length);
}
for (var idx=0; idx<wanted.length; idx++) {
  if (textVal.match(/\d/g)[idx] !== wanted[idx]) {
  throw new Test262Error("bad row " + idx + ": " + textVal.match(/\d/g)[idx]);
}
}
"# = some true := by kernel_rfl
theorem optionalPart : checked r#"var textVal = "t4";
if (textVal.match(/([\d]{1})([-\ ]?[\d]{1})?$/)[2] !== void 0) {
  throw new Test262Error("mismatch: " + textVal.match(/([\d]{1})([-\ ]?[\d]{1})?$/)[2]);
}
if (textVal.match(/([\d]{1})([-\ ]?[\d]{1})?$/).index !== 1) {
  throw new Test262Error("mismatch: " + textVal.match(/([\d]{1})([-\ ]?[\d]{1})?$/).index);
}
"# = some true := by kernel_rfl
theorem numberSource : checked r#"var textVal = "s33t";
if (textVal.match(3)[0] !== "3") {
  throw new Test262Error("mismatch: " + textVal.match(3)[0]);
}
if (textVal.match(3).input !== textVal) {
  throw new Test262Error("mismatch: " + textVal.match(3).input);
}
"# = some true := by kernel_rfl
theorem pairs : checked r#"var wanted=["33"];
var textVal = "s33t";
if (textVal.match(/\d{2}/g).length !== wanted.length) {
  throw new Test262Error("mismatch: " + textVal.match(/\d{2}/g).length);
}
if (textVal.match(/\d{2}/g)[0] !== wanted[0]) {
  throw new Test262Error("mismatch: " + textVal.match(/\d{2}/g)[0]);
}
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringPatternMatch.Ordinary.digits
#print axioms JsProof.Test262.StringPatternMatch.Ordinary.optionalPart
#print axioms JsProof.Test262.StringPatternMatch.Ordinary.numberSource
#print axioms JsProof.Test262.StringPatternMatch.Ordinary.pairs

end JsProof.Test262.StringPatternMatch.Ordinary
