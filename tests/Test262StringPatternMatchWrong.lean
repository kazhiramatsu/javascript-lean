import Test262StringPatternMatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternMatch.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringPatternMatch.lexAll s | none
  let c ← StringPatternMatch.parse ts
  return StringPatternMatch.check c

theorem cursor : checked r#"var wanted=["3","4"];
var textVal = "s33t";
if (textVal.match(/\d/g).length !== 2) {
  throw new Test262Error("mismatch: " + textVal.match(/\d/g).length);
}
for (var idx=0; idx<wanted.length; idx++) {
  if (textVal.match(/\d/g)[idx] !== wanted[idx]) {
  throw new Test262Error("bad row " + idx + ": " + textVal.match(/\d/g)[idx]);
}
}
"# = some false := by kernel_rfl
theorem missingValue : checked r#"var textVal = "t4";
if (textVal.match(/([\d]{1})([-\ ]?[\d]{1})?$/)[2] !== "") {
  throw new Test262Error("mismatch: " + textVal.match(/([\d]{1})([-\ ]?[\d]{1})?$/)[2]);
}
if (textVal.match(/([\d]{1})([-\ ]?[\d]{1})?$/).index !== 1) {
  throw new Test262Error("mismatch: " + textVal.match(/([\d]{1})([-\ ]?[\d]{1})?$/).index);
}
"# = some false := by kernel_rfl
theorem start : checked r#"var textVal = "t4";
if (textVal.match(/([\d]{1})([-\ ]?[\d]{1})?$/)[2] !== void 0) {
  throw new Test262Error("mismatch: " + textVal.match(/([\d]{1})([-\ ]?[\d]{1})?$/)[2]);
}
if (textVal.match(/([\d]{1})([-\ ]?[\d]{1})?$/).index !== 0) {
  throw new Test262Error("mismatch: " + textVal.match(/([\d]{1})([-\ ]?[\d]{1})?$/).index);
}
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringPatternMatch.Wrong.cursor
#print axioms JsProof.Test262.StringPatternMatch.Wrong.missingValue
#print axioms JsProof.Test262.StringPatternMatch.Wrong.start

end JsProof.Test262.StringPatternMatch.Wrong
