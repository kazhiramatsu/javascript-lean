import Test262RegExpCaseTable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCaseTable.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpCaseTable.lexAll s | none
  let c ← RegExpCaseTable.parse ts
  return RegExpCaseTable.check c

theorem casepairs : checked r#"var casesList = [["\u03c2","\u03c3","\u03a3"],["\u00b5","\u039c","\u03bc"],];
for (var [left,middle,right] of casesList) {
  assert.sameValue(new RegExp(left, "i").test(middle), true);
  assert.sameValue(new RegExp(middle, "i").test(right), true);
}"# = some true := by kernel_rfl
theorem repeated : checked r#"var casesList = [["\u212a","k","K"],["k","\u212a","K"]];
for (var [left,middle,right] of casesList) {
  assert.sameValue(new RegExp(left, "ui").test(middle), true);
  assert.sameValue(new RegExp(middle, "ui").test(right), true);
}"# = some true := by kernel_rfl
theorem sensitive : checked r#"var casesList = [["c","C","C"]];
for (var [left,middle,right] of casesList) {
  assert.sameValue(new RegExp(left, "").test(middle), false);
  assert.sameValue(new RegExp(middle, "").test(right), true);
}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpCaseTable.Ordinary.casepairs
#print axioms JsProof.Test262.RegExpCaseTable.Ordinary.repeated
#print axioms JsProof.Test262.RegExpCaseTable.Ordinary.sensitive

end JsProof.Test262.RegExpCaseTable.Ordinary
