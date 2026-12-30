import Test262RegExpCaseTable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCaseTable.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpCaseTable.lexAll s | none
  let c ← RegExpCaseTable.parse ts
  return RegExpCaseTable.check c

theorem mixed : checked r#"var casesList = [["a","A","a"],["Q","q","x"]];
for (var [left,middle,right] of casesList) {
  assert.sameValue(new RegExp(left, "i").test(middle), true);
  assert.sameValue(new RegExp(middle, "i").test(right), true);
}"# = some false := by kernel_rfl
theorem legacy : checked r#"var casesList = [["\u017F","S","s"]];
for (var [left,middle,right] of casesList) {
  assert.sameValue(new RegExp(left, "i").test(middle), true);
  assert.sameValue(new RegExp(middle, "i").test(right), true);
}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpCaseTable.Wrong.mixed
#print axioms JsProof.Test262.RegExpCaseTable.Wrong.legacy

end JsProof.Test262.RegExpCaseTable.Wrong
