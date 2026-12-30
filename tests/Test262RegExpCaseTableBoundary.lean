import Test262RegExpCaseTable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCaseTable.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpCaseTable.lexAll s | return false
  return (RegExpCaseTable.parse ts).isSome

theorem excluded_duplicate : admitted r#"var casesList = [["b","B","b"],];
for (var [left,left,right] of casesList) {
  assert.sameValue(new RegExp(left, "i").test(middle), true);
  assert.sameValue(new RegExp(middle, "i").test(right), true);
}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var casesList = [["b","B","b"],];
for (var [left,middle,RegExp] of casesList) {
  assert.sameValue(new RegExp(left, "i").test(middle), true);
  assert.sameValue(new RegExp(middle, "i").test(right), true);
}"# = false := by kernel_rfl
theorem excluded_foreign : admitted r#"var casesList = [["b","B","b"],];
for (var [left,middle,right] of alt) {
  assert.sameValue(new RegExp(left, "i").test(middle), true);
  assert.sameValue(new RegExp(middle, "i").test(right), true);
}"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var casesList = [["b","B","b"],];
for (var [left,middle,right] of casesList) {
  assert.sameValue(new RegExp(left, "i").test(middle), true);
  assert.sameValue(new RegExp(middle, "i").test(unit), true);
}"# = false := by kernel_rfl
theorem excluded_punctuation : admitted r#"var casesList = [[".","B","b"],];
for (var [left,middle,right] of casesList) {
  assert.sameValue(new RegExp(left, "i").test(middle), true);
  assert.sameValue(new RegExp(middle, "i").test(right), true);
}"# = false := by kernel_rfl
theorem excluded_hidden : admitted r#"var casesList = [["b","B","b"],];
for (var [left,middle,right] of casesList) {
  assert.sameValue(new RegExp(left, "i").test(middle), true);
  assert.sameValue(new RegExp(middle, "i").test(right), true);
}
print("a");"# = false := by kernel_rfl
theorem excluded_mutation : admitted r#"var casesList = [["b","B","b"],];
for (var [left,middle,right] of casesList) { casesList.pop();
  assert.sameValue(new RegExp(left, "i").test(middle), true);
  assert.sameValue(new RegExp(middle, "i").test(right), true);
}"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpCaseTable.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpCaseTable.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCaseTable.Boundary.excluded_foreign
#print axioms JsProof.Test262.RegExpCaseTable.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpCaseTable.Boundary.excluded_punctuation
#print axioms JsProof.Test262.RegExpCaseTable.Boundary.excluded_hidden
#print axioms JsProof.Test262.RegExpCaseTable.Boundary.excluded_mutation

end JsProof.Test262.RegExpCaseTable.Boundary
