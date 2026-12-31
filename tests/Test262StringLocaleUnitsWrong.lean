import Test262StringLocaleUnits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleUnits.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringLocaleUnits.lexAll s | none
  let c ← StringLocaleUnits.parse ts
  return StringLocaleUnits.check c

theorem wrong_guard : checked r#"var str1='c'; var str2='F';
if (str1.localeCompare(str2) === -str2.localeCompare(str1)) {
  throw new Test262Error('result: ' + str1.localeCompare(str2));
}"# = some false := by kernel_rfl
theorem wrong_equal : checked r#"var str1='c'; var str2='c';
if (str1.localeCompare(str2) === -str2.localeCompare(str1)) {
  throw new Test262Error('result: ' + str1.localeCompare(str2));
}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleUnits.Wrong.wrong_guard
#print axioms JsProof.Test262.StringLocaleUnits.Wrong.wrong_equal

end JsProof.Test262.StringLocaleUnits.Wrong
