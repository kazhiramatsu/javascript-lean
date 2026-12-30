import Test262StringLocaleUnits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleUnits.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringLocaleUnits.lexAll s | none
  let c ← StringLocaleUnits.parse ts
  return StringLocaleUnits.check c

theorem swapped : checked r#"var str1='c'; var str2='F';
if (str1.localeCompare(str2) !== -str2.localeCompare(str1)) {
  throw new Test262Error('result: ' + str1.localeCompare(str2));
}"# = some true := by kernel_rfl
theorem zeros : checked r#"var str1='c'; var str2='c';
if (str1.localeCompare(str2) !== -str2.localeCompare(str1)) {
  throw new Test262Error('result: ' + str1.localeCompare(str2));
}"# = some true := by kernel_rfl
theorem missing : checked r#"var thisValues=['c','東京','undefined'];
var i; for(i=0;i<thisValues.length;i++){
  var thisValue=thisValues[i];
  if(thisValue.localeCompare() !== thisValue.localeCompare(undefined)){
    throw new Test262Error('first');
  }
  if(thisValue.localeCompare(undefined) !== thisValue.localeCompare("undefined")){
    throw new Test262Error('other \"input\"');
  }
}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleUnits.Ordinary.swapped
#print axioms JsProof.Test262.StringLocaleUnits.Ordinary.zeros
#print axioms JsProof.Test262.StringLocaleUnits.Ordinary.missing

end JsProof.Test262.StringLocaleUnits.Ordinary
