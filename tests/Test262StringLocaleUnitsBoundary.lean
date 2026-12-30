import Test262StringLocaleUnits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleUnits.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringLocaleUnits.lexAll s | return false
  return (StringLocaleUnits.parse ts).isSome

theorem excluded_sign : admitted r#"var str1='c'; var str2='F';
if (str1.localeCompare(str2) !== str2.localeCompare(str1)) {
  throw new Test262Error('result: ' + str1.localeCompare(str2));
}"# = false := by kernel_rfl
theorem excluded_other : admitted r#"var str1='c'; var str2='F';
if (str1.localeCompare(str2) !== -str2.localeCompare(str2)) {
  throw new Test262Error('result: ' + str1.localeCompare(str2));
}"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var thisValues=['c','東京','undefined'];
var i; for(i=0;i<thisValues.length;i++){
  var thisValue=thisValues[i];
  if(thisValue.localeCompare(0) !== thisValue.localeCompare(undefined)){
    throw new Test262Error('first');
  }
  if(thisValue.localeCompare(undefined) !== thisValue.localeCompare("undefined")){
    throw new Test262Error('other \"input\"');
  }
}"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"var thisValues=['c','東京','undefined'];
var i; for(i=0;i<thisValues.length;i++){
  var thisValue=thisValues[i];
  if(thisValue.localeCompare() !== thisValue.localeCompare(undefined)){
    throw new Test262Error('first');
  }
  if(thisValue.localeCompare(undefined) !== thisValue.localeCompare("undefined")){
    throw new Test262Error('other \"input\"');
  }
}i++;"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"var thisValues=['c','東京','undefined'];
var i; for(i=0;i<thisValues.length;i++){
  var thisValue=thisValues[i];
  if(thisValue.localeCompare() !== thisValue.localeCompare(null)){
    throw new Test262Error('first');
  }
  if(thisValue.localeCompare(undefined) !== thisValue.localeCompare("undefined")){
    throw new Test262Error('other \"input\"');
  }
}"# = false := by kernel_rfl
theorem excluded_ill_typed : admitted r#"var thisValues=['c','東京','undefined'];
var i; for(i=0;i<thisValues.length;i++){
  var thisValue=thisValues[i];
  if(thisValue.localeCompare() !== thisValue.localeCompare(undefined)){
    throw new Test262Error('first');
  }
  if(thisValue.localeCompare(undefined) !== thisValue.localeCompare("UNDEFINED")){
    throw new Test262Error('other \"input\"');
  }
}"# = false := by kernel_rfl
theorem excluded_repeated : admitted r#"var thisValues=['c','東京','undefined'];
var i; for(i=0;i<thisValues.length;++i){
  var thisValue=thisValues[i];
  if(thisValue.localeCompare() !== thisValue.localeCompare(undefined)){
    throw new Test262Error('first');
  }
  if(thisValue.localeCompare(undefined) !== thisValue.localeCompare("undefined")){
    throw new Test262Error('other \"input\"');
  }
}"# = false := by kernel_rfl
theorem excluded_split : admitted r#"var thisValues=['c','東京','undefined'];
var i; for(i=0;i<thisValues.length;i + +){
  var thisValue=thisValues[i];
  if(thisValue.localeCompare() !== thisValue.localeCompare(undefined)){
    throw new Test262Error('first');
  }
  if(thisValue.localeCompare(undefined) !== thisValue.localeCompare("undefined")){
    throw new Test262Error('other \"input\"');
  }
}"# = false := by kernel_rfl
theorem excluded_unrelated : admitted r#"var str1='c'; var str2='F';
if (str1.localeCompare(str2) !== -str2.localeCompare(str1)) {
  throw new TypeError('result: ' + str1.localeCompare(str2));
}"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleUnits.Boundary.excluded_sign
#print axioms JsProof.Test262.StringLocaleUnits.Boundary.excluded_other
#print axioms JsProof.Test262.StringLocaleUnits.Boundary.excluded_extra
#print axioms JsProof.Test262.StringLocaleUnits.Boundary.excluded_tail
#print axioms JsProof.Test262.StringLocaleUnits.Boundary.excluded_receiver
#print axioms JsProof.Test262.StringLocaleUnits.Boundary.excluded_ill_typed
#print axioms JsProof.Test262.StringLocaleUnits.Boundary.excluded_repeated
#print axioms JsProof.Test262.StringLocaleUnits.Boundary.excluded_split
#print axioms JsProof.Test262.StringLocaleUnits.Boundary.excluded_unrelated

end JsProof.Test262.StringLocaleUnits.Boundary
