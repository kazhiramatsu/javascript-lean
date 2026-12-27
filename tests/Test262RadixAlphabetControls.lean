import Test262RadixAlphabetRead
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.NumberRadix.Alphabet.Controls

theorem middle : probe r#"for(let r=14;r<=16;r++){for(let j=11;j<r;j++){assert.sameValue(j.toString(r),String.fromCharCode(j+87));}}"# = some true := by kernel_rfl

theorem changed : probe r#"for(let r=14;r<=16;r++){for(let j=11;j<r;j++){assert.sameValue(j.toString(r),String.fromCharCode(j+88));}}"# = some false := by kernel_rfl

theorem single : probe r#"for(let r=16;r<=16;r++){for(let j=15;j<r;j++){assert.sameValue(j.toString(r),String.fromCharCode(j+87));}}"# = some true := by kernel_rfl

theorem last : probe r#"for(let r=36;r<=36;r++){for(let j=35;j<r;j++){assert.sameValue(j.toString(r),String.fromCharCode(j+87));}}"# = some true := by kernel_rfl

theorem low : probe r#"for(let r=11;r<=11;r++){for(let j=10;j<r;j++){assert.sameValue(j.toString(r),String.fromCharCode(j+87));}}"# = some true := by kernel_rfl

end JsProof.Test262.NumberRadix.Alphabet.Controls

#print axioms JsProof.Test262.NumberRadix.Alphabet.Controls.middle
#print axioms JsProof.Test262.NumberRadix.Alphabet.Controls.changed
#print axioms JsProof.Test262.NumberRadix.Alphabet.Controls.single
#print axioms JsProof.Test262.NumberRadix.Alphabet.Controls.last
#print axioms JsProof.Test262.NumberRadix.Alphabet.Controls.low
