import Test262RadixAlphabetRead
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.NumberRadix.Alphabet.Boundary

theorem swapped : probe r#"for(let r=14;r<=16;r++){for(let j=11;j<r;j++){assert.sameValue(j.toString(j),String.fromCharCode(j+87));}}"# = none := by kernel_rfl

theorem offByOne : probe r#"for(let r=14;r<=16;r++){for(let j=11;j<=r;j++){assert.sameValue(j.toString(r),String.fromCharCode(j+87));}}"# = none := by kernel_rfl

theorem split_increment : probe r#"for(let r=14;r<=16;r++){for(let j=11;j<r;j
++){assert.sameValue(j.toString(r),String.fromCharCode(j+87));}}"# = none := by kernel_rfl

theorem duplicate : probe r#"for(let r=14;r<=16;r++){for(let r=11;r<r;r++){assert.sameValue(r.toString(r),String.fromCharCode(r+87));}}"# = none := by kernel_rfl

theorem shadow : probe r#"for(let r=14;r<=16;r++){for(let String=11;String<r;String++){assert.sameValue(String.toString(r),String.fromCharCode(String+87));}}"# = none := by kernel_rfl

theorem decimal : probe r#"for(let r=14;r<=16;r++){for(let j=9;j<r;j++){assert.sameValue(j.toString(r),String.fromCharCode(j+87));}}"# = some false := by kernel_rfl

theorem outside : probe r#"for(let r=14;r<=37;r++){for(let j=11;j<r;j++){assert.sameValue(j.toString(r),String.fromCharCode(j+87));}}"# = some false := by kernel_rfl

theorem empty : probe r#"for(let r=14;r<=16;r++){for(let j=14;j<r;j++){assert.sameValue(j.toString(r),String.fromCharCode(j+87));}}"# = some false := by kernel_rfl

theorem emptyOuter : probe r#"for(let r=17;r<=16;r++){for(let j=11;j<r;j++){assert.sameValue(j.toString(r),String.fromCharCode(j+87));}}"# = some false := by kernel_rfl

theorem tail : probe r#"for(let r=14;r<=16;r++){for(let j=11;j<r;j++){assert.sameValue(j.toString(r),String.fromCharCode(j+87));}}f();"# = none := by kernel_rfl

end JsProof.Test262.NumberRadix.Alphabet.Boundary

#print axioms JsProof.Test262.NumberRadix.Alphabet.Boundary.swapped
#print axioms JsProof.Test262.NumberRadix.Alphabet.Boundary.offByOne
#print axioms JsProof.Test262.NumberRadix.Alphabet.Boundary.split_increment
#print axioms JsProof.Test262.NumberRadix.Alphabet.Boundary.duplicate
#print axioms JsProof.Test262.NumberRadix.Alphabet.Boundary.shadow
#print axioms JsProof.Test262.NumberRadix.Alphabet.Boundary.decimal
#print axioms JsProof.Test262.NumberRadix.Alphabet.Boundary.outside
#print axioms JsProof.Test262.NumberRadix.Alphabet.Boundary.empty
#print axioms JsProof.Test262.NumberRadix.Alphabet.Boundary.emptyOuter
#print axioms JsProof.Test262.NumberRadix.Alphabet.Boundary.tail
