import Test262Reflexivity
import Test262ArrayShorten

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArrayShorten.Checks
open Objects Values



def accepts (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false


def setup := "function longDenseArray(){var a=[0];for(var i=0;i<8;i++){a[i]=i;}return a;}" ++
  "function shorten(){currArray.length=2;return 5;}"
def empty := "var array=[];array.length=2;var currArray=longDenseArray();" ++
  "assert.compareArray(currArray.copyWithin(0,{valueOf:shorten}),array);"
def inherited := "currArray=longDenseArray();Object.setPrototypeOf(currArray,longDenseArray());" ++
  "var array2=longDenseArray();array2.length=2;for(var i=0;i<3;i++){" ++
  "array2[i]=Object.getPrototypeOf(currArray)[i+5];}" ++
  "assert.compareArray(currArray.copyWithin(0,{valueOf:shorten}),array2,'inherited');"

example : accepts (setup ++ empty ++ inherited) = true := by kernel_rfl
example : accepts (setup ++ empty ++ ";") = false := by kernel_rfl
example : trial ⟨8,2,5⟩ ⟨.inherited ⟨3,0,4⟩,2,0⟩ = false := by kernel_rfl

-- The copy reaches a missing source index after the first transfer.
-- Deleting a non-existing target does not extend the destination.
def copied := "function longDenseArray(){var a=[0];for(var i=0;i<8;i++){a[i]=i;}return a;}" ++
  "function shorten(){currArray.length=2;return 1;}" ++
  "var array=longDenseArray();array.length=2;for(var i=0;i<1;i++){array[i+6]=array[i+1];}" ++
  "var currArray=longDenseArray();assert.compareArray(currArray.copyWithin(6,{valueOf:shorten}),array);"
example : accepts copied = true := by kernel_rfl
example : trial ⟨8,2,1⟩ ⟨.localCopy ⟨2,6,1⟩,2,6⟩ = false := by kernel_rfl
example : trial ⟨60,2,1⟩ ⟨.empty,2,0⟩ = false := by kernel_rfl
example : ArraySequence.Read.step [⟨.word "++",0,true⟩] = none := rfl

#print axioms JsProof.Test262.ArrayShorten.passBoth
#print axioms JsProof.Test262.ArrayShorten.saved
#print axioms JsProof.Objects.Arrays.Shorten.inherited
#print axioms JsProof.Objects.Arrays.Shorten.Row.delete
#print axioms JsProof.Objects.Arrays.Shorten.Row.write
end JsProof.Test262.ArrayShorten.Checks
