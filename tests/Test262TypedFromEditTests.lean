import Test262Reflexivity
import Test262TypedFromEdit

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedFromEdit.Checks
open Objects

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify

def source (arg : String) (len : String) :=
  "let ab=new ArrayBuffer(2);let target=new Int8Array(ab);let values=" ++ arg ++
  ";let result=Int32Array.from.call(function(){return target;},values,v=>{" ++
  "if(v===7){$DETACHBUFFER(ab);}return v+8;});assert.sameValue(result,target);" ++
  "assert.sameValue(result.length," ++ len ++ ");"

example : accepts (source "new Int8Array([7,1])" "0") = true := by kernel_rfl
example : accepts (source "[7,3]" "2") = false := by kernel_rfl
example : accepts (source "[7,3]" "0") = true := by kernel_rfl
example : accepts (source "[1,3]" "0") = false := by kernel_rfl
example : accepts (source "[7,3]" "0);other(") = false := by kernel_rfl
example : inputs ⟨2,some 4,.same,[7,3],3,8,none,0,none⟩ = false := by kernel_rfl

#print axioms JsProof.Test262.TypedFromEdit.passBoth
#print axioms JsProof.Test262.TypedFromEdit.committed
#print axioms JsProof.Test262.TypedFromEdit.changed_at
#print axioms JsProof.Test262.TypedFromEdit.unchanged_after_cut
end JsProof.Test262.TypedFromEdit.Checks
