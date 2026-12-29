import Test262Reflexivity
import Test262ArraySparseExit

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArraySparseExit.Checks
open Objects Values



def accepts (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false


def prefixFlip (name : String) :=
  "function StopReverse() {} var arrayLike={get 0() {throw new " ++ name ++ "();}, length:2**53+5};"

def invokeFlip :=
  "assert.throws(StopReverse,function(){Array.prototype.reverse.call(arrayLike);});"

def prefixMove :=
  "function StopUnshift(){}var arrayLike={9007199254740985:'x',get 9007199254740984(){throw new StopUnshift();},length:2**53-6};" ++
  "assert.throws(StopUnshift,function(){Array.prototype.unshift.call(arrayLike,null);});"

example : accepts (prefixFlip "StopReverse" ++ invokeFlip) = true := by kernel_rfl
example : accepts (prefixFlip "Other" ++ invokeFlip) = false := by kernel_rfl
example : accepts (prefixMove ++ "assert.sameValue(arrayLike[9007199254740986],'x');") = true := by kernel_rfl
example : accepts (prefixMove ++ "assert.sameValue(9007199254740986 in arrayLike,false);") = false := by kernel_rfl
example : accepts ("function StopReverse(){}var arrayLike={0:'A',length:2**53+6};" ++ invokeFlip) = false := by kernel_rfl
example : accepts ("function StopReverse(){}var arrayLike={get 0(){throw\nnew StopReverse();},length:2**53};" ++ invokeFlip) = false := by kernel_rfl
example : accepts ("function StopReverse(){}var arrayLike={get 0(){throw new Test262Error('early');},length:2**53};" ++ invokeFlip) = false := by kernel_rfl

#print axioms JsProof.Test262.ArraySparseExit.passBoth
#print axioms JsProof.Objects.ArraySparseExit.reverse
#print axioms JsProof.Objects.ArraySparseExit.unshift
#print axioms JsProof.Objects.ArraySparseExit.cut
end JsProof.Test262.ArraySparseExit.Checks
