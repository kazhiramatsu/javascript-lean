import Test262Reflexivity
import Test262TypedSetSameResize

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSetSameResize.Checks
open Objects Values

def n (x : Nat) : Datum := .number (.ofNat x)
def numbers : Program :=
  ⟨.numeric,2,3,[n 5,n 9],[n 5,n 9],⟨3,[n 5,n 9,n 0]⟩,⟨1,[n 5]⟩⟩

def integers : Program :=
  ⟨.big,2,3,[n 5,n 9],[.big 5,.big 9],⟨3,[.big 5,.big 9,.big 0]⟩,⟨1,[.big 5]⟩⟩

example : verify false numbers = true := by kernel_rfl
example : verify true integers = true := by kernel_rfl
example : verify false integers = false := by kernel_rfl
example : verify true {integers with fallback:=integers.initial} = false := by kernel_rfl
example : verify false {numbers with first:=⟨3,[n 5,n 9,n 8]⟩} = false := by kernel_rfl
example : verify false {numbers with last:=⟨1,[n 9]⟩} = false := by kernel_rfl
example : verify false {numbers with maximum:=2} = false := by kernel_rfl

#print axioms JsProof.Test262.TypedSetSameResize.passBoth
#print axioms JsProof.Test262.TypedSetSameResize.first_mismatch
#print axioms JsProof.Objects.TypedArrays.Transfer.Copied.identity
end JsProof.Test262.TypedSetSameResize.Checks
