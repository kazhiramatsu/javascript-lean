import Test262Reflexivity
import Test262ArraySortDeleteStage

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArraySortDelete.Checks
open Objects Values
open Assignments (ascii)
def exampleData : Program :=
  ⟨256,View.results true,Spy.keys,Spy.keys,[.undef,.undef],ascii "0",false,Ordinary.expected⟩
example : verify exampleData = true := by kernel_rfl
example : verify {exampleData with key := ascii "length"} = false := by kernel_rfl
example : verify {exampleData with bound := 4} = false := by kernel_rfl
example : verify {exampleData with tracked := View.results false} = false := by kernel_rfl
example : verify {exampleData with deletes := Spy.keys.reverse} = false := by kernel_rfl
example : verify {exampleData with inHoles := true} = false := by kernel_rfl
example : verify {exampleData with ordinary := [.number (.ofNat 1),.number (.ofNat 2),.undef]} =
    false := by kernel_rfl
example : (readPiece "assert.compareArray(arr,[9,3,-8],'different');").isSome = true := by kernel_rfl
example : (readPiece "assert.compareArray(arr,[9,3,-8],'different')").isSome = false := by kernel_rfl
example : (readPiece "assert.compareArray(arr,[9,3,-8],'different');bad()").isSome = false := by kernel_rfl

#print axioms JsProof.Test262.ArraySortDelete.Staged.passBoth
#print axioms JsProof.Test262.ArraySortDelete.exhaustive
#print axioms JsProof.Test262.ArraySortDelete.View.all_permutations
#print axioms JsProof.Test262.ArraySortDelete.Ordinary.all_permutations
#print axioms JsProof.Test262.ArraySortDelete.View.order_matters
#print axioms JsProof.Test262.ArraySortDelete.Ordinary.order_matters
#print axioms JsProof.Test262.ArraySortDelete.Spy.sorted
end JsProof.Test262.ArraySortDelete.Checks
