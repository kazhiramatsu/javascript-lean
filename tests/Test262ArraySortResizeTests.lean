import Test262Reflexivity
import Test262ArraySortResizeStage

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArraySortResize.Checks
open Objects Values
open TypedSortResize (Order Context Script Command)



example : (readPiece "Array.prototype.sort.call(lengthTracking,OddBeforeEvenComparison);").isSome =
    true := by kernel_rfl
example : (readPiece "Array.prototype.sort.call(lengthTracking);").isSome = true := by kernel_rfl

example : (readPiece "function OddBeforeEvenComparison(a,b){a=Number(a);b=Number(b);if(a%2==1&&b%2==0){return\n-1;}if(a%2==0&&b%2==1){return 1;}if(a<b){return -1;}if(a>b){return 1;}return 0;}").isSome = false := by kernel_rfl

open TypedArrays.NatSort
def context : Context := ⟨⟨4,⟨⟨0,some 4⟩,⟨2,some 2⟩,⟨0,none⟩,⟨2,none⟩⟩⟩,true,false⟩
def check (xs : List Nat) := Command.check (xs.map (fun x => Datum.number (.ofNat x)))
def program (how : Order) (xs : List Nat) : Script :=
  ⟨context,[.seed,.sort .offset how false,check xs]⟩
example : verify (program .standard [10,8,4,6]) = true := by kernel_rfl
example : verify (program .standard [4,6,8,10]) = false := by kernel_rfl
example : verify (program .oddFirst [10,8,4,6]) = false := by kernel_rfl
example : verify ⟨context,[.resize 7,.seed,.sort .fixed .standard false,check []]⟩ =
    false := by kernel_rfl
example : sort Order.oddFirst.grade [8,8,7,7,5,8,0] = [5,7,7,0,8,8,8] := by kernel_rfl

example : verify ⟨context,[.seed,.sort .fixed .standard false,check [10,4,6,8]]⟩ =
    true := by kernel_rfl
example : verify ⟨context,[.seed,.resize 3,.sort .fixed .standard false,check [10,8,6]]⟩ =
    true := by kernel_rfl
example : verify ⟨context,[.seed,.resize 3,.sort .fixed .standard true,check [10,8,6]]⟩ =
    false := by kernel_rfl
example : (readPiece "fixedLength.sort();").isSome = false := by kernel_rfl
example : byText (.primitive (.big 10)) (.primitive (.big 4)) = some (-1) := by kernel_rfl
example : byText (.primitive (.big 1)) (.primitive (.big 10)) = some (-1) := by kernel_rfl
example : byText (.primitive (.big 10)) (.primitive (.big 10)) = some 0 := by kernel_rfl

#print axioms JsProof.Test262.ArraySortResize.ordered
#print axioms JsProof.Test262.ArraySortResize.outside
#print axioms JsProof.Test262.ArraySortResize.executes
#print axioms JsProof.Test262.ArraySortResize.transition
#print axioms JsProof.Test262.ArraySortResize.Staged.passBoth
#print axioms JsProof.Test262.ArraySortResize.passBoth
end JsProof.Test262.ArraySortResize.Checks
