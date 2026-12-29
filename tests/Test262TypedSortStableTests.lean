import Test262Reflexivity
import Test262TypedSortStable

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSortStable.Checks
open Objects Values



def accepts (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | .error _ => false

def exampleSource := "const compare=(a,b)=>(a/4|0)-(b/4|0);\ntestWithTypedArrayConstructors((TA,makeCtorArg)=>{\nconst array=Array.from({ length: 8 },(_,i)=>i);\nconst typedArray1=new TA(makeCtorArg(array));\nassert(compareArray(typedArray1.sort(compare),array),'pre-sorted');\narray.reverse();\nconst typedArray2=new TA(makeCtorArg(array));\nassert(compareArray(typedArray2.sort(compare),[3,2,1,0,7,6,5,4,]),'not presorted');\n},null,null,[\"immutable\"]);"
example : accepts exampleSource = true := by kernel_rfl
example : verify ⟨4,[0,1,2,3]⟩ = false := by kernel_rfl
example : verify ⟨4,[3,2,1,0]⟩ = true := by kernel_rfl
example : verify ⟨132,blocks 33⟩ = false := by kernel_rfl
example : value (.ofNat 1) (.ofNat 3) = some (.ofNat 0) := by kernel_rfl
example : value (.ofNat 9) (.ofNat 3) = some (.ofNat 2) := by kernel_rfl
example : cmp (GeneratorMeta.num 2) (GeneratorMeta.num 10) = some (-1) := by kernel_rfl
example : SourceArray.Swaps [0,1,2,3,4] [4,3,2,1,0] := SourceArray.reversed 5

#print axioms JsProof.Test262.TypedSortStable.lossless
#print axioms JsProof.Test262.TypedSortStable.named
#print axioms JsProof.Test262.TypedSortStable.ordered
#print axioms JsProof.Test262.TypedSortStable.generated
#print axioms JsProof.Test262.TypedSortStable.reversed
#print axioms JsProof.Test262.TypedSortStable.both
#print axioms JsProof.Test262.TypedSortStable.passBoth
end JsProof.Test262.TypedSortStable.Checks
