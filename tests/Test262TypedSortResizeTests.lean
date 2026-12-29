import Test262Reflexivity
import Test262TypedSortResizeStage

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSortResize.Checks
open Objects Values



def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify

def sample := "for(let ctor of ctors){\nconst rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);\nconst fixedLength=new ctor(rab,0,2);\nconst fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);\nconst lengthTracking=new ctor(rab,0);\nconst lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);\nconst taFull=new ctor(rab,0);\nfunction WriteUnsortedData(){for(let i=0;i<taFull.length;++i){taFull[i]=MayNeedBigInt(taFull,10-i);}}\nfunction OddBeforeEvenComparison(a,b){\na=Number(a);b=Number(b);\nif(a%2==1&&b%2==0){return -1;}\nif(a%2==0&&b%2==1){return 1;}\nif(a<b){return -1;}if(a>b){return 1;}return 0;\n}\nWriteUnsortedData();\nlengthTracking.sort(OddBeforeEvenComparison);\nassert.compareArray(ToNumbers(taFull),[9,8,10]);\nrab.resize(0);\nassert.throws(TypeError,()=>{fixedLength.sort();});\nlengthTracking.sort();\nassert.compareArray(ToNumbers(taFull),[]);\n}"
example : accepts sample = true := by kernel_rfl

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

#print axioms JsProof.Test262.TypedSortResize.sorted
#print axioms JsProof.Test262.TypedSortResize.put
#print axioms JsProof.Test262.TypedSortResize.seed_loop
#print axioms JsProof.Test262.TypedSortResize.Staged.passBoth
#print axioms JsProof.Test262.TypedSortResize.passBoth
end JsProof.Test262.TypedSortResize.Checks
