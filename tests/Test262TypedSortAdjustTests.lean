import Test262Reflexivity
import Test262TypedSortAdjust

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSortAdjust.Checks
open Objects Values
open GeneratorMeta (num)



def accepts (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | .error _ => false




def body (ret arr : String) :=
  "function ResizeAndCompare(rab,resizeTo){return" ++ ret ++ "(a,b)" ++ arr ++ "=>{"
  ++ "rab.resize(resizeTo);if(a<b){return -1;}if(a>b){return 1;}return 0;}}"

def reads (s : String) :=
  match lexAll s with
  | .ok ts => (Read.compareFn ts).any List.isEmpty
  | _ => false

def exampleGrow (ys : List Nat) :=
  Program.mk ⟨6,.exactArray (data [7,8,9,10,0,0])⟩ ⟨6,.exactArray (data ys)⟩
def exampleShrink (i j : Nat) :=
  Program.mk ⟨2,.exactArray (data [10,9])⟩ ⟨2,.members 2 (data source) i (data source) j⟩

example : reads (body "  " "/*ok*/") = true := by kernel_rfl
example : reads (body "/*\n*/" "") = false := by kernel_rfl
example : reads (body " " "\n") = false := by kernel_rfl
example : verify (exampleGrow [7,8,9,10,0,0]) = true := by kernel_rfl
example : verify (exampleGrow [7,8,9,10]) = false := by kernel_rfl
example : verify (exampleShrink 0 1) = true := by kernel_rfl
example : verify (exampleShrink 1 2) = false := by kernel_rfl

example : relation (num 7) (num 8) = some (-1) := by kernel_rfl
example : relation (.primitive (.big 9)) (.primitive (.big 7)) = some 1 := rfl
example : relation (num 9) (num 9) = some 0 := by kernel_rfl
example (big : Bool) : Compatible 2 big source :=
  ⟨List.Perm.refl _,by intro h;cases h⟩
example (big : Bool) : ¬ Compatible 6 big source := by
  intro no;cases ordered no

#print axioms JsProof.Test262.TypedSortAdjust.steps
#print axioms JsProof.Test262.TypedSortAdjust.ordered
#print axioms JsProof.Test262.TypedSortAdjust.inspect
#print axioms JsProof.Test262.TypedSortAdjust.ignored
#print axioms JsProof.Test262.TypedSortAdjust.verified
#print axioms JsProof.Test262.TypedSortAdjust.passBoth

end JsProof.Test262.TypedSortAdjust.Checks
