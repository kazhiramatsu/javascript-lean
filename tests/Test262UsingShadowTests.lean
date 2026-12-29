import Test262Reflexivity
import Test262UsingShadow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.UsingShadow.Checks
open Objects Values



def regular : Slots Name := ⟨.outerX,.outerY,.innerX,.innerY⟩
def swapped : Slots Name := ⟨.outerX,.innerY,.innerX,.outerY⟩

example : verify false ⟨false,regular,regular⟩ = true := by kernel_rfl
example : verify true ⟨true,regular,regular⟩ = true := by kernel_rfl
example : verify true ⟨true,regular,swapped⟩ = false := by kernel_rfl
example : verify false ⟨false,swapped,regular⟩ = false := by kernel_rfl
example : verify false ⟨false,swapped,swapped⟩ = true := by kernel_rfl

def touches (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (Read.loopBody ts).isSome
  | _ => false

example : touches "i<1;i++){" = true := by kernel_rfl
example : touches "i<1;i/*\n*/++){" = false := by kernel_rfl
example : touches "i<1;i+=1){" = false := by kernel_rfl

#print axioms JsProof.Test262.UsingShadow.passBoth
end JsProof.Test262.UsingShadow.Checks
