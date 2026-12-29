import Test262Reflexivity
import Test262UsingAborted

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.UsingAborted.Checks
open Objects Values


example : verify false ⟨false,.sync,true,true⟩ = true := by kernel_rfl
example : verify true ⟨true,.sync,false,true⟩ = true := by kernel_rfl
example : verify true ⟨true,.async,true,true⟩ = true := by kernel_rfl
example : verify true ⟨true,.async,true,false⟩ = false := by kernel_rfl
example : verify true ⟨false,.sync,false,true⟩ = false := by kernel_rfl

def valid (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (Read.declaration true ts).any fun p => p.1 && p.2.isEmpty
  | _ => false

def head := "var i=0;for(await using _1=resource,_2=getResource();"
example : valid (head ++ "i<1;i++){}") = true := by kernel_rfl
example : valid (head ++ "i<=1;i++){}") = false := by kernel_rfl
example : valid (head ++ "i<1;i/*\n*/++){}") = false := by kernel_rfl
example : valid (head ++ "i<1;i++){break;}") = false := by kernel_rfl
example : valid "var i=0;for(await using\n_1=resource,_2=getResource();i<1;i++){}" =
    false := by kernel_rfl

#print axioms JsProof.Test262.UsingAborted.passBoth
#print axioms JsProof.Test262.UsingAborted.consumed
end JsProof.Test262.UsingAborted.Checks
