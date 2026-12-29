import Test262Reflexivity
import Test262UsingSuspend

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.UsingSuspend.Checks
open Objects Values



example : verify ⟨false,.sync,false,false,true⟩ = true := by kernel_rfl
example : verify ⟨true,.sync,false,false,true⟩ = true := by kernel_rfl
example : verify ⟨true,.async,false,false,true⟩ = true := by kernel_rfl
example : verify ⟨true,.async,true,false,true⟩ = false := by kernel_rfl
example : verify ⟨true,.sync,false,true,true⟩ = false := by kernel_rfl
example : verify ⟨false,.sync,false,false,false⟩ = false := by kernel_rfl

def latchSyntax (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (Read.gateDef first ts).isSome
  | _ => false

def ctor := "var releaseF1;var suspendFPromise1=new Promise(function(resolve){"
example : latchSyntax (ctor ++ "releaseF1=resolve;});") = true := by kernel_rfl
example : latchSyntax (ctor ++ "releaseBody=resolve;});") = false := by kernel_rfl
example : latchSyntax (ctor ++ "releaseF1=resolve();});") = false := by kernel_rfl

#print axioms JsProof.Test262.UsingSuspend.passBoth
#print axioms JsProof.Test262.UsingSuspend.invoked
end JsProof.Test262.UsingSuspend.Checks
