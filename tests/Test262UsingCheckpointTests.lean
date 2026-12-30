import Test262Reflexivity
import Test262UsingCheckpoint

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.UsingCheckpoint.Checks
open Objects Values






example : verify ⟨true,[true,true,true]⟩ = true := by kernel_rfl
example : verify ⟨true,[true,true,false]⟩ = false := by kernel_rfl
example : verify ⟨false,[true,true,true,false]⟩ = true := by kernel_rfl
example : verify ⟨false,[true,true,false,false]⟩ = false := by kernel_rfl
example : verify ⟨false,[true,true,true,true]⟩ = false := by kernel_rfl
example : resolve (.jump "another") = none := by kernel_rfl

def entered (s : String) :=
  match lexAll s with
  | .ok ts => (Read.inner true ts).isSome
  | _ => false

def exampleBlock (b : String) :=
  "async function f(){" ++ Read.first ++ "=" ++ Read.clock ++ ";outer:{" ++
  Read.preceding ++ "=" ++ Read.clock ++ ";if(BREAK_EARLY)break" ++ b ++
  "outer;await using _=null;}" ++ Read.last ++ "=" ++ Read.clock ++ ";}"

example : entered (exampleBlock " ") = true := by kernel_rfl
example : entered (exampleBlock "/*\n*/") = false := by kernel_rfl
#print axioms JsProof.Test262.UsingCheckpoint.passBoth
#print axioms JsProof.Test262.UsingCheckpoint.semantic
#print axioms JsProof.Test262.UsingCheckpoint.instrumented
end JsProof.Test262.UsingCheckpoint.Checks
