import Test262Reflexivity
import Test262UsingThen

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.UsingThen.Checks
open Objects Values


example : verify ⟨.resolve false⟩ = true := rfl
example : verify ⟨.resolve true⟩ = true := rfl
example : verify ⟨.idle⟩ = false := suspended.2.2.2.2
example : verify ⟨.raise⟩ = false := rejected.2.2.2

def classify (s : String) : Option Bool :=
  match lexAll s with
  | .ok ts => (parse ts).map verify
  | _ => none

def specimen (response : String) (gap : String := " ") :=
  "asyncTest(async function(){var resource = {[Symbol.asyncDispose](){return" ++
    gap ++ "{then(resolve){" ++ response ++ "}};}};{await using _=resource;}});"

example : classify (specimen "resolve(undefined);") = some true := by kernel_rfl
example : classify (specimen "") = some false := by kernel_rfl
example : classify (specimen "throw true;") = some false := by kernel_rfl
example : classify (specimen "throw\ntrue;") = none := by kernel_rfl
example : classify (specimen "resolve(undefined);" "/*\n*/") = none := by kernel_rfl
example : classify (specimen "forgotten();") = none := by kernel_rfl
example : classify (specimen "resolve(1);") = none := by kernel_rfl

#print axioms JsProof.Test262.UsingThen.complete_iff
#print axioms JsProof.Test262.UsingThen.passBoth
end JsProof.Test262.UsingThen.Checks
