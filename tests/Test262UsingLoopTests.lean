import Test262Reflexivity
import Test262UsingLoop

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.UsingLoop.Checks
open Objects Values


example : verify false ⟨false,.sync,.classic false true⟩ = true := by kernel_rfl
example : verify true ⟨true,.async,.classic false true⟩ = true := by kernel_rfl
example : verify false ⟨false,.sync,.iterator false false true⟩ = true := by kernel_rfl
example : verify true ⟨true,.sync,.iterator false false true⟩ = true := by kernel_rfl
example : verify true ⟨true,.async,.iterator false false true⟩ = true := by kernel_rfl
example : verify true ⟨true,.async,.iterator false true true⟩ = false := by kernel_rfl
example : verify false ⟨false,.sync,.iterator false false false⟩ = false := by kernel_rfl
example : verify false ⟨false,.sync,.classic true true⟩ = false := by kernel_rfl

def accepts (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (Read.binding true ts).isSome
  | _ => false

example : accepts "for (await using _ of values)" = true := by kernel_rfl
example : accepts "for (await\nusing _ of values)" = false := by kernel_rfl
example : accepts "for (await using\n_ of values)" = false := by kernel_rfl

#print axioms JsProof.Test262.UsingLoop.passBoth
#print axioms JsProof.Test262.UsingLoop.exhausted
end JsProof.Test262.UsingLoop.Checks
