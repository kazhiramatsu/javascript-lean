import Test262Reflexivity
import Test262UsingConstant

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.UsingConstant.Checks
open Objects Values



example : verify false ⟨false,false⟩ = true := by kernel_rfl
example : verify false ⟨false,true⟩ = true := by kernel_rfl
example : verify true ⟨true,false⟩ = true := by kernel_rfl
example : verify true ⟨true,true⟩ = true := by kernel_rfl
example : verify false ⟨true,false⟩ = false := by kernel_rfl

def accepts (a : Bool) (src : String) : Bool :=
  match lexAll src with
  | .ok ts =>
    ((Read.head a ts).bind Read.loop).any fun r => r.2.isEmpty
  | .error _ => false

example : accepts true "for(await using x of [null]) {x={ [Symbol.dispose](){} };}" = true := by kernel_rfl
example : accepts false "for(using i=null;i===null;i={[Symbol.dispose](){}}){}" = true := by kernel_rfl
example : accepts true "for(await\nusing x of [null]) {x={ [Symbol.dispose](){} };}" = false := by kernel_rfl
example : accepts false "for(using i=null;i===null;j={[Symbol.dispose](){}}){}" = false := by kernel_rfl
example : accepts false "for(using i=null;i===false;i={[Symbol.dispose](){}}){}" = false := by kernel_rfl
example : accepts true "for(await using x of [null]) {x={ [Symbol.asyncDispose](){} };}" = false := by kernel_rfl
example (e : Nat) : Resources.next (cursor true e) ≠ .done (.error (.object e)) := by
  rw [(wait_once e).1]
  intro bad
  cases bad

#print axioms JsProof.Test262.UsingConstant.passBoth
end JsProof.Test262.UsingConstant.Checks
