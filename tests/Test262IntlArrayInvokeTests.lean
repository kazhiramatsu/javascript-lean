import Test262Reflexivity
import Test262IntlArrayInvoke

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlArrayInvoke.Checks
open Objects Values
open GeneratorMeta (ascii)
open ArrayLocaleElements.Args (Arg)
def attempt (xs ys : List Arg) := verify ⟨[⟨ascii "exercise",xs,ys⟩]⟩

example : attempt [] [.missing,.missing] = true := by kernel_rfl
example : attempt [] [] = false := by kernel_rfl
example : attempt [.unique,.missing,.unique] [.unique,.missing] = true := by kernel_rfl
example : attempt [.unique,.missing,.unique] [.unique,.missing,.unique] = false := by kernel_rfl
example : attempt [.unique] [.label (ascii "object"),.missing] = false := by kernel_rfl
example : attempt [.unique,.missing] [.missing,.unique] = false := by kernel_rfl
example : verify ⟨[]⟩ = false := by kernel_rfl

def sample (gap : String) :=
  match lexAll ("for(const{label,args,expectedArgs}of testCases){" ++
    "const spy={toLocaleString(...receivedArgs){assert.compareArray(receivedArgs,expectedArgs,`x${label}`);return" ++
    gap ++ "'ok';}};assert.sameValue([spy].toLocaleString(...args),'ok');}") with
  | .error _ => false
  | .ok ts => (Read.spy ts).isSome

example : sample " " = true := by kernel_rfl
example : sample "\n" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlArrayInvoke.passBoth
end JsProof.Test262.IntlArrayInvoke.Checks
