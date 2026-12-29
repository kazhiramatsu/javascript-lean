import Test262Reflexivity
import Test262TypedNaNCopy

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedNaNCopy.Checks
open Objects Values

example : verify (.duplicate 2 0 0) = true := by kernel_rfl
example : verify (.duplicate 2 1 0) = false := by kernel_rfl
example : verify (.duplicate 2 0 1) = false := by kernel_rfl
example : verify (.duplicate 1 0 0) = false := by kernel_rfl
example : (right 12 .shrunk).view.fixed = none := rfl
example : (right 12 .array).view.fixed = some 12 := rfl
example (h : DataViews.Bytes) : Equal (left 18) (right 18 .resizable) 18
    (afterCopy .float16 .resizable h) := preserved .float16 .resizable h

def compareBoth (s : String) :=
  match lexAll s with
  | .ok t => (Read.compare "a" "b" t).isSome
  | _ => false
example : compareBoth "assert(compareArray(a,b));" = true := by kernel_rfl
example : compareBoth "assert(compareArray(a,a));" = false := by kernel_rfl

#print axioms JsProof.Test262.TypedNaNCopy.passBoth
#print axioms JsProof.Test262.TypedNaNCopy.preserved
#print axioms JsProof.Test262.TypedNaNCopy.sliced
end JsProof.Test262.TypedNaNCopy.Checks
