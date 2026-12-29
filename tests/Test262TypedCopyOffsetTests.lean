import Test262Reflexivity
import Test262TypedCopyOffset

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedCopyOffset.Checks
open Objects Values





def cell (n : Nat) : Datum := .number (Number.ofNat n)
def sample : TypedCopyOffset.Program :=
  ⟨[3,4,5,6].map cell,.copyWithin (.primitive (cell 0)) (.primitive (cell 1)) .undef,
   [5,6,6].map cell,[3,5,6,6].map cell⟩

example : Passed sample := verified (by kernel_rfl)
example : verify {sample with full:=[3,4,5,6].map cell} = false := by kernel_rfl
example : verify {sample with part:=[4,5,6].map cell} = false := by kernel_rfl
example : verify {sample with input:=[],part:=[],full:=[]} = false := by kernel_rfl

def parsed (s : String) :=
  match lexAll s with
  | .ok t => (Read.sample |> fun a => KeyedTable.Read.take a t).isSome
  | .error _ => false
example : parsed "new TA(ta.buffer, TA.BYTES_PER_ELEMENT).copyWithin(" = true := by kernel_rfl
example : parsed "new TA(ta.buffer, 1).copyWithin(" = false := by kernel_rfl
example : parsed "new TA(ta.buffer, TA.BYTES_PER_ELEMENT,2).copyWithin(" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCopyOffset.passBoth
#print axioms JsProof.Test262.TypedCopyOffset.changed
#print axioms JsProof.Objects.TypedArrays.Ranges.before_window
end JsProof.Test262.TypedCopyOffset.Checks
