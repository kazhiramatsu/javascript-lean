import Test262Reflexivity
import Test262TypedRABBound

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABBound.Checks
open Objects Values


def short : TypedRABBound.Program :=
  ⟨16,32,[⟨.literal 0,some (.quotientPlus 16 2)⟩,⟨.minusWidth 16,some (.literal 2)⟩],
    1,[⟨.literal 1,none⟩]⟩

example : verify short = true := by kernel_rfl
-- Adding a width-one constructor to this branch permits the implicit-length call.
example : verify {short with wider:=0} = false := by kernel_rfl
example : verify {short with size:=20} = false := by kernel_rfl
example : verify {short with maximum:=12} = false := by kernel_rfl
example : Attempt.cause ⟨.literal 1,none⟩ 4 = .misaligned := rfl
example : Attempt.cause ⟨.minusWidth 16,some (.literal 2)⟩ 4 = .capacity := rfl
example : Form.admitted 4 (.quotientPlus 11 2) = false := by kernel_rfl
example : Form.admitted 4 (.minusWidth 2) = false := by kernel_rfl

def reads (s : String) :=
  match lexAll s with
  | .ok ts => match Read.form ts with
    | some (_,[]) => true
    | _ => false
  | _ => false
example : reads "12 / ctor.BYTES_PER_ELEMENT + 2" = true := by kernel_rfl
example : reads "12 - ctor.BYTES_PER_ELEMENT" = true := by kernel_rfl
example : reads "12 - ctor.BYTES_PER_ELEMENT + 1" = false := by kernel_rfl
example : reads "12 / ctor.BYTES_PER_ELEMENT++" = false := by kernel_rfl

#print axioms JsProof.Test262.TypedRABBound.passBoth
#print axioms JsProof.Test262.TypedRABBound.Form.denotes
#print axioms JsProof.Test262.TypedRABBound.Attempt.rejected
end JsProof.Test262.TypedRABBound.Checks
