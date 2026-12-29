import Test262Reflexivity
import Test262TypedRABFill
import Test262TypedRABFillOne

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABFill.Checks
open Objects Values


def test (slot : Slot) (size : Nat) : Scenario := ⟨slot,size,7,2,3⟩
example : (test .value 1).check = true := by kernel_rfl
example : (test .first 1).check = true := by kernel_rfl
example : (test .last 1).check = true := by kernel_rfl
example : (test .last 4).check = false := by kernel_rfl
example : (test .value 1).early false = false := rfl
example : (test .value 1).early true = true := rfl
example : (test .last 1).early true = false := rfl
example : (grouped [.scenario (test .last 1)]).isSome = false := by kernel_rfl

def checkArrow (s : String) :=
  match lexAll s with
  | .ok ts => (TypedRABCopy.Read.arrow ts).isSome
  | _ => false
example : checkArrow "=>{}" = true := by kernel_rfl
example : checkArrow "\n=>{}" = false := by kernel_rfl

def growing : TypedRABFillOne.Program := ⟨2,5,3,7,2,0,3,[7,7,0]⟩
def smaller : TypedRABFillOne.Program := ⟨3,5,2,12,3,0,2,[12,12]⟩
example : TypedRABFillOne.verify growing = true := by kernel_rfl
example : TypedRABFillOne.verify smaller = true := by kernel_rfl
example : TypedRABFillOne.verify {growing with expected:=[7,7,7]} = false := by kernel_rfl
example : TypedRABFillOne.verify {smaller with newLength:=3} = false := by kernel_rfl
example : TypedRABFillOne.verify {growing with maximum:=2} = false := by kernel_rfl

#print axioms JsProof.Test262.TypedRABFill.Staged.passBoth
#print axioms JsProof.Test262.TypedRABFill.Scenario.rejected
#print axioms JsProof.Test262.TypedRABFillOne.passBoth
#print axioms JsProof.Test262.TypedRABFillOne.absent
#print axioms JsProof.Test262.TypedRABFill.Writes.inside
#print axioms JsProof.Test262.TypedRABFill.Writes.outside
end JsProof.Test262.TypedRABFill.Checks
