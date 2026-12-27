import Test262StringRoundMV
import Test262Reflexivity

/-! Two implementation choices straddle a binary64 midpoint.
Neither possible observation is certified as a universal outcome. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringRoundMV.Witness
open Values (Number)
open RoundMV

def crossing : Literal := ⟨false,100000000000000008193,0⟩
def left := Number.ofBits 4906019910204099648
def right := Number.ofBits 4906019910204099649

theorem opposite :
    evaluate crossing = none ∧
      (∃ m, Choice crossing.coefficient m ∧ rounded crossing m left) ∧
      (∃ m, Choice crossing.coefficient m ∧ rounded crossing m right) := by
  apply divergent (candidate_fits (c:=crossing.coefficient) (by decide))
  · decide
  · kernel_rfl
  · kernel_rfl
  · decide

theorem rejected (method : Objects.Strings.Form) (value : Values.Datum) :
    check ⟨method,crossing,value⟩ = false := by
  rw [check]
  dsimp only
  rw [opposite.1]

theorem capped : evaluate ⟨false,10^40,0⟩ = none ∧
    evaluate ⟨true,1,4097⟩ = none := ⟨rfl,rfl⟩

end JsProof.Test262.StringRoundMV.Witness

#print axioms JsProof.Test262.StringRoundMV.Witness.opposite
#print axioms JsProof.Test262.StringRoundMV.Witness.rejected
#print axioms JsProof.Test262.StringRoundMV.Witness.capped
