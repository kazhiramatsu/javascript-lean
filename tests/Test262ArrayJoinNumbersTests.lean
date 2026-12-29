import Test262Reflexivity
import Test262ArrayJoinNumbersStage

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArrayJoinNumbers.Checks
open Objects Values



open NumberText
open Assignments (ascii)

theorem one_digit {c} (pos : 0 < c) (tiny : c < 10)
    (round : ReadsAs 1 c (Pair.mk c 750).exponent) : ShortestDecimal 1 ⟨c,750⟩ := by
  refine ⟨pos,round,?_⟩
  intro v _ k ok bound
  cases k with
  | zero => exact False.elim (Nat.not_lt_of_le (show 1 ≤ v from ok.positive (by decide)) bound)
  | succ k =>
    exact Nat.lt_of_lt_of_le tiny (show 10^1 ≤ 10^(k+1) from Nat.pow_le_pow_right (by decide) (Nat.succ_pos _))

/-- Two shortest, round-tripping spellings for the same subnormal.
The additional nearest-decimal rule selects the second one. -/
theorem ambiguity :
    ShortestDecimal 1 ⟨3,750⟩ ∧ ShortestDecimal 1 ⟨5,750⟩ ∧
    layout ⟨3,750⟩ = ascii "3e-324" ∧ layout ⟨5,750⟩ = ascii "5e-324" ∧
    Witness.accepts (.signed false ⟨1,by decide⟩) (ascii "5e-324") = true ∧
    Witness.accepts (.signed false ⟨1,by decide⟩) (ascii "3e-324") = false := by
  refine ⟨one_digit (by decide) (by decide) ?_,one_digit (by decide) (by decide) ?_,?_,?_,?_,?_⟩
  · apply (Decimal.nearest_iff _ (Decimal.parts_positive _ _) _).mpr;kernel_rfl
  · apply (Decimal.nearest_iff _ (Decimal.parts_positive _ _) _).mpr;kernel_rfl
  all_goals kernel_rfl

def accepts (s : String) := (readPiece s).isSome

example : accepts "[ 0.2 + 0.1 , '0.30000000000000004' ]," = true := by kernel_rfl
example : accepts "[ -110000000000000000000, '-110000000000000000000' ]," = true := by kernel_rfl
example : accepts "[ 0.2 + 0.1 , '0.3' ]," = false := by kernel_rfl
example : accepts "[ 110000000000000000001, '110000000000000000000' ]," = false := by kernel_rfl
example : accepts "[ -0.0, '-0' ]," = false := by kernel_rfl
example : accepts "[ -4e-324, '-5e-324' ]," = true := by kernel_rfl
example : accepts "[ 1 ++ 2, '3' ]," = false := by kernel_rfl
example : accepts "]; for(var i=0;i<cases.length;i\n++) { var value=cases[i][0];var expected=cases[i][1];" = false :=
  by kernel_rfl

example : accepts "];for(var i=0;i<cases.length;i++){var value=cases[i][0];var expected=cases[i][1];" = true :=
  by kernel_rfl
example : accepts "assert.sameValue([value,value].join('π'),expected+'π'+expected,'alt '+expected);" = true :=
  by kernel_rfl
example : verify ⟨[⟨.literal .nan,.nan,ascii "NaN"⟩],
    [⟨false,none,[],[]⟩,⟨true,some [45],[44],[]⟩]⟩ = false := by kernel_rfl
example : accepts "[ -1.253e+244, '-1.253e+244' ]," = true := by kernel_rfl
example : accepts "[ 1.01e-7, '1.01e-7' ]," = true := by kernel_rfl

#print axioms JsProof.Test262.ArrayJoinNumbers.Checks.ambiguity
#print axioms JsProof.Test262.ArrayJoinNumbers.Staged.passBoth

end JsProof.Test262.ArrayJoinNumbers.Checks
