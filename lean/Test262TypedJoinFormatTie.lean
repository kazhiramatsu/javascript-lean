import Test262NumberText
import Test262NumberTextRational
import Test262Reflexivity

/-!
At 2^53 the shortest permitted radix-ten coefficient is not unique.
The nonnormative nearest-coefficient recommendation singles out the
first candidate. The ordinary map/join and typed join comparison needs
the same choice at every observation of this Number.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000
namespace JsProof.Test262.TypedJoinFormat.Tie
open Values NumberText

def magnitude := 4845873199050653696
def low : Pair := ⟨9007199254740992,1074⟩
def high : Pair := ⟨9007199254740993,1074⟩

theorem input : Number.ofNat (2^53) = Number.fromMagnitude false magnitude := by kernel_rfl

theorem first : ShortestDecimal magnitude low := by
  have h := shortest_decimal (show 0 < magnitude by decide) (by decide)
  have canonical : shortest magnitude = low := by kernel_rfl
  rw [canonical] at h
  exact h

theorem second : ShortestDecimal magnitude high := by
  refine ⟨by decide,(exponent_correct high).mpr (fits_iff.mp ?_),?_⟩
  · kernel_rfl
  intro c e k round small
  have wide := first.2.2 c e k round small
  have lower : 15 < k := by
    apply Nat.lt_of_not_ge
    intro bound
    have wrong := Nat.lt_of_lt_of_le wide (Nat.pow_le_pow_right (show 0 < 10 by decide) bound)
    exact Nat.not_lt_of_ge (by decide) wrong
  exact Nat.lt_of_lt_of_le (show high.coefficient < 10^16 by decide)
    (Nat.pow_le_pow_right (show 0 < 10 by decide) lower)

theorem different : layout low ≠ layout high := by decide +kernel

theorem ambiguous : ∃ a b, ShortestDecimal magnitude a ∧
    ShortestDecimal magnitude b ∧ layout a ≠ layout b :=
  ⟨low,high,first,second,different⟩

end JsProof.Test262.TypedJoinFormat.Tie
