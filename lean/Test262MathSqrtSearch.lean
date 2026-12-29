import Test262MathSqrtAdjacent

/-!
Executable square root by bracketing binary64 magnitudes. Even the largest finite radicand has two finite neighbors around the exact root. The same model can use a constant-cost candidate check and skip the search in a closed proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSqrt
open JsProof.Values
open Binary64 (units infinity)
open Decimal (scale significandAt significand_parity)

def fits (m i : Nat) := decide (square (units i) ≤ operand m)

/-- Set the bits of the largest rank whose square is no larger than the
    given radicand. The full search requires at most 63 comparisons. -/
def seek (m : Nat) : Nat → Nat → Nat
  | 0,i => i
  | k+1,i =>
      let j := i + 2^k
      if fits m j then seek m k j else seek m k i

def Bracket (m i : Nat) := square (units i) ≤ operand m ∧ operand m < square (units (i+1))

theorem seek_correct (k : Nat) (lo : square (units i) ≤ operand m)
    (hi : operand m < square (units (i+2^k))) : Bracket m (seek m k i) := by
  induction k generalizing i with
  | zero => exact ⟨lo,hi⟩
  | succ k ih =>
    rw [seek]
    dsimp only
    unfold fits
    split
    next below =>
      rw [Nat.pow_succ,Nat.mul_two,← Nat.add_assoc] at hi
      exact ih (of_decide_eq_true below) hi
    next above => exact ih lo (Nat.lt_of_not_ge (fun le => above (decide_eq_true le)))

def lowRank (m : Nat) := seek m 63 0

theorem finite_top (valid : m < infinity) : operand m < square (units (infinity-1)) := by
  have dom : m ≤ infinity-1 := Nat.le_sub_one_of_lt valid
  have first : units m ≤ units (infinity-1) := by
    rcases Nat.eq_or_lt_of_le dom with eq|lt
    · rw [eq];exact Nat.le_refl _
    · exact Nat.le_of_lt ((Binary64.units_lt _ _).mpr lt)
  have bigger : scale < units (infinity-1) := by decide +kernel
  exact Nat.mul_lt_mul_of_le_of_lt first bigger (Nat.lt_trans Decimal.scale_pos bigger)

theorem bracket (valid : m < infinity) : Bracket m (lowRank m) := by
  refine seek_correct 63 (i:=0) ?_ ?_
  · exact Nat.zero_le _
  · have small : infinity-1 < 0+2^63 := by decide +kernel
    exact Nat.lt_trans (finite_top valid) (square_strict ((Binary64.units_lt _ _).mpr small))

theorem Bracket.finite (got : Bracket m i) (valid : m < infinity) : i+1 < infinity := by
  have strict := Nat.lt_of_le_of_lt got.1 (finite_top valid)
  have lesser := (Binary64.units_lt _ _).mp (square_iff.mp strict)
  exact Nat.lt_of_le_of_lt lesser (by decide +kernel : infinity-1 < infinity)

/-- Compare the square root with the exact midpoint between i and i+1. -/
def select (m i : Nat) :=
  if target m < midpoint i (i+1) ∨ (target m = midpoint i (i+1) ∧ i%2=0) then i else i+1

theorem select_adjacent (valid : m < infinity) (got : Bracket m i) :
    Adjacent m (select m i) := by
  have top := got.finite valid
  rw [select]
  split
  next down =>
    refine ⟨Nat.lt_trans (Nat.lt_succ_self _) top,?_,?_⟩
    · cases i with
      | zero => exact .inl rfl
      | succ i =>
        have lt := midpoint_left (Nat.lt_succ_self i) (i+1)
        rw [diagonal] at lt
        exact .inr (.inl (Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_left 4 got.1)))
    · rcases down with lt|⟨eq,even⟩
      · exact .inl lt
      · refine .inr ⟨eq,?_⟩
        rw [EvenWins,significand_parity,significand_parity,Nat.add_mod,even]
        exact ⟨rfl,rfl⟩
  next up =>
    refine ⟨top,?_,?_⟩
    · have lo := Nat.le_of_not_lt (fun lt => up (.inl lt))
      rcases Nat.eq_or_lt_of_le lo with same|gt
      · have odd := (Nat.mod_two_eq_zero_or_one i).resolve_left (fun e => up (.inr ⟨same.symm,e⟩))
        refine .inr (.inr ⟨same.symm,?_⟩)
        change EvenWins (i+1) i
        rw [EvenWins,significand_parity,significand_parity,Nat.add_mod,odd]
        exact ⟨rfl,rfl⟩
      · exact .inr (.inl gt)
    · have gt := midpoint_right (i+1) (Nat.lt_succ_self (i+1))
      rw [diagonal] at gt
      exact .inl (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left got.2 (by decide : 0 < 4)) gt)

def rank (m : Nat) := select m (lowRank m)

theorem nearest (valid : m < infinity) : Adjacent m (rank m) :=
  select_adjacent valid (bracket valid)

theorem verify_rank (valid : m < infinity) : verify m i = true ↔ rank m = i :=
  ⟨fun ok => (nearest valid).best.unique (verify_iff.mp ok).best,
    fun eq => verify_iff.mpr (eq ▸ nearest valid)⟩

end JsProof.Test262.MathSqrt
