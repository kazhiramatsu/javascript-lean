import ObjectBufferInteger

/-! ECMA-262 (2025) §§21.2.2.1–2. No width restriction in the
mathematical rule. The executable also recognizes large widths when
the checked integer already lies in the corresponding interval. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BigIntWidth

inductive Kind where
  | signed
  | unsigned
  deriving Repr, Lean.ToExpr, DecidableEq

def reduce (k : Kind) (bits : Nat) (x : Int) : Int :=
  match k with
  | .signed => x.bmod (2^bits)
  | .unsigned => x % (2^bits : Nat)

theorem zero (k : Kind) (n : Int) : reduce k 0 n = 0 := by
  cases k with
  | signed => exact Int.bmod_one _
  | unsigned => exact Int.emod_one _

theorem half_floor (b : Nat) : ((2^(b+1) : Nat) : Int) / 2 = ((2^b : Nat) : Int) := by
  rw [Nat.pow_succ, Int.natCast_mul]
  exact Int.mul_ediv_cancel _ (by decide)

theorem half_ceil (b : Nat) : (((2^(b+1) : Nat) : Int) + 1) / 2 = ((2^b : Nat) : Int) := by
  rw [Nat.pow_succ, Int.natCast_mul]
  change (((2^b : Nat) : Int)*2 + 1)/2 = _
  rw [Int.mul_add_ediv_right _ _ (by decide)]
  exact Int.add_zero _

theorem signed (x : Int) (b : Nat) :
    let u := reduce .unsigned (b+1) x
    reduce .signed (b+1) x =
      if u ≥ ((2^b : Nat) : Int) then u - (2^(b+1) : Nat) else u := by
  dsimp only [reduce]
  rw [Int.bmod_eq_emod,half_ceil]
  split <;> first | rfl | exact Int.sub_zero _

theorem unsigned_range (b : Nat) (x : Int) :
    0 ≤ reduce .unsigned b x ∧ reduce .unsigned b x < ((2^b : Nat) : Int) := by
  have pos : 0 < ((2^b : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  exact ⟨Int.emod_nonneg x (Int.ne_of_gt pos),Int.emod_lt_of_pos x pos⟩

theorem doubled (b : Nat) :
    ((2^(b+1) : Nat) : Int) = ((2^b : Nat) : Int) + (2^b : Nat) := by
  rw [Nat.pow_succ,Nat.mul_two,Int.natCast_add]

theorem signed_range (b : Nat) (x : Int) :
    -((2^b : Nat) : Int) ≤ reduce .signed (b+1) x ∧ reduce .signed (b+1) x < ((2^b : Nat) : Int) := by
  have pos : 0 < ((2^b : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  obtain ⟨lo,hi⟩ := unsigned_range (b+1) x
  rw [signed]
  split
  next high =>
    refine ⟨Int.add_le_iff_le_sub.mp ?_, Int.lt_trans (Int.sub_neg_of_lt hi) pos⟩
    rw [doubled,Int.neg_add_cancel_left]
    exact high
  next low =>
    exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.le_of_lt pos)) lo,Int.not_le.mp low⟩

theorem same_bits (b : Nat) (x : Int) :
    reduce .unsigned b (reduce .signed b x) = reduce .unsigned b x := Int.bmod_emod

theorem independent (k l : Kind) (b : Nat) (x : Int) :
    reduce k b (reduce l b x) = reduce k b x := by
  cases k <;> cases l <;> dsimp only [reduce]
  · rw [← Int.emod_bmod (x.bmod _),Int.bmod_emod,Int.emod_bmod]
  · exact Int.emod_bmod _ _
  · exact Int.bmod_emod
  · exact Int.emod_emod _ _

theorem equals_storage (x : Int) :
    reduce .signed 64 x = Objects.DataViews.Format.bigInt64.interpret x ∧
    reduce .unsigned 64 x = Objects.DataViews.Format.bigUint64.interpret x := ⟨rfl,rfl⟩

theorem signed_fits {x : Int} (bound : x.natAbs < 2^b) : reduce .signed (b+1) x = x := by
  have small := Int.ofNat_lt.mpr bound
  have hi := Int.lt_of_le_of_lt (Int.le_natAbs (a := x)) small
  have lo := Int.lt_of_le_of_lt (Int.le_natAbs (a := -x))
    (by rw [Int.natAbs_neg];exact small)
  have pos : 0 < ((2^b : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  have low : -((2^b : Nat) : Int) ≤ x := by
    have lt := Int.neg_lt_neg lo
    rw [Int.neg_neg] at lt
    exact Int.le_of_lt lt
  rw [signed]
  by_cases positive : 0 ≤ x
  · have remain : reduce .unsigned (b+1) x = x := by
      apply Int.emod_eq_of_lt positive
      rw [doubled]
      exact Int.lt_trans hi (Int.lt_add_of_pos_left _ pos)
    rw [remain,ite_eq_right (Int.not_le.mpr hi)]
  · have shifted : ((2^b : Nat) : Int) ≤ x + (2^(b+1) : Nat) := by
      have ok := Int.add_le_add_right low ((2^b : Nat) + (2^b : Nat) : Int)
      rw [Int.neg_add_cancel_left] at ok
      rw [doubled]
      exact ok
    have remain : reduce .unsigned (b+1) x = x + (2^(b+1) : Nat) := by
      rw [reduce,← Int.add_emod_right x]
      apply Int.emod_eq_of_lt (Int.le_trans (Int.le_of_lt pos) shifted)
      have less := Int.add_lt_add_right (Int.not_le.mp positive) ((2^(b+1) : Nat) : Int)
      rw [Int.zero_add] at less
      exact less
    rw [remain,ite_eq_left shifted,Int.add_sub_cancel]

def truncated (k : Kind) (b : Nat) (x : Int) : Option Int :=
  if b ≤ 4096 then some (reduce k b x)
  else if x.natAbs < 2^4096 ∧ (k = .signed ∨ 0 ≤ x) then some x
  else none

theorem truncated_eq (ok : truncated k b x = some value) : reduce k b x = value := by
  rw [truncated] at ok
  split at ok
  next => cases ok; rfl
  next large =>
    split at ok
    next fits =>
      cases ok
      cases k with
      | signed =>
        cases b with
        | zero => exact False.elim (large (Nat.zero_le _))
        | succ n =>
          have room := Nat.le_of_succ_le_succ (Nat.lt_of_not_le large)
          exact signed_fits (Nat.lt_of_lt_of_le fits.1 (Nat.pow_le_pow_right (by decide) room))
      | unsigned =>
        have room := Nat.le_of_lt (Nat.lt_of_not_le large)
        have small := Nat.lt_of_lt_of_le fits.1 (Nat.pow_le_pow_right (by decide) room)
        have nonneg := fits.2.resolve_left (by intro bad; cases bad)
        exact Int.emod_eq_of_lt nonneg (Int.lt_of_le_of_lt (Int.le_natAbs (a := x)) (Int.ofNat_lt.mpr small))
    next => cases ok

end JsProof.Test262.BigIntWidth
