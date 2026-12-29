import Test262UriBitsWindow

/-!
Every source mask is a contiguous run of one bits with a nonnegative signed result. Exact integer division extracts the selected field. The bit equations include all high positions and the sign bit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriBits
open JsProof.Values
def lowMask (w : Nat) := 2^w-1
def mask (off width : Nat) := lowMask width * 2^off

theorem predecessor (a : 0 < n) (b : 0 < k) : n*k-1 = (n-1) + n*(k-1) := by
  apply Nat.add_right_cancel (m := 1)
  rw [Nat.sub_add_cancel (Nat.mul_pos a b),Nat.mul_sub_one,Nat.add_comm (n-1),
    Nat.add_assoc,Nat.sub_add_cancel a,Nat.sub_add_cancel (Nat.le_mul_of_pos_right n b)]

theorem low_mask_bit (lt : i < w) : bit (lowMask w) i = 1 := by
  have power := Nat.two_pow_pos i
  have two : 0 < 2 := by decide
  have expose : 2^w = (2^i*2) * 2^(w-(i+1)) := by
    rw [← Nat.pow_succ,← Nat.pow_add,Nat.add_sub_of_le lt]
  have positive := Nat.mul_pos power two
  rw [bit,lowMask,← mod_div _ power two,expose,predecessor positive (Nat.two_pow_pos _),
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.sub_lt positive (by decide : 0 < 1)),
    predecessor power two,Nat.add_mul_div_left _ _ power,
    Nat.div_eq_of_lt (Nat.sub_lt power (by decide : 0 < 1)),Nat.zero_add]

theorem mask_bound (off width : Nat) : mask off width < 2^(off+width) := by
  rw [mask,lowMask,Nat.pow_add,Nat.mul_comm (2^off)]
  exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos width) (by decide)) (Nat.two_pow_pos off)

theorem mask_bit (off width i : Nat) :
    bit (mask off width) i = if off ≤ i ∧ i < off+width then 1 else 0 := by
  cases Nat.lt_or_ge i off with
  | inl lt =>
    rw [ite_eq_right (fun h => Nat.not_le_of_lt lt h.1),mask,zeros_below _ lt]
  | inr ge =>
    cases Nat.lt_or_ge i (off+width) with
    | inr high =>
      rw [ite_eq_right (fun h => Nat.not_lt_of_ge high h.2),zeros_above (mask_bound ..) high]
    | inl hi =>
      rw [ite_eq_left (And.intro ge hi),mask,← Nat.sub_add_cancel ge,shifted_bit,
        low_mask_bit (Nat.sub_lt_left_of_lt_add ge hi)]

theorem masked_bit (x off width i : Nat) :
    bit (shifted x off width) i = bit x i * bit (mask off width) i := by
  rw [window,mask_bit]
  split
  · exact (Nat.mul_one _).symm
  · exact (Nat.mul_zero _).symm

theorem natural (small : x < 2^31) : DynamicUnary.int32 (.ofNat x) = .ofNat x := by
  have lim := Nat.le_trans (Nat.le_of_lt small) (by decide : 2^31 ≤ 2^53)
  have hi : Int.ofNat x < 2147483648 := Int.ofNat_lt.mpr small
  have upper : Int.ofNat x < 4294967296 := Int.lt_trans hi (by decide)
  have low : 0 ≤ Int.ofNat x := Int.natCast_nonneg _
  rw [DynamicUnary.int32,DynamicUnary.truncateNumber,Number.natural_exact lim]
  change DynamicUnary.signed32 (Int.ofNat (x * 2^1074 / 2^1074)) = _
  rw [Nat.mul_div_cancel _ (Nat.two_pow_pos 1074),DynamicUnary.signed32,
    Int.emod_eq_of_lt low upper,ite_eq_right (Int.not_le.mpr hi)]

/-- Signed operands, result and mask have a clear sign bit. The
32-bit conjunction is checked independently at every bit position. -/
structure And32 (x m z : Nat) : Prop where
  left : DynamicUnary.int32 (.ofNat x) = .ofNat x
  right : DynamicUnary.int32 (.ofNat m) = .ofNat m
  result : DynamicUnary.int32 (.ofNat z) = .ofNat z
  sign : z < 2^31
  all : ∀ i, i < 32 → bit z i = bit x i * bit m i

theorem masked {off width : Nat} (small : x < 2^31) (inside : off+width ≤ 31) :
    And32 x (mask off width) (shifted x off width) := by
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) inside
  have cap := Nat.lt_of_lt_of_le (width_bound x off width) le
  exact ⟨natural small,natural (Nat.lt_of_lt_of_le (mask_bound ..) le),natural cap,cap,
    fun _ _ => masked_bit ..⟩

theorem divisible (x off width : Nat) :
    shifted x off width / 2^off = field x off width ∧ shifted x off width % 2^off = 0 :=
  ⟨Nat.mul_div_cancel _ (Nat.two_pow_pos _),Nat.mul_mod_left _ _⟩

end JsProof.Test262.UriBits
