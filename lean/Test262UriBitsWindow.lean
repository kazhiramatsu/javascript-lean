import Test262DynamicUnaryOperand

/-!
ECMA-262 2025 §§6.1.6.1 and 7.1.6. The selected operands and results are non-negative signed 32-bit integers. A window is specified one bit at a time, without calling a host bit operator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriBits
open JsProof.Values
def bit (x i : Nat) := x / 2^i % 2
def field (x off width : Nat) := x / 2^off % 2^width
def shifted (x off width : Nat) := field x off width * 2^off

/-- Avoid classical witnesses when moving division across the low mask. -/
theorem mod_div (x : Nat) (a : 0 < m) (b : 0 < n) : x % (m*n) / m = x / m % n := by
  have lt := Nat.mod_lt x (Nat.mul_pos a b)
  have small : x % (m*n) / m < n :=
    (Nat.div_lt_iff_lt_mul a).mpr (by rw [Nat.mul_comm n m];exact lt)
  have expose : (x % (m*n) + m * (n * (x / (m*n)))) / m % n = x / m % n := by
    rw [← Nat.mul_assoc,Nat.add_comm,Nat.div_add_mod]
  rw [Nat.add_mul_div_left _ _ a,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small] at expose
  exact expose

theorem zeros_above {width i : Nat} (small : x < 2^width) (above : width ≤ i) : bit x i = 0 := by
  rw [bit,Nat.div_eq_of_lt (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) above))]

theorem low_bit (x : Nat) (lt : i < w) : bit (x % 2^w) i = bit x i := by
  have expose : 2^w = (2^i*2) * 2^(w-(i+1)) := by
    rw [← Nat.pow_succ,← Nat.pow_add,Nat.add_sub_of_le lt]
  rw [bit,bit,← mod_div _ (Nat.two_pow_pos i) (by decide : 0 < 2),
    ← mod_div _ (Nat.two_pow_pos i) (by decide : 0 < 2),expose,Nat.mod_mul_right_mod]

theorem zeros_below (x : Nat) (lt : i < off) : bit (x * 2^off) i = 0 := by
  have expose : 2^off = 2^(off-(i+1)) * (2^i*2) := by
    rw [← Nat.pow_succ,← Nat.pow_add,Nat.sub_add_cancel lt]
  rw [bit,← mod_div _ (Nat.two_pow_pos i) (by decide : 0 < 2),expose,
    ← Nat.mul_assoc,Nat.mul_mod_left,Nat.zero_div]

theorem shifted_bit (x off i : Nat) : bit (x * 2^off) (i+off) = bit x i := by
  rw [bit,bit,Nat.pow_add,Nat.mul_div_mul_right _ _ (Nat.two_pow_pos off)]

theorem bit_div (x off i : Nat) : bit (x / 2^off) i = bit x (i+off) := by
  rw [bit,bit,Nat.div_div_eq_div_mul,Nat.pow_add,Nat.mul_comm]

theorem width_bound (x off width : Nat) : shifted x off width < 2^(off+width) := by
  rw [shifted,field,Nat.pow_add,Nat.mul_comm (2^off)]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos width)) (Nat.two_pow_pos off)

theorem window (x off width i : Nat) : bit (shifted x off width) i =
    if off ≤ i ∧ i < off+width then bit x i else 0 := by
  cases Nat.lt_or_ge i off with
  | inl lt =>
    rw [ite_eq_right (fun h => Nat.not_le_of_lt lt h.1),shifted,zeros_below _ lt]
  | inr ge =>
    cases Nat.lt_or_ge i (off+width) with
    | inr high =>
      rw [ite_eq_right (fun h => Nat.not_lt_of_ge high h.2),zeros_above (width_bound ..) high]
    | inl hi =>
      rw [ite_eq_left (And.intro ge hi),shifted,← Nat.sub_add_cancel ge,shifted_bit,field,
        low_bit _ (Nat.sub_lt_left_of_lt_add ge hi),bit_div]

end JsProof.Test262.UriBits
