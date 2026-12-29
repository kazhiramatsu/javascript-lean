import Test262UriBitsMask
import Test262CompoundNumbers

/-!
Relate the bit equations to the independent compound-expression Number evaluator. Its 32-step algorithm truncates exact binary64 numerators, zips the integer bits and restores a signed integer, even for a zero result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriBits
open JsProof.Values
open JsProof.Test262.Compound.ArithmeticNumber (run bitwise signed unsigned truncate)

theorem low (x y : Nat) :
    (if (x%2 == 1 && y%2 == 1) then 1 else 0) = x%2 * (y%2) := by
  rcases Nat.mod_two_eq_zero_or_one x with a | a <;>
    rcases Nat.mod_two_eq_zero_or_one y with b | b <;> rw [a,b] <;> rfl

theorem from_bits (zlt : z < 2^w)
    (ok : ∀ i, i < w → bit z i = bit x i * bit y i) : bitwise (· && ·) w x y = z := by
  induction w generalizing x y z with
  | zero => exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ zlt)).symm
  | succ w ih =>
    have lo := ok 0 (Nat.zero_lt_succ _)
    rw [bit,bit,bit,Nat.pow_zero,Nat.div_one,Nat.div_one,Nat.div_one] at lo
    have hi : z/2 < 2^w := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by rw [← Nat.pow_succ];exact zlt)
    have rest : bitwise (· && ·) w (x/2) (y/2) = z/2 := by
      apply ih hi
      intro i lt
      change bit (z/2^1) i = bit (x/2^1) i * bit (y/2^1) i
      rw [bit_div,bit_div,bit_div]
      exact ok (i+1) (Nat.succ_lt_succ lt)
    rw [bitwise,rest,low,← lo,Nat.mod_add_div]

theorem unsigned_nat (small : x < 2^32) : unsigned (.ofNat x) = x := by
  have bound := Nat.le_trans (Nat.le_of_lt small) (by decide : 2^32 ≤ 2^53)
  rw [unsigned,truncate,NumberOps.numerator,Number.natural_exact bound]
  change (Int.tdiv (↑(x*2^1074 : Nat)) (↑(2^1074 : Nat)) % ↑(2^32 : Nat)).toNat = x
  rw [← Int.ofNat_tdiv,Nat.mul_div_cancel _ (Nat.two_pow_pos 1074),
    ← Int.natCast_emod,Nat.mod_eq_of_lt small,Int.toNat_natCast]

theorem signed_nat (small : x < 2^31) : signed (unsigned (.ofNat x)) = (x : Int) := by
  rw [unsigned_nat (Nat.lt_trans small (by decide)),signed,ite_eq_left small]

theorem And32.machine (proof : And32 x y z) (a : x < 2^32) (b : y < 2^32) :
    run (.ofNat x) (.ofNat y) .band = some (.ofNat z) := by
  have eq := from_bits (Nat.lt_trans proof.sign (by decide : 2^31 < 2^32)) proof.all
  rw [run,unsigned_nat a,unsigned_nat b,eq,signed,ite_eq_left proof.sign]
  rfl

theorem and_mask {off width : Nat} (small : x < 2^31) (inside : off+width ≤ 31) :
    run (.ofNat x) (.ofNat (mask off width)) .band = some (.ofNat (shifted x off width)) := by
  have limit := Nat.pow_le_pow_right (by decide : 0 < 2) inside
  exact (masked small inside).machine (Nat.lt_trans small (by decide))
    (Nat.lt_trans (Nat.lt_of_lt_of_le (mask_bound ..) limit) (by decide))

theorem arithmetic_shift (small : x < 2^31) (limit : n < 32) :
    run (.ofNat x) (.ofNat n) .shr = some (.ofNat (x / 2^n)) := by
  rw [run,signed_nat small,unsigned_nat (Nat.lt_trans limit (by decide)),Nat.mod_eq_of_lt limit]
  change some (Number.ofInt ((x : Int) / (↑(2 : Nat))^n)) = _
  rw [← Int.natCast_pow,← Int.natCast_ediv]
  rfl

end JsProof.Test262.UriBits
