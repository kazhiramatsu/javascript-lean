import Test262UriBitsArithmetic

/-!
Contiguous bit masks in the constant range used by the URI scripts. For off = 0 there is no explicit division in the source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriBits
open JsProof.Values
open JsProof.Test262.Compound.ArithmeticNumber (run quotient sum product)
open NumberOps (numerator scale scale_pos)
open ObjectBox (sign)

def extract (n off width : Nat) := shifted n off width / 2^off

structure Extract (n m off v : Nat) : Prop where
  signed : And32 n m (v * 2^off)
  band : run (.ofNat n) (.ofNat m) .band = some (.ofNat (v * 2^off))
  divided : run (.ofNat (v * 2^off)) (.ofNat (2^off)) .div = some (.ofNat v)
  integral : v * 2^off % 2^off = 0

theorem extract_eq (n off width : Nat) : extract n off width = field n off width :=
  (divisible ..).1

theorem extracted {off width : Nat} (small : n < 2^31) (inside : off+width ≤ 31) :
    Extract n (mask off width) off (extract n off width) := by
  rw [extract_eq]
  have left := masked small inside
  have fits := Nat.le_trans (Nat.le_of_lt left.sign) (by decide : 2^31 ≤ 2^53)
  have range := Nat.le_trans (Nat.le_trans (Nat.le_add_right off width) inside)
    (by decide : 31 ≤ 53)
  exact ⟨left,and_mask small inside,
    divide fits (Nat.pow_le_pow_right (by decide) range) (Nat.two_pow_pos off) rfl,
    (divisible ..).2⟩

theorem low_extract (n width : Nat) : extract n 0 width = n % 2^width := by
  rw [extract_eq,field,Nat.pow_zero,Nat.div_one]

theorem top (off width : Nat) (small : n < 2^(off+width)) :
    extract n off width = n / 2^off := by
  rw [extract_eq,field]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos off),Nat.mul_comm,← Nat.pow_add]
  exact small

theorem payload (width : Nat) (aligned : base = 2^width*k)
    (lo : base ≤ x) (hi : x < base+2^width) :
    extract x 0 width = x-base := by
  have part : x-base < 2^width := by
    have sum : base + (x-base) < base + 2^width := by rw [Nat.add_sub_of_le lo];exact hi
    exact Nat.lt_of_add_lt_add_left sum
  have parts : x-base + 2^width*k = x := by rw [← aligned,Nat.sub_add_cancel lo]
  rw [low_extract,← parts,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt part,
    parts]

end JsProof.Test262.UriBits
