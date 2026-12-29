import Test262UriBits

/-!
Composition of primitive Number expressions. Every accepted intermediate denotes the stated mathematical integer and is exactly representable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriOctets
open JsProof.Values JsProof.Objects
open JsProof.Test262.Compound.ArithmeticNumber (run)
open JsProof.Objects.Compound (Binary)
open UriBits (extract mask Extract)

abbrev Val := Option Number
def num (n : Nat) : Val := some (.ofNat n)

def op (f : Binary) (a b : Val) : Val := do
  let x ← a
  let y ← b
  run x y f

structure Exact (v : Val) (n : Nat) : Prop where
  returned : v = num n
  fits : n ≤ 2^53

namespace Exact

theorem literal (fits : n ≤ 2^53) : Exact (num n) n := ⟨rfl,fits⟩

theorem units (e : Exact v n) :
    v.bind Number.finiteUnits = some (false,n*2^1074) := by
  rw [e.returned]
  exact Number.natural_exact e.fits

theorem composed (x : Exact u a) (y : Exact v b)
    (r : run (.ofNat a) (.ofNat b) f = some (.ofNat c)) (fits : c ≤ 2^53) :
    Exact (op f u v) c := by
  rw [x.returned,y.returned]
  exact ⟨r,fits⟩

theorem add (x : Exact u a) (y : Exact v b) (fits : a+b ≤ 2^53) :
    Exact (op .add u v) (a+b) := x.composed y (UriBits.add fits) fits

theorem multiply (x : Exact u a) (y : Exact v b) (fits : a*b ≤ 2^53) :
    Exact (op .mul u v) (a*b) := x.composed y (UriBits.multiply x.fits y.fits fits) fits

theorem subtract (x : Exact u a) (y : Exact v b) (lo : b ≤ a) :
    Exact (op .sub u v) (a-b) :=
  x.composed y (UriBits.subtract x.fits lo) (Nat.le_trans (Nat.sub_le ..) x.fits)

theorem shift (x : Exact u a) (small : a < 2^31) (limit : i < 32) :
    Exact (op .shr u (num i)) (a / 2^i) :=
  x.composed (literal (Nat.le_trans (Nat.le_of_lt limit) (by decide)))
    (UriBits.arithmetic_shift small limit)
    (Nat.le_trans (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)).mpr
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos i))))) x.fits)

theorem low (x : Exact u a) (slice : Extract a m 0 y) :
    Exact (op .band u (num m)) y := by
  rw [x.returned]
  have band := slice.band
  have fits := slice.signed.sign
  rw [Nat.pow_zero,Nat.mul_one] at band fits
  exact ⟨band,Nat.le_trans (Nat.le_of_lt fits) (by decide)⟩

theorem high (x : Exact u a) (slice : Extract a m i y) :
    Exact (op .div (op .band u (num m)) (num (2^i))) y := by
  rw [x.returned]
  have lhs : op .band (num a) (num m) = num (y*2^i) := slice.band
  rw [lhs]
  exact ⟨slice.divided,Nat.le_trans (Nat.le_mul_of_pos_right y (Nat.two_pow_pos i))
    (Nat.le_trans (Nat.le_of_lt slice.signed.sign) (by decide))⟩

end Exact

end JsProof.Test262.UriOctets
