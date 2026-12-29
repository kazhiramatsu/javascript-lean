import Test262UriBitsMachine
import Test262DecimalEquiv

/-!
Exact integral divisions in binary64. The common dyadic scaling is discharged with the nearest-ties-to-even round-trip proof, including the case of a zero numerator.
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

theorem positive_sign (x : Nat) : sign (.ofNat x) = false := by
  rw [sign,Number.ofNat,Number.fromMagnitude,dite_eq_left (Binary64.integer_bound x),Number.bits]
  exact (Binary64.pack_fields false
    (Nat.lt_of_le_of_lt (Binary64.integer_bound x) (by decide))).1

theorem not_nan (x : Nat) : (Number.ofNat x).isNaN = false := by
  rw [Number.ofNat,Number.fromMagnitude,dite_eq_left (Binary64.integer_bound x)]
  rfl

theorem finite (small : x ≤ 2^53) : (Number.ofNat x).isFinite = true := by
  rw [← Number.finiteUnits_iff,Number.natural_exact small]
  rfl

theorem units (small : x ≤ 2^53) :
    numerator (.number (.ofNat x)) = some (↑(x*scale : Nat)) := by
  rw [numerator,Number.natural_exact small]
  rfl

theorem ratio (small : x ≤ 2^53) (pos : 0 < d) (eq : n = x*d) :
    Decimal.ofRatio false n d = some (Number.ofNat x) := by
  have h := Decimal.finite_roundtrip (Number.natural_exact small)
  refine Eq.trans (Decimal.ofRatio_congr false pos Decimal.scale_pos ?_) h
  rw [eq,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm d,Decimal.scale]

theorem division_rule {a b : Number} {p q : Nat}
    (an : a.isNaN = false) (bn : b.isNaN = false)
    (af : a.isFinite = true) (bf : b.isFinite = true)
    (sa : sign a = false) (sb : sign b = false)
    (num : numerator (.number a) = some (↑p))
    (den : numerator (.number b) = some (↑q)) (nz : b.isZero = false) :
    run a b .div = Decimal.ofRatio false p q := by
  rw [run,quotient,an,bn,af,bf,nz,num,den,sa,sb]
  rfl

theorem divide (nsmall : n ≤ 2^53) (dsmall : d ≤ 2^53) (pos : 0 < d) (exact : n = x*d) :
    run (.ofNat n) (.ofNat d) .div = some (.ofNat x) := by
  have nz : (Number.ofNat d).isZero = false := by
    cases eq : (Number.ofNat d).isZero with
    | false => rfl
    | true => exact False.elim (Nat.ne_of_gt pos ((Number.natural_zero_iff d).mp eq))
  have xsmall := Nat.le_trans (Nat.le_mul_of_pos_right x pos) (exact ▸ nsmall)
  have computed := ratio xsmall (n:=n*scale) (Nat.mul_pos pos scale_pos) (by rw [exact,Nat.mul_assoc])
  exact Eq.trans (division_rule (not_nan n) (not_nan d) (finite nsmall) (finite dsmall)
    (positive_sign n) (positive_sign d) (units nsmall) (units dsmall) nz) computed

end JsProof.Test262.UriBits
