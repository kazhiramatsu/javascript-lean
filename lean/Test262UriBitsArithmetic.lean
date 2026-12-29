import Test262UriBitsExact

/-!
Exact integral products and sums in the Number evaluator. Subtraction of equal nonnegative inputs produces positive zero.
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

theorem product_rule {a b : Number} {p q : Nat}
    (an : a.isNaN = false) (bn : b.isNaN = false)
    (af : a.isFinite = true) (bf : b.isFinite = true)
    (sa : sign a = false) (sb : sign b = false)
    (num : numerator (.number a) = some (↑p))
    (den : numerator (.number b) = some (↑q)) :
    run a b .mul = Decimal.ofRatio false (p*q) (scale*scale) := by
  rw [run,product,an,bn,af,bf,ObjectBox.numeric,num,den,sa,sb]
  rfl

theorem multiply (xsmall : x ≤ 2^53) (ysmall : y ≤ 2^53) (fits : x*y ≤ 2^53) :
    run (.ofNat x) (.ofNat y) .mul = some (.ofNat (x*y)) := by
  have m := product_rule (not_nan x) (not_nan y) (finite xsmall) (finite ysmall)
    (positive_sign x) (positive_sign y) (units xsmall) (units ysmall)
  exact Eq.trans m (ratio fits (Nat.mul_pos scale_pos scale_pos) (Nat.mul_mul_mul_comm ..))

theorem total {a b : Number} {p q : Int} {t : Nat}
    (an : a.isNaN = false) (bn : b.isNaN = false)
    (af : a.isFinite = true) (bf : b.isFinite = true)
    (sa : sign a = false)
    (num : numerator (.number a) = some p)
    (den : numerator (.number b) = some q) (eq : p + q = ↑t) :
    sum a b = Decimal.ofRatio false t scale := by
  rw [sum,an,bn,af,bf,ObjectBox.numeric,num,den,sa]
  change Decimal.ofRatio (decide (p+q < 0) || ((p+q).natAbs == 0 && false && sign b))
    (p+q).natAbs scale = _
  rw [eq,decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg t)),Bool.and_false,
    Bool.false_and,Bool.false_or,Int.natAbs_natCast]

theorem add (fits : x+y ≤ 2^53) :
    run (.ofNat x) (.ofNat y) .add = some (.ofNat (x+y)) := by
  have xs := Nat.le_trans (Nat.le_add_right x y) fits
  have ys := Nat.le_trans (Nat.le_add_left y x) fits
  have eq : ↑(x*scale : Nat) + (↑(y*scale : Nat) : Int) = ↑((x+y)*scale : Nat) := by
    rw [Nat.add_mul,Int.natCast_add]
  exact Eq.trans (total (not_nan x) (not_nan y) (finite xs) (finite ys)
    (positive_sign x) (units xs) (units ys) eq) (ratio fits scale_pos rfl)

theorem negate_units {a : Number} {t : Nat} (exact : a.finiteUnits = some (false,t)) :
    a.negate.isNaN = false ∧ a.negate.isFinite = true ∧
      numerator (.number a.negate) = some (-↑t) := by
  cases a with
  | nan => cases exact
  | signed neg m =>
    rw [Number.finiteUnits] at exact
    split at exact
    · rename_i fin
      obtain ⟨rfl,size⟩ := Prod.mk.inj (Option.some.inj exact)
      refine ⟨rfl,decide_eq_true fin,?_⟩
      rw [numerator,Number.negate,Number.finiteUnits,ite_eq_left fin,size]
      rfl
    · cases exact

theorem subtract (fits : x ≤ 2^53) (bound : y ≤ x) :
    run (.ofNat x) (.ofNat y) .sub = some (.ofNat (x-y)) := by
  obtain ⟨nn,fin,neg⟩ := negate_units (Number.natural_exact (Nat.le_trans bound fits))
  have eq : ↑(x*scale : Nat) + (-↑(y*scale : Nat) : Int) = ↑((x-y)*scale : Nat) := by
    rw [← Int.sub_eq_add_neg,Nat.sub_mul,Int.ofNat_sub (Nat.mul_le_mul_right scale bound)]
  exact Eq.trans (total (not_nan x) nn (finite fits) fin
    (positive_sign x) (units fits) neg eq)
    (ratio (Nat.le_trans (Nat.sub_le x y) fits) scale_pos rfl)

end JsProof.Test262.UriBits
