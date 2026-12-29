import Test262CompoundNumbers
import Test262DecimalEquiv

/-!
Every loop counter is represented exactly. Increment or decrement uses binary64 addition with the original sign-of-zero rule, so a transition from −1 to zero yields the positive zero consumed by the body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathDual
open JsProof.Values JsProof.Objects
open Compound.ArithmeticNumber (sum quotient)
open NumberOps (numerator scale)


abbrev Small (i : Int) := i.natAbs ≤ 2^53

theorem within {b : Nat} (lo : -(b:Int) ≤ i) (hi : i ≤ (b:Int)) :
    i.natAbs ≤ b := by
  cases i with
  | ofNat n => exact Int.ofNat_le.mp hi
  | negSucc n =>
    have lt := Int.neg_le_neg lo
    rw [Int.neg_neg] at lt
    exact Int.ofNat_le.mp lt

theorem int_code (i : Int) (k : Nat) :
    Binary64.signedCode (decide (i < 0)) (i.natAbs * k) = i * k := by
  have mult (s : Bool) (n : Nat) :
      Binary64.signedCode s (n * k) = Binary64.signedCode s n * k := by
    cases s
    · exact Int.natCast_mul n _
    · change -(↑(n * k) : Int) = -(n:Int) * k
      rw [Int.natCast_mul,Int.neg_mul]
  rw [mult,Binary64.signedCode_int]

theorem units (small : Small i) :
    numerator (.number (.ofInt i)) = some (i * scale) := by
  rw [numerator,Number.int_exact small,Option.map_some]
  exact congrArg some (int_code i scale)

theorem finite (small : Small i) : (Number.ofInt i).isFinite = true := by
  apply (NumberOps.isFinite_numerator (.number (.ofInt i))).mpr
  rw [units small]
  rfl

theorem numeric (small : Small i) : (Number.ofInt i).isNaN = false := by
  have f := finite small
  cases eq : Number.ofInt i with
  | nan => rw [eq] at f; cases f
  | signed => rfl

theorem sign (small : Small i) : ObjectBox.sign (.ofInt i) = decide (i < 0) := by
  have f := Number.int_exact small
  cases eq : Number.ofInt i with
  | nan => rw [eq] at f; cases f
  | signed neg m =>
    rw [eq,Number.finiteUnits] at f
    split at f
    · have same := (Prod.mk.inj (Option.some.inj f)).1
      exact (Binary64.pack_fields neg (Nat.lt_trans m.isLt
        (show Binary64.infinity+1 < Binary64.signBit from by decide))).1.trans same
    · cases f

theorem scaled_sign (i : Int) : decide (i * (scale:Int) < 0) = decide (i < 0) := by
  have pos : (0:Int) < scale := Int.natCast_pos.mpr NumberOps.scale_pos
  by_cases a : i < 0
  · rw [decide_eq_true a,decide_eq_true (Int.mul_neg_of_neg_of_pos a pos)]
  · have a := Int.not_lt.mp a
    rw [decide_eq_false (Int.not_lt_of_ge a),
      decide_eq_false (Int.not_lt_of_ge (Int.mul_nonneg a (Int.le_of_lt pos)))]

theorem addition_sign (i j : Int) :
    (decide ((i+j)*(scale:Int) < 0) ||
      (((i+j)*(scale:Int)).natAbs == 0 && decide (i < 0) && decide (j < 0))) =
    decide (i+j < 0) := by
  rw [scaled_sign]
  by_cases a : i < 0
  · by_cases b : j < 0
    · rw [decide_eq_true (Int.add_neg a b),Bool.true_or]
    · rw [decide_eq_false b,Bool.and_false,Bool.or_false]
  · rw [decide_eq_false a,Bool.and_false,Bool.false_and,Bool.or_false]

theorem exact_add (a : Small i) (b : Small j) (c : Small (i+j)) :
    sum (.ofInt i) (.ofInt j) = some (.ofInt (i+j)) := by
  rw [sum,numeric a,numeric b,finite a,finite b]
  change ObjectBox.numeric false (.ofInt i) (.ofInt j) = _
  rw [ObjectBox.numeric,units a,units b]
  dsimp only [Bind.bind,Option.bind]
  rw [← Int.add_mul,sign a,sign b,addition_sign,Int.natAbs_mul]
  rw [ite_eq_right Bool.false_ne_true,Int.natAbs_mul]
  exact Decimal.finite_roundtrip (Number.int_exact c)

end JsProof.Test262.MathDual
