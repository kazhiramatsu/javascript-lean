import ObjectIntlDurationReturn
import Test262JSONDecimal
import Test262DecimalEquiv
import Test262Reflexivity

/-!
Two finite Number operations used on time components. The sign reversal
is an actual unary minus followed by binary addition of +0, so it produces
+0 for a zero operand. The extra nanosecond is also a rounded addition,
with a checked exact result rather than an unspecified real sum.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration
open Values
open JsProof.Test262
set_option exponentiation.threshold 4096

def Accurate (n : Nat) :=
  (Number.ofNat n).finiteUnits = some (false,n*NumberOps.scale)

def flipped (n : Nat) := if n = 0 then Number.ofNat 0 else (Number.ofNat n).negate
def signed (neg : Bool) (n : Nat) := if neg then flipped n else Number.ofNat n
def integerOf (neg : Bool) (n : Nat) : Int := if neg then -Int.ofNat n else Int.ofNat n

variable {n : Nat}

theorem within (small : n ≤ 2^53) : Accurate n := Number.natural_exact small

theorem Accurate.exact (ok : Accurate n) : NumberOps.Exact (.number (.ofNat n)) n := by
  rw [NumberOps.Exact,NumberOps.numerator,ok]
  rfl

theorem Accurate.signed (ok : Accurate n) (neg : Bool) :
    NumberOps.Exact (.number (signed neg n)) (integerOf neg n) := by
  cases neg with
  | false => exact ok.exact
  | true =>
    by_cases z : n = 0
    · subst n; exact ok.exact
    · rw [Duration.signed,flipped,ite_eq_right z]
      exact opposite ok.exact

private theorem inverted (ok : Accurate n) :
    (Number.ofNat n).negate.finiteUnits = some (true,n*NumberOps.scale) := by
  unfold Accurate at ok
  generalize Number.ofNat n = x at ok ⊢
  cases x with
  | nan => cases ok
  | signed s m =>
    rw [Number.finiteUnits] at ok
    split at ok
    next lt =>
      obtain ⟨rfl,e⟩ := Prod.mk.inj (Option.some.inj ok)
      rw [Number.negate,Number.finiteUnits,ite_eq_left lt,e]
      rfl
    next => cases ok

private theorem roundtrip {x : Number} {b : Bool} {m : Nat}
    (input : x.finiteUnits = some (b,m)) :
    Decimal.Rounded b m NumberOps.scale x :=
  (Decimal.ofRatio_iff b m NumberOps.scale x).mp (Decimal.finite_roundtrip input)

private theorem negativeZero : JSONDecimal.Adds (Number.ofNat 0).negate (.ofNat 0) (flipped 0) :=
  JSONDecimal.add_iff.mp (by kernel_rfl)

private theorem one_ne : decide (Number.ofNat 1 = Number.negZero) = false := by kernel_rfl

private theorem regular {x y z : Number} {a b : Int} {s : Bool} {m : Nat}
    (left : NumberOps.numerator (.number x) = some a)
    (right : NumberOps.numerator (.number y) = some b)
    (sign : JSONDecimal.negativeSum x y (a+b) = s)
    (mag : (a+b).natAbs = m)
    (val : z.finiteUnits = some (s,m)) :
    JSONDecimal.Adds x y z := by
  refine ⟨_,_,left,right,?_⟩
  rw [sign,mag]
  exact roundtrip val

private theorem below_zero {a : Int} (below : a < 0) (x y : Number) :
    JSONDecimal.negativeSum x y (a+0) = true := by
  rw [Int.add_zero,JSONDecimal.negativeSum,decide_eq_true below]
  rfl

private theorem positive {a : Int} {v : Nat} (sum : a = Int.ofNat v) (x : Number) :
    JSONDecimal.negativeSum x (.ofNat 1) a = false := by
  have nonneg : ¬ Int.ofNat v < 0 := Int.not_lt.mpr (Int.natCast_nonneg v)
  rw [sum,JSONDecimal.negativeSum,decide_eq_false nonneg,one_ne,Bool.and_false]
  rfl

private theorem zero : NumberOps.numerator (.number (.ofNat 0)) = some 0 := by kernel_rfl

private theorem negativeMag (v : Nat) : (-Int.ofNat v + 0).natAbs = v := by
  rw [Int.add_zero,Int.natAbs_neg];rfl

private theorem positiveMag {a : Int} {v : Nat} (sum : a = Int.ofNat v) :
    a.natAbs = v := by rw [sum];rfl

private theorem minusZero (x : Number) {m : Nat} (pos : 0 < m)
    (fin : x.finiteUnits = some (true,m)) : JSONDecimal.Adds x (.ofNat 0) x := by
  have below : -(Int.ofNat m) < 0 := Int.neg_lt_zero_iff.mpr (Int.ofNat_lt.mpr pos)
  have code : NumberOps.numerator (.number x) = some (-(Int.ofNat m)) := by
    rw [NumberOps.numerator,fin];rfl
  exact regular code zero (below_zero below _ _) (negativeMag _) fin

theorem Accurate.flips (ok : Accurate n) :
    JSONDecimal.Adds (Number.ofNat n).negate (.ofNat 0) (flipped n) := by
  by_cases z : n = 0
  · subst n; exact negativeZero
  rw [flipped,ite_eq_right z]
  exact minusZero _ (Nat.mul_pos (Nat.pos_of_ne_zero z) NumberOps.scale_pos) (inverted ok)

private theorem addPositiveUnits (x z : Number) {m k : Nat}
    (a : x.finiteUnits = some (false,m)) (b : z.finiteUnits = some (false,k))
    (units : m + NumberOps.scale = k) : JSONDecimal.Adds x (.ofNat 1) z := by
  have left : NumberOps.numerator (.number x) = some (Int.ofNat m) := by
    rw [NumberOps.numerator,a];rfl
  have right : NumberOps.numerator (.number (.ofNat 1)) = some (Int.ofNat NumberOps.scale) := by
    kernel_rfl
  have total : Int.ofNat m + Int.ofNat NumberOps.scale = Int.ofNat k := congrArg Int.ofNat units
  exact regular left right (positive total _) (positiveMag total) b

theorem increment (small : n+1 ≤ 2^53) :
    JSONDecimal.Adds (.ofNat n) (.ofNat 1) (.ofNat (n+1)) :=
  addPositiveUnits _ _ (within (Nat.le_trans (Nat.le_succ n) small))
    (within small) (Nat.succ_mul n NumberOps.scale).symm

end JsProof.Objects.Intl.Duration
