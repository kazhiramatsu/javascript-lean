import Test262ConstantProbe
import NumberOrder

/-! ECMA-262 2025 §21.1.2 and the propertyHelper.js trial values.
The finite bounds use the existing binary64 model, including its
subnormal encodings. All comparisons are independent of host Float. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.NumberSurface
open Values

inductive Constant where
  | maximum | minimum | nan | positive | negative
  | maxSafe | minSafe | epsilon | sqrtHalf
  deriving Repr, Lean.ToExpr, DecidableEq

def Constant.name : Constant → String
  | .maximum => "MAX_VALUE"
  | .minimum => "MIN_VALUE"
  | .nan => "NaN"
  | .positive => "POSITIVE_INFINITY"
  | .negative => "NEGATIVE_INFINITY"
  | .maxSafe => "MAX_SAFE_INTEGER"
  | .minSafe => "MIN_SAFE_INTEGER"
  | .epsilon => "EPSILON"
  | .sqrtHalf => "SQRT1_2"

def safe := 2^53-1

def Constant.value : Constant → Number
  | .maximum => .ofBits 0x7fefffffffffffff
  | .minimum => .ofBits 1
  | .nan => .nan
  | .positive => .posInfinity
  | .negative => .negInfinity
  | .maxSafe => .ofNat safe
  | .minSafe => .ofInt (-(safe : Int))
  | .epsilon => .ofBits 0x3cb0000000000000
  | .sqrtHalf => Constants.Positive.sqrtHalf.value

theorem maximum (x : Number) (finite : x.isFinite = true) :
    x.le Constant.maximum.value = true := by
  cases x with
  | nan => cases finite
  | signed neg m =>
    have lt : m.val < Binary64.infinity := of_decide_eq_true finite
    have bound : m.val ≤ Binary64.infinity-1 := Nat.le_pred_of_lt lt
    refine (Number.le_iff _ _).mpr ⟨(by intro h; cases h),by decide,?_⟩
    cases neg with
    | false => exact Int.ofNat_le.mpr bound
    | true =>
      exact Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg m.val))
        (Int.natCast_nonneg (Binary64.infinity-1))

theorem minimum (x : Number) (positive : Number.posZero.lt x = true) :
    Constant.minimum.value.le x = true := by
  obtain ⟨_,valid,gt⟩ := (Number.lt_iff _ _).mp positive
  refine (Number.le_iff _ _).mpr ⟨by decide,valid,?_⟩
  exact Int.add_one_le_of_lt gt

theorem extrema :
    Constant.maximum.value.isFinite = true ∧ Number.posZero.lt Constant.minimum.value = true ∧
    NumberOps.numerator (.number Constant.minimum.value) = some 1 ∧
    NumberOps.numerator (.number Constant.epsilon.value) = some (2^1022) := by
  decide +kernel

-- For MAX_VALUE and MIN_VALUE the Script explicitly supplies 1.
-- The default trial is restricted to the other seven cases.
def Constant.explicitTrial : Constant → Bool
  | .minimum | .maximum => true
  | _ => false

def Constant.trial : Constant → Number
  | .minimum | .maximum => .ofNat 1
  | .nan | .positive | .negative => .posZero
  | .maxSafe => .ofNat (safe-1)
  | .minSafe => .ofInt (-((safe-1 : Nat) : Int))
  | .epsilon => .ofBits 0xbfeffffffffffffe
  | .sqrtHalf => Constants.Positive.sqrtHalf.trial

theorem different (k : Constant) : k.value ≠ k.trial := by
  cases k <;> decide +kernel

theorem trial_exact (k : Constant) (automatic : k.explicitTrial = false)
    (finite : k.value.isFinite = true) :
    ∃ u, NumberOps.numerator (.number k.value) = some u ∧
    NumberOps.numerator (.number k.trial) =
      some (if u ≤ 0 then u + NumberOps.scale else u - NumberOps.scale) := by
  refine ⟨(NumberOps.numerator (.number k.value)).getD 0,?_⟩
  cases k <;> first | contradiction | decide +kernel

theorem nonfinite_trial (k : Constant) (nonfinite : k.value.isFinite = false) :
    k.trial = .posZero := by cases k <;> first | contradiction | rfl

end JsProof.Test262.NumberSurface
