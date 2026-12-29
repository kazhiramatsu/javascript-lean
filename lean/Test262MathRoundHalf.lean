import Test262MathRoundClose
import Test262MathDualTenth
import ObjectMathRound

/-!
Number addition of one half through the same signed integer arithmetic and binary64 rounding as general compound expressions. The strict lower bound on negative magnitudes excludes exact cancellation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathRound
open JsProof.Values
open Binary64 (units infinity unit)
open Decimal (scale lower rank)

open Compound.ArithmeticNumber (sum)

def halfNumber : Number := .signed false ⟨4602678819172646912,by decide⟩

theorem half_read : halfNumber.finiteUnits = some (false,half) := by rfl

def shiftedNumber (negative : Bool) (t : Nat) := Number.fromMagnitude negative (rank t 1)

theorem rerank (negative : Bool) (t : Nat) :
    Decimal.ofRatio negative t scale = some (shiftedNumber negative t) := by
  have ok := (Decimal.rank_nearest t (by decide : 0 < 1)).scale_congr
    (p:=t*scale) (by decide) Decimal.scale_pos (by rw [Nat.mul_one])
  rw [Decimal.ofRatio,ite_eq_right (Nat.ne_of_gt Decimal.scale_pos),
    (Decimal.nearest_iff _ Decimal.scale_pos _).mp ok]
  rfl

theorem joined (s : Bool) {u H : Nat} (large : s = true → H < u) :
    let z := Binary64.signedCode s u + (H : Int)
    decide (z < 0) = s ∧ z.natAbs = shiftedBy s u H := by
  cases s
  · change decide ((u:Int) + H < 0) = false ∧ ((u:Int)+H).natAbs = u+H
    rw [← Int.natCast_add]
    exact ⟨decide_eq_false (Int.not_lt_of_ge (Int.natCast_nonneg _)),rfl⟩
  · change decide (-(u:Int) + H < 0) = true ∧ (-(u:Int)+H).natAbs = u-H
    have less := large rfl
    have eq : -(u:Int)+H = -((u-H:Nat):Int) := by
      rw [Int.natCast_sub (Nat.le_of_lt less),Int.neg_sub,Int.sub_eq_add_neg,Int.add_comm]
    rw [eq,Int.natAbs_neg]
    exact ⟨decide_eq_true (Int.neg_neg_of_pos (Int.natCast_pos.mpr (Nat.sub_pos_of_lt less))),rfl⟩

theorem numerator (read : x.finiteUnits = some (s,u)) :
    NumberOps.numerator (.number x) = some (Binary64.signedCode s u) := by
  rw [NumberOps.numerator,read]
  rfl

theorem sum_half (read : x.finiteUnits = some (s,u)) (large : s = true → half < u) :
    sum x halfNumber = some (shiftedNumber s (shift s u)) := by
  have finiteX : x.isFinite = true :=
    (NumberOps.isFinite_numerator (.number x)).mpr (by rw [numerator read]; rfl)
  have present : x.isNaN = false := by
    obtain ⟨m,rfl,_⟩ := MathIntegral.finite_data read
    rfl
  have pos : ObjectBox.sign halfNumber = false := rfl
  have right : NumberOps.numerator (.number halfNumber) = some (half : Int) := numerator half_read
  rw [sum,present,finiteX,show halfNumber.isFinite = true from rfl,
    show halfNumber.isNaN = false from rfl]
  change ObjectBox.numeric false x halfNumber = _
  rw [ObjectBox.numeric,numerator read,right]
  dsimp only [Bind.bind,Option.bind,Bool.false_eq_true,↓reduceIte]
  have z := joined s large
  rw [pos,Bool.and_false,Bool.or_false,z.1,z.2]
  exact rerank s (shift s u)

end JsProof.Test262.MathRound
