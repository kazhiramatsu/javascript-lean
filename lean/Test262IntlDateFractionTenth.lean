import ObjectIntlDateFraction
import Test262IntlDateFractionSyntax
import Test262Decimal
import Test262NumberSurfaceConstants

/-!
The exact binary64 predecessor of one bounds the nearest encoding of every signed tenth with a single fractional digit and zero integer part. No floating-point computation or case table is used.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateFraction
open Values Objects


open Values.Binary64 (units units_lt infinity)
open Decimal (scale error point Rounded Nearest)
open Intl.DateFraction (Tiny)
set_option exponentiation.threshold 4096

def belowOne := 0x3fefffffffffffff

theorem witness : belowOne < infinity ∧ 9*scale ≤ point 10 belowOne ∧ units belowOne < scale := by
  decide +kernel

theorem limit {k m : Nat} (digit : k < 10) (rounded : Nearest (k*scale) 10 m) :
    m ≤ belowOne := by
  have low := Nat.le_trans (Nat.mul_le_mul_right scale (Nat.le_of_lt_succ digit)) witness.2.1
  have best := (rounded.2 belowOne (Nat.le_of_lt witness.1)).le
  exact Nat.le_of_not_gt fun gt => by
    have right := Decimal.point_lt (show 0 < 10 by decide) gt
    have top := Nat.le_trans low (Nat.le_of_lt right)
    rw [error,error,Values.Binary64.distance,Values.Binary64.distance,Nat.sub_eq_zero_of_le low,
       Nat.sub_eq_zero_of_le top,Nat.zero_add,Nat.zero_add] at best
    exact Nat.not_lt_of_le best (Nat.sub_lt_sub_right low right)

theorem tiny_decimal {k neg out} (digit : k < 10) (rd : Rounded neg k 10 out) : Tiny out := by
  obtain ⟨_,m,best,rfl⟩ := rd
  have below := limit digit best
  have u := Nat.lt_of_le_of_lt below witness.1
  have small : units m < scale := by
    rcases Nat.eq_or_lt_of_le below with same|lt
    · rw [same]; exact witness.2.2
    · exact Nat.lt_trans ((units_lt ..).mpr lt) witness.2.2
  refine ⟨neg,units m,?_,small⟩
  rw [Number.fromMagnitude,dite_eq_left best.1]
  exact ite_eq_left u

def signed (neg : Bool) (n : Number) := if neg then n.negate else n

def Term.value : Term → Number
  | .zero neg => signed neg .posZero
  | .minimum neg => signed neg NumberSurface.Constant.minimum.value
  | .tenth neg d => Number.fromMagnitude neg (Decimal.rank (d*scale) 10)

theorem decimal (neg d) : Rounded neg d 10 (Term.tenth neg d).value :=
  (Decimal.ofRatio_iff ..).mp rfl

theorem tiny {x : Term} (valid : x.valid = true) : Tiny x.value := by
  cases x with
  | zero neg => exact ⟨neg,0,by cases neg <;> rfl,Decimal.scale_pos⟩
  | minimum neg => exact ⟨neg,1,by cases neg <;> rfl,by decide⟩
  | tenth neg d => exact tiny_decimal (of_decide_eq_true valid) (decimal neg d)

end JsProof.Test262.IntlDateFraction
