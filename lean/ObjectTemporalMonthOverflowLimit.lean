import ObjectTemporalShiftErrorFailure

/-!
CalendarDateAdd balances the month, constrains the day, adds the weeks and days, then tests the result at noon. Do not require the intermediate month to fit inside the Temporal range.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.MonthOverflow
open Values (Number Text)

open Rounding (Civil)
open Constrain (count)

def outside (epoch : Int) :=
  !decide (-100000001 ≤ epoch ∧ epoch ≤ 100000001) ||
  !decide (-limit - nsPerDay < epoch * nsPerDay + (Time.mk 12 0 0 0 0 0).ns ∧
    epoch * nsPerDay + (Time.mk 12 0 0 0 0 0).ns < limit + nsPerDay)

/-- Any ISO date returned by AddDaysToISODate with this epoch fails
    ISODateWithinLimits. In particular there is no wrapped year. -/
theorem excluded {epoch : Int} (bad : outside epoch = true)
    (date : Date) (eq : date.epochDays = epoch) : date.date = false := by
  subst epoch
  have reject : date.date ≠ true := by
    intro inside
    rw [Date.date,Date.dateTime,Bool.and_eq_true,Bool.and_eq_true] at inside
    unfold outside at bad
    unfold Date.utc at inside
    rw [inside.1.2,inside.2] at bad
    cases bad
  exact Bool.eq_false_iff.mpr reject

def intermediate (date : Date) (d : Duration) : Date :=
  ((Civil.mk date {}).months (count false d)).date

def endDay (date : Date) (d : Duration) :=
  (intermediate date d).epochDays + (d.days + 7*d.weeks)

def overflow (date : Date) (d : Duration) :=
  d.valid && (intermediate date d).valid && outside (endDay date d)

structure PastEnd (date : Date) (d : Duration) : Prop where
  valid : d.valid = true
  index : (Civil.mk (intermediate date d) {}).index =
    (Civil.mk date {}).index + count false d
  day : (intermediate date d).day = min date.day
    (days (intermediate date d).year (intermediate date d).month)
  regulated : (intermediate date d).valid = true
  limit : ∀ final : Date, final.epochDays = endDay date d → final.date = false

theorem past {date d} (h : overflow date d = true) : PastEnd date d := by
  rw [overflow,Bool.and_eq_true,Bool.and_eq_true] at h
  refine ⟨h.1.1,?_,rfl,h.1.2,excluded h.2⟩
  unfold intermediate Civil.months
  generalize (Civil.mk date {}).index + count false d = i
  change i / 12 * 12 + ((i % 12).toNat + 1 : Nat) - 1 = i
  rw [Int.natCast_add,Int.toNat_of_nonneg (Int.emod_nonneg i (by decide : (12 : Int) ≠ 0))]
  change i / 12 * 12 + (i % 12 + 1) - 1 = i
  rw [← Int.add_assoc,Int.add_sub_cancel,Int.mul_comm,Int.add_comm]
  exact Int.emod_add_mul_ediv i 12

end JsProof.Objects.Temporal.MonthOverflow
