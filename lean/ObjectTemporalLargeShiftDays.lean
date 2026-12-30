import ObjectTemporalShiftErrorFailure

/-!
CalendarDateAdd regulates the original day in a potentially very large
year. That intermediate date only has to be a valid ISO date. Fold the
weeks into the final day count before checking the range. No conversion
through a fixed-width day number or floating-point millisecond value.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.LargeShift
open Values (Number Text)
open Rounding (Civil)
open Constrain (count)
variable {a b : Civil} {d : Duration} {day : Int} {v : Payload}

def balance (a : Civil) (d : Duration) := a.months (count false d)
def offset (d : Duration) := d.days + 7 * d.weeks
def target (a : Civil) (d : Duration) := (balance a d).date.epochDays + offset d

def calendar (a : Civil) (d : Duration) : Bool :=
  let b := balance a d
  b.date.valid && decide (b.index = a.index + count false d) &&
    decide (target a d < -100000001 ∨ 100000001 < target a d)

structure Outside (a : Civil) (d : Duration) : Prop where
  index : (balance a d).index = a.index + d.years * 12 + d.months
  constrain : (balance a d).date.day =
    min a.date.day (days (balance a d).date.year (balance a d).date.month)
  valid : (balance a d).date.valid = true
  days : target a d - (balance a d).date.epochDays = d.days + 7 * d.weeks
  range : target a d < -100000001 ∨ 100000001 < target a d
  excluded : ∀ result : Date, result.epochDays = target a d → result.date = false

theorem impossible (outside : day < -100000001 ∨ 100000001 < day)
    (result : Date) (hit : result.epochDays = day) : result.date = false := by
  cases eq : result.date with
  | false => rfl
  | true =>
    have range := ((dateTime_iff result {hour := 12}).mp eq).2.2.1
    rw [hit] at range
    exact False.elim (outside.elim (Int.not_lt.mpr range.1) (Int.not_lt.mpr range.2))

theorem outside (h : calendar a d = true) : Outside a d := by
  rw [calendar,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
  refine ⟨?_,rfl,h.1.1,?_,h.2,impossible h.2⟩
  · rw [h.1.2,Int.add_assoc]
    rfl
  · rw [target,Int.add_comm,Int.add_sub_cancel]
    rfl

end JsProof.Objects.Temporal.LargeShift
