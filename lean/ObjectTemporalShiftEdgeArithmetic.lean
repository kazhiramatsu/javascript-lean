import ObjectTemporalDayEdgeTime
import ObjectTemporalMonthOverflowLimit

/-!
Reject ambiguous month arithmetic before shifting by weeks and days. Test the date limit and the intermediate local date-time limit separately. A nonzero date part is needed to enter this branch of AddZonedDateTime.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.ShiftEdge
open Values (Number Text)

open Rounding (Civil)
open ShiftError (unregulated InvalidDay noDate)
open MonthOverflow (intermediate endDay overflow PastEnd)
variable {a : Civil} {reject : Bool} {d : Duration}

def exceeds (a : Civil) (d : Duration) :=
  let n := endDay a.date d * nsPerDay + a.time.ns
  !decide (-limit - nsPerDay < n ∧ n < limit + nsPerDay)

/-- The added date can be valid at noon but invalid with the original clock. -/
theorem excluded (bad : exceeds a d = true) (final : Date)
    (eq : final.epochDays = endDay a.date d) : final.dateTime a.time = false := by
  have no : final.dateTime a.time ≠ true := by
    intro good
    rw [Date.dateTime,Bool.and_eq_true] at good
    have inside := good.2
    rw [Date.utc,eq] at inside
    dsimp only [exceeds] at bad
    rw [inside] at bad
    cases bad
  exact Bool.eq_false_iff.mpr no

def fails (a : Civil) (reject : Bool) (d : Duration) :=
  d.valid && decide (¬ noDate d) &&
    if reject && !(unregulated a false d).valid then true
    else overflow a.date d || ((intermediate a.date d).valid && exceeds a d)

inductive Reason (a : Civil) (reject : Bool) (d : Duration) : Prop where
  | rejectDay : reject = true → InvalidDay a false d → Reason a reject d
  | date : (reject = true → (unregulated a false d).valid = true) →
      PastEnd a.date d → Reason a reject d
  | clock : (reject = true → (unregulated a false d).valid = true) →
      (intermediate a.date d).valid = true →
      (∀ final : Date, final.epochDays = endDay a.date d → final.dateTime a.time = false) →
      Reason a reject d

structure Failed (a : Civil) (reject : Bool) (d : Duration) : Prop where
  valid : d.valid = true
  calendar : ¬ noDate d
  reason : Reason a reject d

theorem failed (ok : fails a reject d = true) : Failed a reject d := by
  rw [fails,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨ok.1.1,of_decide_eq_true ok.1.2,?_⟩
  have stop := ok.2
  cases bad : (reject && !(unregulated a false d).valid) with
  | true =>
    rw [Bool.and_eq_true,Bool.not_eq_true'] at bad
    exact .rejectDay bad.1 (ShiftError.balanced bad.2)
  | false =>
    rw [bad,ite_eq_right (by decide : false ≠ true)] at stop
    have valid : reject = true → (unregulated a false d).valid = true := by
      intro yes
      rw [yes,Bool.true_and,Bool.not_eq_false'] at bad
      exact bad
    cases out : overflow a.date d with
    | true => exact .date valid (MonthOverflow.past out)
    | false =>
      rw [out,Bool.false_or,Bool.and_eq_true] at stop
      exact .clock valid stop.1 (excluded stop.2)

end JsProof.Objects.Temporal.ShiftEdge
