import ObjectTemporalDuration
import ObjectTemporalObservedValidation

/-!
DefaultTemporalLargestUnit, LargerOfTwoTemporalUnits and the last relative-date guard shared by rounding and totaling. The first nonzero calendar component is decisive even when the requested unit is finer than a day.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.RelativeType
open Values (Number Text)

open Options (Measure)
open Observed (rank)

def largest (d : Duration) : Measure :=
  if d.years ≠ 0 then .year
  else if d.months ≠ 0 then .month
  else if d.weeks ≠ 0 then .week
  else if d.days ≠ 0 then .day
  else if d.hours ≠ 0 then .hour
  else if d.minutes ≠ 0 then .minute
  else if d.seconds ≠ 0 then .second
  else if d.milliseconds ≠ 0 then .millisecond
  else if d.microseconds ≠ 0 then .microsecond
  else .nanosecond

def calendar (u : Measure) := decide (rank u < rank .day)

theorem category (u : Measure) :
    calendar u = true ↔ u = .year ∨ u = .month ∨ u = .week := by
  cases u <;> decide

def nonzero (d : Duration) := d.years ≠ 0 ∨ d.months ≠ 0 ∨ d.weeks ≠ 0

theorem first (d : Duration) : calendar (largest d) = true ↔ nonzero d := by
  unfold largest nonzero
  split
  · exact iff_of_true rfl (Or.inl (by assumption))
  · next year =>
    split
    · exact iff_of_true rfl (Or.inr (Or.inl (by assumption)))
    · next month =>
      split
      · exact iff_of_true rfl (Or.inr (Or.inr (by assumption)))
      · next week =>
        have none : ¬(d.years ≠ 0 ∨ d.months ≠ 0 ∨ d.weeks ≠ 0) :=
          fun h => h.elim year (fun e => e.elim month week)
        apply iff_of_false _ none
        repeat' first | split | exact Bool.false_ne_true

def larger (a b : Measure) : Measure := if rank a ≤ rank b then a else b

theorem largeCalendar (a b : Measure) :
    calendar (larger a b) = true ↔ calendar a = true ∨ calendar b = true := by
  unfold calendar larger
  split
  · next le =>
    rw [decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨Or.inl,fun h => h.elim id (fun k => Nat.lt_of_le_of_lt le k)⟩
  · next gt =>
    rw [decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨Or.inr,fun h => h.elim (fun k => Nat.lt_trans (Nat.lt_of_not_ge gt) k) id⟩

def requiresDate (d : Duration) (u : Measure) := calendar (largest d) || calendar u

theorem needs (d : Duration) (u : Measure) :
    requiresDate d u = true ↔ nonzero d ∨ calendar u = true := by
  rw [requiresDate,Bool.or_eq_true,first]

theorem smallest (d : Duration) (u : Measure) :
    requiresDate d (larger (largest d) u) = true ↔ requiresDate d u = true := by
  rw [requiresDate,requiresDate,Bool.or_eq_true,largeCalendar,Bool.or_eq_true]
  exact ⟨fun h => h.elim Or.inl id,fun h => .inr h⟩

end JsProof.Objects.Temporal.RelativeType
