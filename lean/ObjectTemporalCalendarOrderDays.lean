import ObjectTemporalDurationOrderRule
import ObjectTemporalRoundCivil

/-!
DateDurationDays for a valid ISO reference. Balance years and months together, constrain the old day and add whole weeks. The proposed end date must recover the exact day count and pass the Temporal range check. The original days enter only the later time-duration sum.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.CalendarOrder
open Values (Number Text)
open Rounding (Civil)
open RelativeType (largest calendar nonzero)
open DurationOrder (calendarInput Compares Fixed)
variable {d a b : Duration} {p : Date} {n x y : Int}

def aligned (p : Date) (d : Duration) : Civil :=
  (Civil.mk p {}).months (d.years * 12 + d.months)

def shifted (p : Date) (d : Duration) : Int :=
  (aligned p d).date.epochDays + 7 * d.weeks

/-- Only the calendar units participate in the constrained addition.
    DateDurationDays adds the original day component after that operation. -/
def candidate (p : Date) (d : Duration) : Date :=
  if d.weeks = 0 then (aligned p d).date
  else (Rounding.propose (shifted p d * nsPerDay)).date

def good (p : Date) (d : Duration) :=
  let m := aligned p d
  let endDate := candidate p d
  m.date.valid && decide (m.index = (Civil.mk p {}).index + d.years * 12 + d.months) &&
    endDate.date && decide (endDate.epochDays = shifted p d)

def dayCount (p : Date) (d : Duration) : Option Int :=
  if calendar (largest d) then
    if good p d then some (d.days + ((candidate p d).epochDays - p.epochDays)) else none
  else some d.days

structure Applied (p : Date) (d : Duration) (b : Date) : Prop where
  index : (aligned p d).index = (Civil.mk p {}).index + d.years * 12 + d.months
  constrain : (aligned p d).date.day =
    min p.day (days (aligned p d).date.year (aligned p d).date.month)
  intermediate : (aligned p d).date.valid = true
  weeks : b.epochDays = (aligned p d).date.epochDays + 7 * d.weeks
  withinLimits : b.date = true

inductive Days (p : Date) (d : Duration) : Int → Prop where
  | direct : ¬nonzero d → Days p d d.days
  | fromCalendar {q : Date} : nonzero d → Applied p d q →
      Days p d (d.days + (q.epochDays - p.epochDays))

theorem applied (ok : good p d = true) : Applied p d (candidate p d) := by
  unfold good at ok
  dsimp only at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq] at ok
  exact ⟨ok.1.1.2,rfl,ok.1.1.1,ok.2,ok.1.2⟩

theorem counted (hit : dayCount p d = some n) : Days p d n := by
  unfold dayCount at hit
  split at hit
  · next used =>
    split at hit
    · next ok =>
      cases hit
      exact .fromCalendar ((RelativeType.first d).mp used) (applied ok)
    · cases hit
  · next skipped =>
    cases hit
    exact .direct (fun h => skipped ((RelativeType.first d).mpr h))

def total (p : Date) (d : Duration) : Option Int := do
  let day ← dayCount p d
  let full := { d with days := day }.normalized
  if full.natAbs < 1000000000 * 2^53 then some full else none

theorem summed (hit : total p d = some n) :
    ∃ k, Days p d k ∧ Fixed { d with days := k } n := by
  obtain ⟨k,days,ok⟩ := Assign.bind_some_iff.mp hit
  dsimp only at ok
  split at ok
  · next safe =>
    cases ok
    exact ⟨k,counted days,⟨by simp only [Duration.normalized,Int.add_assoc],safe⟩⟩
  · cases ok

end JsProof.Objects.Temporal.CalendarOrder
