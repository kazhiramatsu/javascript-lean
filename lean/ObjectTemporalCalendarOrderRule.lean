import ObjectTemporalCalendarOrderDays

/-!
Compare a pair of duration records with a plain ISO reference. Even when the caller supplied an anchor, equal records return zero immediately and day-only records preserve their original counts.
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

def compareAt (p : Date) (a b : Duration) : Option Int := do
  if a = b then return 0
  if calendarInput a b then
    let x ← total p a
    let y ← total p b
    return DurationOrder.order x y
  return DurationOrder.order a.normalized b.normalized

inductive Compared (p : Date) (a b : Duration) : Int → Prop where
  | identical : a = b → Compared p a b 0
  | fixed {n : Int} : a ≠ b → ¬(nonzero a ∨ nonzero b) →
      Fixed a a.normalized → Fixed b b.normalized → Compares a.normalized b.normalized n →
      Compared p a b n
  | calendarDate {m k x y n : Int} : a ≠ b → (nonzero a ∨ nonzero b) →
      Days p a m → Fixed {a with days := m} x → Days p b k → Fixed {b with days := k} y →
      Compares x y n → Compared p a b n

theorem compared (left : a.valid = true) (right : b.valid = true)
    (ok : compareAt p a b = some n) : Compared p a b n := by
  unfold compareAt at ok
  split at ok
  · next same =>
    cases ok
    exact .identical same
  · next diff =>
    split at ok
    · next used =>
      obtain ⟨x,one,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨y,two,answer⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨m,ma,xa⟩ := summed one
      obtain ⟨k,kb,yb⟩ := summed two
      cases answer
      exact .calendarDate diff ((DurationOrder.calendar_iff ..).mp used) ma xa kb yb
        (DurationOrder.ordered x y)
    · next skipped =>
      cases ok
      exact .fixed diff (fun h => skipped ((DurationOrder.calendar_iff ..).mpr h))
        (DurationOrder.fixed left) (DurationOrder.fixed right) (DurationOrder.ordered ..)

end JsProof.Objects.Temporal.CalendarOrder
