import Test262TemporalCalendarMismatchSlots
import Test262TemporalAccessorRealm

/-!
Calendar Date Records, [[WeekOfYear]]. See the Intl era and monthCode
proposal's calendar date fields table, note 5, and ISOWeekOfYear.
Zoned inputs in this fragment convert the epoch to the UTC local date.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWeekFields
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalAccessor (Realm Site Live)
open TemporalCalendarMismatch (Entry Loaded Stored Made readCalendar loaded represented make
  Slots attach canonical)
open CalendarId (Host)
open TemporalLex (Reader take word string)
open Assign (bind_some_iff)
open GeneratorMeta (guarded)

open Projection (Scalar)

structure YearWeek where
  year : Scalar
  week : Scalar

/-- Only the ISO calendar has a locale-independent numbering system
in the admitted calendar set. ISO itself uses the arithmetic projection. -/
def yearWeek (id : Text) (d : Date) : Option YearWeek := do
  guard (canonical id)
  if id == ascii "iso8601" then
    let pair := Projection.isoWeek d
    return ⟨.integer pair.1,.integer pair.2⟩
  return ⟨.missing,.missing⟩

def localDate : Payload → Option Date
  | .date d | .dateTime d _ => some d
  | .zonedUTC ns => do return (← Rounding.utc ns).date
  | _ => none

def project (v : Payload) (id : Text) (field : String) : Option V := do
  let d ← localDate v
  let pair ← yearWeek id d
  match field with
  | "weekOfYear" => return pair.week.value
  | "yearOfWeek" => return pair.year.value
  | _ => none

theorem iso (d : Date) :
    yearWeek (ascii "iso8601") d = some
      ⟨.integer (Projection.isoWeek d).1,.integer (Projection.isoWeek d).2⟩ := by rfl

theorem no_week {id : Text} (d : Date) (ok : canonical id = true)
    (other : (id == ascii "iso8601") = false) :
    yearWeek id d = some ⟨.missing,.missing⟩ := by
  unfold yearWeek
  rw [ok]
  dsimp only [guard,Bind.bind,Option.bind,ite_true,Pure.pure]
  rw [other]
  rfl

theorem both {v : Payload} {id : Text} {d : Date} (loc : localDate v = some d)
    (ok : canonical id = true) (other : (id == ascii "iso8601") = false) :
    project v id "weekOfYear" = some .undef ∧ project v id "yearOfWeek" = some .undef := by
  unfold project
  rw [loc]
  dsimp only [Bind.bind,Option.bind]
  rw [no_week d ok other]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.TemporalWeekFields
