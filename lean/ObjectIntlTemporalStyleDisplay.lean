import ObjectIntlTemporalStyleHint
import ObjectIntlTemporalWeekdayValue

/-!
Localized en-US style patterns for the five civil inputs. The
hour cycle is h12 and time styles on a plain value never acquire a
zone label. English month and weekday names are explicit data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalStyle
open DatePlain (Shape)
open TemporalEra (decimal)
open TemporalWall (two)
open Options (ascii)
open Values (Text)

def monthName (n : Nat) : Text :=
  match n with
  | 1 => ascii "January"
  | 3 => ascii "March"
  | 8 => ascii "August"
  | _ => []

def englishWeekday (s : Shape) :=
  (ArrayJoin.item TemporalWeekday.longNames
    (Temporal.Projection.weekday (day s)%7).toNat).getD []

def calendarText (s : Shape) (d : Style) : Text :=
  let v := day s
  let compact := decide (d = .short)
  let year := if compact then two (v.year.toNat%100) else decimal v.year.toNat
  let month := if compact then decimal v.month else
    if d = .medium then (monthName v.month).take 3 else monthName v.month
  let a := if d = .full ∧ (s = .date ∨ s = .dateTime) then
    englishWeekday s ++ ascii ", " else []
  let b := if s = .yearMonth then [] else
    (if compact then ascii "/" else ascii " ") ++ decimal v.day
  let c := if s = .monthDay then [] else
    (if compact then ascii "/" else if s = .yearMonth then ascii " " else ascii ", ") ++ year
  a ++ month ++ b ++ c

def clockText (s : Shape) (t : Style) : Text :=
  let c := clock s
  let head := decimal ((c.hour+11)%12+1) ++ ascii ":" ++ two c.minute
  let rest := if t = .short then [] else ascii ":" ++ two c.second
  head ++ rest ++ ascii (if c.hour < 12 then " AM" else " PM")

def connector (d : Style) :=
  if d = .full ∨ d = .long then ascii " at " else ascii ", "

def display (s : Shape) : Request → Text
  | .date d => calendarText s d
  | .time t => clockText s t
  | .both d t =>
    match s with
    | .time => clockText s t
    | .dateTime => calendarText s d ++ connector d ++ clockText s t
    | _ => calendarText s d

def run (s : Shape) (r : Request) : Completion Text :=
  match project s r with
  | none => .typeError
  | some _ => .normal (display s r)

theorem blocked (s r) : run s r = .typeError ↔ applicable s r = false := by
  rw [← missing,run]
  cases project s r with
  | none => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | some _ => exact ⟨nofun,nofun⟩

theorem restored (s d t) : run s (.both d t) = run s (shortened s d t) := by
  cases s <;> rfl

theorem monday : englishWeekday .dateTime = weekdayHint.needle := by kernel_rfl
theorem wednesday : englishWeekday .date = ascii "Wednesday" := by kernel_rfl

end JsProof.Objects.Intl.TemporalStyle
