import ObjectIntlTemporalLongDayLegacy
import ObjectIntlTemporalZoneCivil

/-!
The offset formatter is +00:00. The PlainDate projection consumes the
full source, including its time, then keeps the date only. The Instant
has a different absolute time. Its civil day still matches the baseline.
An arbitrary consistent table of weekday names suffices.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalLongDay
open Temporal (Payload Family)
open Values (Text)
open Options (ascii)

inductive Case where
  | dateTime | date | instant
  deriving Repr, DecidableEq, Lean.ToExpr

def cases := [Case.dateTime,.date,.instant]
def Case.id : Case → String
  | .dateTime => "datetime"
  | .date => "date"
  | .instant => "instant"

def Case.family : Case → Family
  | .dateTime => .dateTime
  | .date => .date
  | .instant => .instant

def input (k : Case) := if k = .instant then instant else plain
def payload : Case → Payload
  | .dateTime => .dateTime day localTime
  | .date => .date day
  | .instant => .instant (day.utc offsetTime)

def noon : Temporal.Time := {hour:=12}
def time : Case → Temporal.Time
  | .dateTime => localTime
  | .date => noon
  | .instant => offsetTime

def reading (k : Case) := day.utc (time k)
def index (ns : Int) := ((ns / 86400000000000 + 4) % 7).toNat
def baseline := index (ms * 1000000)
def spelling (n : Nat) := (ArrayJoin.item TemporalWeekday.longNames n).getD []

theorem parses (k) : Temporal.ISO.Parsed k.family (input k) ⟨payload k,.utc⟩ := by
  apply Temporal.ISO.parsed
  cases k <;> kernel_rfl

theorem valid (k) : (payload k).valid = true ∧ (payload k).family = k.family := by
  cases k <;> exact ⟨by kernel_rfl,rfl⟩

def observed : Payload → Option Int
  | .instant n => some (n+0)
  | .date d => some (d.utc noon)
  | .dateTime d t => some (d.utc t)
  | _ => none

theorem adjusted (k) : observed (payload k) = some (reading k) := by
  cases k <;> kernel_rfl

theorem sameDay (k) : index (reading k) = baseline ∧
    index (reading k) = (Temporal.Projection.weekday day % 7).toNat := by
  cases k <;> decide +kernel

theorem dateMatch (f : Nat → Text) (k) :
    f (index (reading k)) = f baseline := congrArg f (sameDay k).1

theorem differs : reading .instant + 3600000000000 = reading .dateTime ∧
    reading .instant ≠ reading .dateTime := by decide +kernel

theorem thursday : baseline = 4 ∧ spelling baseline = ascii "Thursday" := by decide +kernel

end JsProof.Objects.Intl.TemporalLongDay
