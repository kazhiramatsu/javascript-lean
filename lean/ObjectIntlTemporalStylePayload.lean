import ObjectIntlTemporalStyleFields
import ObjectTemporalProjection

/-!
The civil reading attached to a plain style request has no zone
shift. Date-only partial types keep the specified reference year or
day in their validated ISO slot even when those fields are hidden.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalStyle
open DatePlain (Shape)
open Temporal (Date Time Payload)
open Options (ascii)
open Values (Text)

def label : Shape → String
  | .date => "date"
  | .dateTime => "datetime"
  | .yearMonth => "yearmonth"
  | .monthDay => "monthday"
  | .time => "time"

def partialCalendar : Shape → Bool
  | .yearMonth | .monthDay => true
  | _ => false

def calendar (s : Shape) := ascii (if partialCalendar s then "gregory" else "iso8601")

def day : Shape → Date
  | .date => ⟨2021,8,4⟩
  | .dateTime => ⟨2222,3,4⟩
  | .yearMonth => ⟨2222,1,30⟩
  | .monthDay => ⟨5678,3,4⟩
  | .time => ⟨1970,1,1⟩

def clock : Shape → Time
  | .dateTime => ⟨5,6,7,888,999,111⟩
  | .time => ⟨0,34,56,777,888,999⟩
  | _ => {hour:=12}

def value (s : Shape) : Payload :=
  match s with
  | .date => .date (day s)
  | .dateTime => .dateTime (day s) (clock s)
  | .yearMonth => .yearMonth (day s)
  | .monthDay => .monthDay (day s)
  | .time => .time (clock s)

def civil (s : Shape) :=
  TemporalOverlap.withTime (TemporalOverlap.civilDate (day s)) (clock s)

def ns (s) := (day s).utc (clock s)

theorem weekday :
    Temporal.Projection.weekday (day .dateTime) = 1 ∧
    Temporal.Projection.weekday (day .date) = 3 := by decide +kernel

theorem slots (s) : (value s).valid = true ∧ (value s).family = s.family ∧
    TemporalOverlap.wall (value s) = some (civil s) := by
  cases s <;> exact ⟨by kernel_rfl,rfl,rfl⟩

theorem instant (s) : ns s / 1000000 = DatePrimitive.millis (civil s) := by
  cases s <;> kernel_rfl

theorem exactTail (s) : ns s % 1000000 =
    Int.ofNat ((clock s).microsecond*1000+(clock s).nanosecond) := by
  cases s <;> kernel_rfl

end JsProof.Objects.Intl.TemporalStyle
