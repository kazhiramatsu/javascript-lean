import ObjectIntlTemporalOverlapRequest
import ObjectTemporalProjection
import Test262Reflexivity

/-!
Temporal §§15.6.15–19. A plain value formats a wall reading directly.
The reference day of a partial date can lie outside the range of PlainDate.
For a full date-time keep the submillisecond remainder separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalLimit
open Temporal (Date Time Payload)
open Values (Text)
open Options (ascii)

inductive Shape where
  | date | dateTime | yearMonth
  deriving Repr, DecidableEq, Lean.ToExpr

def Shape.shape : Shape → DatePlain.Shape
  | .date => .date
  | .dateTime => .dateTime
  | .yearMonth => .yearMonth

def Shape.family (s : Shape) := s.shape.family
def Shape.id : Shape → String
  | .date => "Date"
  | .dateTime => "DateTime"
  | .yearMonth => "YearMonth"

def shapes : List Shape := [.date,.dateTime,.yearMonth]

inductive Calendar where
  | iso | gregorian
  deriving Repr, DecidableEq, Lean.ToExpr

def Calendar.id : Calendar → Text
  | .iso => ascii "iso8601"
  | .gregorian => ascii "gregory"

def calendars := [Calendar.iso,.gregorian]

def civil (s : Shape) (high : Bool) : Date :=
  if high then ⟨275760,9,if s = .yearMonth then 1 else 13⟩
  else ⟨-271821,4,if s = .yearMonth then 1 else 19⟩

def clock (s : Shape) (high : Bool) : Time :=
  if s ≠ .dateTime then {hour:=12}
  else if high then ⟨23,59,59,999,999,999⟩ else {nanosecond:=1}

def payload (s : Shape) (high : Bool) : Payload :=
  match s with
  | .date => .date (civil s high)
  | .dateTime => .dateTime (civil s high) (clock s high)
  | .yearMonth => .yearMonth (civil s high)

def parts (s high) := TemporalOverlap.withTime
  (TemporalOverlap.civilDate (civil s high)) (clock s high)
def ns (s high) := (civil s high).utc (clock s high)
def ms (s high) := DatePrimitive.millis (parts s high)
def tailNS (s : Shape) (high : Bool) : Int := (clock s high).microsecond*1000+(clock s high).nanosecond

def compatible (s : Shape) (value target : Calendar) : Bool :=
  decide (value = target ∨ (value = .iso ∧ s ≠ .yearMonth))

theorem accepted (s c) : compatible s c c = true := by
  apply decide_eq_true
  exact Or.inl rfl

theorem partial_requires (c target) : compatible .yearMonth c target = true ↔ c = target := by
  cases c <;> cases target <;> decide +kernel

structure Unclipped (s : Shape) (high : Bool) : Prop where
  valid : (payload s high).valid = true
  kind : (payload s high).family = s.family
  fields : TemporalOverlap.wall (payload s high) = some (parts s high)
  exactNs : ns s high = ms s high*1000000+tailNS s high
  rounded : ns s high / 1000000 = ms s high
  remainder : 0 ≤ tailNS s high ∧ tailNS s high < 1000000
  legacy : Dates.Epoch.clip (ms s high) =
    if s = .yearMonth ∧ high then .finite (ms s high) else .invalid

theorem unclipped (s high) : Unclipped s high := by
  cases s <;> cases high <;> exact ⟨by kernel_rfl, rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by decide +kernel, by kernel_rfl⟩

theorem precise :
    ns .dateTime false = -Temporal.limit - Temporal.nsPerDay + 1 ∧
    ns .dateTime true = Temporal.limit + Temporal.nsPerDay - 1 ∧
    (civil .dateTime false).dateTime {} = false ∧
    (civil .yearMonth false).date = false ∧
    (civil .yearMonth false).yearMonth = true := by decide +kernel

theorem chronological (s) : ns s false < ns s true := by cases s <;> decide +kernel

theorem weekdays :
    Temporal.Projection.weekday (civil .date false) = 1 ∧
    Temporal.Projection.weekday (civil .date true) = 6 := by decide +kernel

end JsProof.Objects.Intl.TemporalLimit
