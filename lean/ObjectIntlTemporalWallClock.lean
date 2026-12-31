import ObjectTemporalStrings
import ObjectIntlTemporalOverlapRequest
import Test262Reflexivity

/-!
Temporal §§15.6.4, 15.7. Plain wall-clock inputs use UTC arithmetic.
No transition database lookup or disambiguation of a skipped local
date or hour is required for these operands.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalWall
open Values (Text)
open Temporal (Date Time Family Payload)
open Options (ascii)

inductive City where
  | apia | la
  deriving Repr, Lean.ToExpr, DecidableEq

def City.id : City → String
  | .apia => "apia"
  | .la => "los_angeles"

def City.zone : City → String
  | .apia => "Pacific/Apia"
  | .la => "America/Los_Angeles"

def City.source : City → Text
  | .apia => ascii "2011-12-30T12:00:00"
  | .la => ascii "2026-03-08T02:00:00"

def City.date : City → Date
  | .apia => ⟨2011,12,30⟩
  | .la => ⟨2026,3,8⟩

def City.time : City → Time
  | .apia => {hour:=12}
  | .la => {hour:=2}

inductive Shape where
  | dateTime | date | time
  deriving Repr, Lean.ToExpr, DecidableEq

def Shape.id : Shape → String
  | .dateTime => "pdt"
  | .date => "pd"
  | .time => "pt"

def Shape.form : Shape → DatePlain.Shape
  | .dateTime => .dateTime
  | .date => .date
  | .time => .time

def Shape.family (s : Shape) : Family := s.form.family

def value (s : Shape) (c : City) : Payload :=
  match s with
  | .dateTime => .dateTime c.date c.time
  | .date => .date c.date
  | .time => .time c.time

def day (s : Shape) (c : City) : Date := if s = .time then ⟨1970,1,1⟩ else c.date
def clock (s : Shape) (c : City) : Time := if s = .date then {hour:=12} else c.time
def nanos (s c) := (day s c).utc (clock s c)

def civil (s c) := TemporalOverlap.withTime (TemporalOverlap.civilDate (day s c)) (clock s c)

theorem parsed (s : Shape) (c : City) : Temporal.ISO.Parsed s.family c.source ⟨value s c,.utc⟩ := by
  apply Temporal.ISO.parsed
  cases s <;> cases c <;> kernel_rfl

theorem valid (s c) : (value s c).valid = true ∧ (value s c).family = s.family := by
  cases s <;> cases c <;> exact ⟨by kernel_rfl,rfl⟩

def adjust (zone : Int → Int) (plain : Bool) (ns : Int) :=
  ns + if plain then 0 else zone ns

theorem wallClock (s c) : TemporalOverlap.wall (value s c) = some (civil s c) := by
  cases s <;> cases c <;> rfl

theorem ignores (s c) (zone : Int → Int) :
    adjust zone true (nanos s c) = DatePrimitive.millis (civil s c)*1000000 := by
  rw [adjust,ite_eq_left rfl,Int.add_zero]
  cases s <;> cases c <;> kernel_rfl

theorem reverseTime : nanos .time .la < nanos .time .apia := by decide +kernel
theorem forwardDate : nanos .date .apia < nanos .date .la ∧
    nanos .dateTime .apia < nanos .dateTime .la := by decide +kernel

end JsProof.Objects.Intl.TemporalWall
