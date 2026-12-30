import Test262TemporalDurationTablesOperand

/-!
PlainTime uses only the time fields of a valid duration. Its clock
wraps within the day even when the discarded calendar fields are at
their maximum. Instant, UTC, ISO civil and Duration receivers reuse
their respective arithmetic rules.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationTables
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Fixture Live Ready Shared New Enters MemberLookup)
open TemporalDurationReject (Fields Argument Pristine Prepared Access AnyField)
open TemporalDurationLimit (Source Row Pair Pairs Loaded Unpack Destructure Use Active)
open TemporalDurationString (Ambient Stored)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available Walk durationKeys)
open TemporalHelpers (Helper)
open TemporalLex (Reader Tokens take word string)
open Rounding (orient checkedClock Balanced)

def clockPart (d : Duration) : Duration :=
  {d with years := 0, months := 0, weeks := 0, days := 0}

def step (sub : Bool) (d : Duration) : Payload → Option Payload
  | .time a => (checkedClock (a.ns + orient sub (clockPart d).normalized)).map Payload.time
  | v => DurationTime.shift v sub d

inductive Advanced (sub : Bool) (d : Duration) : Payload → Payload → Prop where
  | clock {a b : Time} : Balanced (a.ns + orient sub (clockPart d).normalized) b →
      Advanced sub d (.time a) (.time b)
  | other {a b} : a.family ≠ Family.time → DurationTime.Shift sub d a b →
      Advanced sub d a b

variable {S : Type} {r : Realm} {w t u : World S} {s : Site} {i j fn : ObjectId}
  {d : Duration} {x y : Payload} {v : V} {a : Source} {row : Row} {sub : Bool}

theorem advanced (ok : step sub d x = some y) : Advanced sub d x y := by
  cases x <;> try exact .other (by intro eq; cases eq) (DurationTime.shifted ok)
  case time a =>
    rw [step] at ok
    cases run : checkedClock (a.ns + orient sub (clockPart d).normalized) with
    | none => rw [run] at ok; cases ok
    | some b =>
      rw [run] at ok
      cases ok
      exact .clock (Rounding.balanced run)

theorem Advanced.valid (h : Advanced sub d x y) : y.valid = true := by
  cases h with
  | clock b => exact b.valid
  | other _ move => exact move.valid

theorem Advanced.family (h : Advanced sub d x y) : y.family = x.family := by
  cases h with
  | clock => rfl
  | other _ move => exact move.family

theorem calendar_irrelevant (t : Time) (sub : Bool) (d : Duration) (y m w n : Int) :
    step sub {d with years := y, months := m, weeks := w, days := n} (.time t) =
      step sub d (.time t) := rfl

end JsProof.Test262.TemporalDurationTables
