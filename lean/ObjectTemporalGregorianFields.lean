import ObjectTemporalCivilEra
import ObjectTemporalProjection
import ObjectTemporalCalendarId

/-!
Project Gregorian fields using the era rules on the actual ISO date.
A zoned value keeps an epoch payload and a separate time zone. Reading
the stored identifiers is independent of every transition table.
Only UTC supports a zoned date projection here.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Gregorian
open Values (Number Text)

open Projection (Scalar)
open Options (ascii)

def id := ascii "gregory"

theorem supported : CalendarId.known id = true := by decide

def era (d : Date) := Civil.Eras.read (Civil.System.fixed .gregory).eras ⟨d.year,d.month,d.day⟩

theorem current (d : Date) (positive : d.year > 0) :
    era d = some ⟨"ce",d.year⟩ := by
  change some (Civil.pair "ce" "bce" d.year) = _
  rw [Civil.pair,ite_eq_left positive]

theorem previous (d : Date) (nonpositive : d.year ≤ 0) :
    era d = some ⟨"bce",1 - d.year⟩ := by
  change some (Civil.pair "ce" "bce" d.year) = _
  rw [Civil.pair,ite_eq_right (Int.not_lt_of_ge nonpositive)]

inductive Zone where
  | plain | utc | madrid
  deriving Repr, DecidableEq, Lean.ToExpr

def Zone.name : Zone → Option Text
  | .plain => none
  | .utc => some (ascii "UTC")
  | .madrid => some (ascii "Europe/Madrid")

def Zone.parse (name : Text) : Option Zone :=
  if name = ascii "UTC" then some .utc else if name = ascii "Europe/Madrid" then some .madrid
  else none

theorem retained {x z} (ok : Zone.parse x = some z) : z.name = some x ∧ z ≠ .plain := by
  unfold Zone.parse at ok
  split at ok
  next h => cases ok; subst x; exact ⟨rfl,fun h => nomatch h⟩
  next =>
    split at ok
    next h => cases ok; subst x; exact ⟨rfl,fun h => nomatch h⟩
    next => cases ok

def date (v : Payload) (z : Zone) : Option Date :=
  match v,z with
  | .date d,.plain | .dateTime d _,.plain | .yearMonth d,.plain => some d
  | .zonedUTC ns,.utc => (Rounding.utc ns).map (·.date)
  | _,_ => none

def read (v : Payload) (z : Zone) : String → Option Scalar
  | "calendarId" => some (.text id)
  | "timeZoneId" => z.name.map Scalar.text
  | "era" => do return .text (ascii (← era (← date v z)).name)
  | "eraYear" => do return .integer (← era (← date v z)).year
  | _ => none

theorem independent (ns : Int) :
    read (.zonedUTC ns) .madrid "calendarId" = some (.text id) ∧
    read (.zonedUTC ns) .madrid "timeZoneId" = some (.text (ascii "Europe/Madrid")) ∧
    date (.zonedUTC ns) .madrid = none := ⟨rfl,rfl,rfl⟩

end JsProof.Objects.Temporal.Gregorian
