import ObjectTemporalOffsetMismatch
import ObjectTemporalDurationTime

/-!
Instant and ZonedDateTime compare by the exact epoch. Zoned equality
also observes time-zone identity. Default differences use seconds and
hours respectively. The restricted zoned fragment has ISO calendars
and UTC or fixed zones.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.StringSeries
open Values (Number Text)
open ZoneString (Zone label)
open ISO.Bounds (zoneNS)

structure Point where
  ns : Int
  zone : Zone
  deriving DecidableEq, Lean.ToExpr, Repr

def family (zoned : Bool) : Family := if zoned then .zonedDateTime else .instant

def Point.payload (zoned : Bool) (p : Point) : Payload :=
  if zoned then .zonedUTC p.ns else .instant p.ns

theorem Point.valid {zoned : Bool} {p : Point} (ok : validInstant p.ns = true) :
    (p.payload zoned).valid = true := by cases zoned <;> exact ok

def difference (zoned since : Bool) (base arg : Point) : Duration :=
  DurationTime.balance (if zoned then 1 else 3)
    (if since then base.ns - arg.ns else arg.ns - base.ns)

theorem difference_value (zoned since : Bool) (base arg : Point) :
    (difference zoned since base arg).normalized =
      if since then base.ns - arg.ns else arg.ns - base.ns :=
  DurationTime.balance_exact _ _

def equal (zoned : Bool) (base arg : Point) :=
  decide (base.ns = arg.ns) && (!zoned || decide (base.zone = arg.zone))

theorem equal_iff (zoned : Bool) (base arg : Point) :
    equal zoned base arg = true ↔ base.ns = arg.ns ∧ (zoned = false ∨ base.zone = arg.zone) := by
  rw [equal,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_true_eq]

def compare (a b : Point) : Int := if a.ns < b.ns then -1 else if a.ns = b.ns then 0 else 1

theorem zero_iff (a b : Point) : compare a b = 0 ↔ a.ns = b.ns := by
  unfold compare
  split
  · rename_i less
    exact ⟨fun h => (by cases h),fun h => (Int.ne_of_lt less h).elim⟩
  split
  · exact ⟨fun _ => by assumption,fun _ => rfl⟩
  · exact ⟨fun h => (by cases h),fun h => (absurd h (by assumption))⟩

inductive Cause where
  | noOffset | noAnnotation | subminute | disagreement
  deriving DecidableEq, Lean.ToExpr

inductive Result where
  | valid (point : Point)
  | invalid (cause : Cause)
  deriving DecidableEq, Lean.ToExpr

def bounded (key : Zone) (ns : Int) : Option Result :=
  if validInstant ns then some (.valid ⟨ns,key⟩) else none

def numeric (ignore : Bool) (day : Date) (time : Time) (key : Zone) (delta : Int) :=
  if ignore then bounded key (day.utc time - zoneNS key)
  else if ISO.Bounds.inDays day then
    match OffsetMismatch.fixed ⟨day,time,[],[]⟩ delta key with
    | some .mismatch => some (Result.invalid .disagreement)
    | some (.instant ns) => bounded key ns
    | _ => none
  else none

def zonedTime (ignore : Bool) (day : Date) (time : Time) (key : Zone) : ISO.Offset → Option Result
  | .utc => bounded key (day.utc time)
  | .absent => bounded key (day.utc time - zoneNS key)
  | .numeric ns => numeric ignore day time key ns

def instant (wall : Int) : ISO.Offset → Option Result
  | .absent => some (.invalid .noOffset)
  | .utc => bounded none wall
  | .numeric ns => bounded none (wall - ns)

end JsProof.Objects.Temporal.StringSeries
