import ObjectTemporalFractionalDigitsWidth

/-!
Fractional widths correspond to integral nanosecond quanta.
The default truncation follows RoundTemporalInstant for an instant
and uses the civil clock for the UTC zoned case. Preserve the
independent inverse check when producing the actual string.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.FractionalDigits
open Values (Number Text)
open Render (Precision decimal digits)
open Rounding (Civil)
open StringPrecision (Setting Printed printValue)

/-- Fixed precision below a second can only truncate. The local
clock cannot advance to the following day. The UTC projection uses
Euclidean division even for negative epochs. -/
def down (n : Nat) (t : Int) := Rounding.rounded .down t (step n)

def wall (n : Nat) (time : Time) :=
  Rounding.checkedClock (down n time.ns)

def trim (n : Nat) : Payload → Option Payload
  | .instant x => some (.instant (down n x))
  | .zonedUTC x => some (.zonedUTC (x - x % nsPerDay + down n (x % nsPerDay)))
  | .time t => (wall n t).map Payload.time
  | .dateTime d t => (wall n t).map (Payload.dateTime d)
  | _ => none

def Truncated (n : Nat) (x y : Int) :=
  Rounding.Chosen .down x (step n) y

theorem truncation (n : Nat) (x : Int) : Truncated n x (down n x) :=
  (Rounding.rounded_iff (positive n)).mp rfl

theorem atMost (n : Nat) (x : Int) : down n x ≤ x := by
  unfold down Rounding.rounded Rounding.Rule.choose
  dsimp only
  split <;> exact Int.ediv_mul_le x (Int.ne_of_gt (positive n))

theorem same_day (n : Nat) (t : Time) (h : (t.ns : Int) < nsPerDay) :
    down n t.ns < nsPerDay := Int.lt_of_le_of_lt (atMost n _) h

inductive Rounded (n : Nat) : Payload → Payload → Prop where
  | instant {x y} : Truncated n x y → Rounded n (.instant x) (.instant y)
  | zoned {x y} : Truncated n (x%nsPerDay) y →
      Rounded n (.zonedUTC x) (.zonedUTC (x-x%nsPerDay+y))
  | time {t u : Time} {ns : Int} :
      Truncated n t.ns ns → Rounding.Balanced ns u → Rounded n (.time t) (.time u)
  | dateTime {d : Date} {t u : Time} {ns : Int} :
      Truncated n t.ns ns → Rounding.Balanced ns u →
      Rounded n (.dateTime d t) (.dateTime d u)

theorem rounded {n v w} (ok : trim n v = some w) : Rounded n v w := by
  cases v <;> rw [trim] at ok
  case instant x =>
    cases ok
    exact .instant (truncation _ _)
  case zonedUTC x =>
    cases ok
    exact .zoned (truncation _ _)
  case time t =>
    unfold wall at ok
    cases eq : Rounding.checkedClock (down n t.ns) <;> rw [eq] at ok <;> cases ok
    exact .time (truncation _ _) (Rounding.balanced eq)
  case dateTime d t =>
    unfold wall at ok
    cases eq : Rounding.checkedClock (down n t.ns) <;> rw [eq] at ok <;> cases ok
    exact .dateTime (truncation _ _) (Rounding.balanced eq)
  all_goals cases ok

end JsProof.Objects.Temporal.FractionalDigits
