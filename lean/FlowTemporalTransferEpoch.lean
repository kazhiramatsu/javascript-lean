import FlowTemporalTransferSource
import FlowTemporalUTCClock
import FlowTemporalDurationShift

/-!
Recover the exact UTC coordinate from any relational transfer and
the exact civil wall time from its checked Gregorian date, balanced
clock and offset equation. The reverse directions eliminate all
choices of intermediate date, time and instant.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTransferComposition
open Objects Objects.Temporal TemporalTransfer
open Values (Number Text)
open TemporalConstruct (Input)
open Objects.Temporal.Transfer (Method classify epoch ready suffix six)
open Objects.Temporal.ZoneString (Zone Verdict label)
open ISO.Bounds (zoneNS)
open GeneratorMeta (V key ascii)
open TemporalZone (Expected Form Action Zones)
open TemporalInvalid (Realm text)
open Flow (Runs)
open TemporalWorld (Machine ensure ensure_iff)
open TemporalZoneComposition (Models Plan Code Trace seq seq_iff bind_iff lift lift_iff lifted_step
  unchanged unchangedLabels chain Preserved Executes models_iff)
variable {S A : Type} {sys : Machine S} {w t u : World S} {i j : Nat} {n : Int}
  {zs zt zu : Zones} {r : Realm} {e : Endpoints} {strict : Bool} {global : Object}
  {x y : Text} {z : Zone} {m : Method} {v : Option Payload} {a : Action}
  {p : TemporalTransfer.Program} {b : Block} {name : String} {expected : Text}


theorem coordinate_iff : epoch m v z = some n ↔ Transfer.Coordinate z m v n := by
  refine ⟨Transfer.coordinate,?_⟩
  intro given
  cases given with
  | construct | instant | replace => rfl
  | date eq | dateTime eq => rw [Transfer.epoch,← eq,Int.add_sub_cancel]

theorem wall_iff {c : Rounding.Civil} {offset : Int} :
    Epoch.wall n offset = some c ↔ Epoch.Local n offset c := by
  refine ⟨Epoch.local_time,?_⟩
  intro given
  have eq : c.date.utc c.time = n + offset :=
    (Int.sub_add_cancel _ offset).symm.trans (congrArg (· + offset) given.recover)
  have utc := TemporalCivilOrder.utc_iff.mpr ⟨given.valid,eq⟩
  unfold Epoch.wall
  dsimp only
  rw [utc]
  change (Rounding.checkedClock (n+offset) >>= _) = some c
  rw [TemporalDurationMath.balanced_iff.mpr given.clock]
  change ((guard (c.time = c.time) : Option Unit) >>= _) = some c
  rw [guard,ite_eq_left rfl]
  rfl

theorem format_has_no_coordinate : ¬ Transfer.Coordinate z .format v n := by
  intro bad
  cases bad

end JsProof.Test262.TemporalTransferComposition
