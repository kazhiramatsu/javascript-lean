import FlowTemporalTransferBinding
import FlowTemporalZoneGetter
import FlowTemporalZoneCreate

/-!
The actual result binding is in scope before the timeZoneId read.
Recover the old universally quantified accessor requirement from
this single execution, because a fresh label update has the same
value at its own index for all incoming label maps.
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


def inspectResult (strict : Bool) (global : Object) (r : Realm) (e : Endpoints)
    (i : ObjectId) (z : Zone) (name : String) (expected : Text) : Plan S :=
  seq (lift (binding strict global name (.object i))) <|
  seq (TemporalZoneComposition.getter r e.getter i z) (lift (ensure (decide (label z = expected))))

theorem inspect_iff : Trace (inspectResult strict global r e i z name expected) w zs () t zt ↔
    Bound strict name (.object i) ∧ Output e w i z zs ∧ label z = expected ∧
    w = t ∧ zs = zt := by
  rw [inspectResult,lifted_step binding_iff,seq_iff]
  constructor
  · rintro ⟨bind,u,zu,access,last⟩
    obtain ⟨read,rfl,rfl⟩ := TemporalZoneComposition.getter_iff.mp access
    rw [lift_iff,ensure_iff,decide_eq_true_eq] at last
    exact ⟨bind,read,last.1.1,last.1.2,last.2⟩
  · rintro ⟨bind,read,same,rfl,rfl⟩
    refine ⟨bind,_,_,TemporalZoneComposition.getter_iff.mpr ⟨read,rfl,rfl⟩,?_⟩
    rw [lift_iff,ensure_iff,decide_eq_true_eq]
    exact ⟨⟨same,rfl⟩,rfl⟩

theorem all_maps (seen : Output e t i z (TemporalZone.store zs i (record n z))) :
    ∀ other, Output e t i z (TemporalZone.store other i (record n z)) ∧
      ∀ j, i ≠ j → TemporalZone.store other i (record n z) j = other j :=
  fun other => ⟨TemporalZoneComposition.move_field seen
    (TemporalZoneComposition.store_here zs other i (record n z)),
    fun _ ne => TemporalZone.frame other _ ne⟩

end JsProof.Test262.TemporalTransferComposition
