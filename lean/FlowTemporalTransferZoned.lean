import FlowTemporalTransferGetter
import FlowTemporalTransferEpoch

/-!
The UTC coordinate comes from the actual source payload and offset.
Allocate a ZonedDateTime, update precisely the new identifier, bind
it and require the observed label. No output heap is supplied to the
program or consulted during its execution.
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


def zoned (strict : Bool) (global : Object) (r : Realm) (e : Endpoints)
    (m : Method) (v : Option Payload) (z : Zone) (name : String) (expected : Text) : Plan S :=
  match Transfer.epoch m v z with
  | none => .blocked "no zoned result for these coordinates"
  | some n => (TemporalZoneComposition.create r.prototype (record n z)).bind fun i =>
    inspectResult strict global r e i z name expected

theorem zoned_iff : Models (S:=S) (zoned strict global r e m v z name expected)
    (Zoned strict r e m v z name expected) where
  sound := by
    intro w zs t zt ran
    unfold zoned at ran
    cases eq : Transfer.epoch m v z with
    | none =>
      rw [eq] at ran
      rw [TemporalZoneComposition.Trace,Flow.Counter.trace_iff] at ran
      cases ran
    | some n =>
      rw [eq] at ran
      obtain ⟨i,u,zu,alloc,last⟩ := bind_iff.mp ran
      obtain ⟨made,created,rfl⟩ := TemporalZoneComposition.create_iff.mp alloc
      obtain ⟨bind,output,same,rfl,rfl⟩ := inspect_iff.mp last
      exact ⟨⟨n,i,coordinate_iff.mp eq,made,created,bind,same,all_maps output⟩,
        TemporalZoneComposition.preserved (sample:=record n z) created⟩
  complete := by
    intro w zs t given
    obtain ⟨n,i,coord,made,created,bind,same,output⟩ := given.result
    rw [zoned,coordinate_iff.mpr coord]
    refine ⟨TemporalZone.store zs i (record n z),?_⟩
    exact bind_iff.mpr ⟨i,t,_,TemporalZoneComposition.create_iff.mpr ⟨made,created,rfl⟩,
      inspect_iff.mpr ⟨bind,(output zs).1,same,rfl,rfl⟩⟩

theorem non_format (given : Zoned strict r e m v z name expected w t) : m ≠ .format := by
  intro same
  cases same
  obtain ⟨_,_,coord,_⟩ := given.result
  exact format_has_no_coordinate coord

end JsProof.Test262.TemporalTransferComposition
