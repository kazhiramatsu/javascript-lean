import FlowTemporalTransferRender

/-!
Rendering computes the rounded instant before allocation. Its
temporary Instant remains in the heap and makes no time-zone entry.
The default precision here is a one-nanosecond truncation.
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


def formatInstant (strict : Bool) (global : Object) (r : Realm) (n : Int) (z : Zone)
    (name : String) (expected : Text) : TemporalWorld.Code S Unit :=
  let rounded := Rounding.instant .trunc n 1
  (TemporalFields.create r.prototype (.instant rounded)).bind fun _ =>
    render strict global rounded z name expected

def formatValue (strict : Bool) (global : Object) (r : Realm) (v : Option Payload) (z : Zone)
    (name : String) (expected : Text) : TemporalWorld.Code S Unit :=
  match v with
  | some (.instant n) => formatInstant strict global r n z name expected
  | _ => .blocked "explicit time zone requires an Instant"

theorem format_iff : Runs sys (formatValue strict global r v z name expected) w () t ↔
    Formatted strict r v z name expected w t := by
  constructor
  · intro ran
    unfold formatValue at ran
    split at ran
    · rename_i n
      unfold formatInstant at ran
      rw [TemporalTransfer.noRound] at ran
      obtain ⟨i,_,alloc,last⟩ := Runs.bind_iff.mp ran
      obtain ⟨made,created⟩ := TemporalFields.create_iff.mp alloc
      obtain ⟨⟨c,wall,bind,same,offset⟩,rfl⟩ := render_iff.mp last
      exact ⟨n,c,i,rfl,TemporalTransfer.noRound n,made,created,wall,bind,same,offset⟩
    · cases ran
  · intro given
    obtain ⟨n,c,i,rfl,round,made,created,wall,bind,same,offset⟩ := given.result
    rw [formatValue,formatInstant,round]
    exact Runs.bind_iff.mpr ⟨i,t,TemporalFields.create_iff.mpr ⟨made,created⟩,
      render_iff.mpr ⟨⟨c,wall,bind,same,offset⟩,rfl⟩⟩

theorem format_frame (h : Formatted strict r v z name expected w t) : w.extendsHeap t := by
  obtain ⟨_,_,_,_,_,_,created,_⟩ := h.result
  exact created.2.2.2.2.2.2

end JsProof.Test262.TemporalTransferComposition
