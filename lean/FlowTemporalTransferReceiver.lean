import FlowTemporalTransferSource
import FlowTemporalInvalidCompare
import ObjectTemporalObservation

/-!
Check the receiver payload against the actual current world, including
its prototype and slots. Constructors have no receiver and make no
internal-slot access. A second check will guard the concluding state.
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


theorem reads {first : TemporalWorld.Code S Unit} {next : TemporalWorld.Code S A}
    {P : World S → Prop} {out : A}
    (ok : ∀ {w t}, Runs sys first w () t ↔ P w ∧ w = t) :
    Runs sys (TemporalWorld.seq first next) w out t ↔ P w ∧ Runs sys next w out t := by
  rw [TemporalWorld.seq_iff]
  exact ⟨fun ⟨_,read,run⟩ => by
    obtain ⟨got,rfl⟩ := ok.mp read
    exact ⟨got,run⟩,
    fun ⟨got,run⟩ => ⟨_,ok.mpr ⟨got,rfl⟩,run⟩⟩

def receiver (r : Realm) (m : Method) (v : Option Payload) (i : ObjectId) :
    TemporalWorld.Code S Unit :=
  TemporalWorld.seq (ensure (ready m v)) <|
    if m.constructor then .done ()
    else TemporalWorld.seq (TemporalInvalidComposition.ready r m.owner i)
      (.read fun w => ensure (decide (w.internal i = v)))

theorem receiver_iff : Runs sys (receiver r m v i) w () t ↔ Receiver r m v i w ∧ w = t := by
  rw [receiver,reads ensure_iff]
  cases h : m.constructor with
  | false =>
    rw [ite_eq_right (by decide : false ≠ true),reads TemporalInvalidComposition.ready_iff,
      Runs.read_iff,ensure_iff,decide_eq_true_eq]
    exact ⟨fun ⟨valid,slots,val,eq⟩ => ⟨⟨valid,fun _ => ⟨slots,val⟩⟩,eq⟩,
      fun ⟨⟨valid,fetch⟩,eq⟩ => ⟨valid,(fetch h).1,(fetch h).2,eq⟩⟩
  | true =>
    rw [ite_eq_left rfl,Runs.done_iff,and_iff_right rfl]
    exact ⟨fun ⟨valid,eq⟩ => ⟨⟨valid,fun bad => by rw [h] at bad; cases bad⟩,eq⟩,
      fun ok => ⟨ok.1.1,ok.2⟩⟩

end JsProof.Test262.TemporalTransferComposition
