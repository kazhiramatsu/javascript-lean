import FlowTemporalZoneBagAllocation
import FlowTemporalTransferReceiver

/-!
The static peer initializer is shared by dynamic comparisons.
No peer means retaining the constructor index without allocation.
Preparation implies the precise receiver invariant on both branches.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneBagComposition
open Objects Objects.Temporal TemporalZoneBag
open Values (Number Text)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Bag Atom Stored Access Clean)
open TemporalInvalid (Realm Site Live text)
open ZoneString (Zone label Verdict)
open ISO.Bounds (zoneNS)
open TemporalZone (Expected Form Zones)
open TemporalTransfer (Bound Output record)
open TemporalZoneComposition (Models Plan Code Trace seq seq_iff bind_iff lift lift_iff lifted_step
  unchanged unchangedLabels chain Preserved Executes models_iff)
open TemporalWorld (Machine ensure ensure_iff)
open Flow (Runs)
variable {S A T : Type} {sys : Machine S} {w u t h : World S} {r : Realm} {strict : Bool}
  {zs zt zu : Zones} {global : Object} {k : Kind} {x : Text} {z : Zone} {d : Civil}
  {i j l : ObjectId} {a : Item} {b : Option Point} {p : Point} {n : Int}
  {g : Block} {q : Group} {prog : TemporalZoneBag.Program} {choice : Verdict}
  {goal : TemporalZoneBag.Goal} {enabled rev : Bool} {dur : Duration}


def prepare (strict : Bool) (global : Object) (r : Realm) : Option Point → Code S ObjectId
  | none => .done r.ctor
  | some p =>
    seq (lift (TemporalWorld.path strict global r.root r.ctor (.ctor "ZonedDateTime"))) <|
    seq (lift (ensure (r.calls r.ctor))) <|
    seq (lift (ensure (decide (ZoneString.identifier p.raw = some (.valid p.zone))))) <|
    (allocate r p.n p.zone).bind fun i =>
      seq (lift (TemporalTransferComposition.binding strict global p.name (.object i))) (.done i)

theorem prepare_sound (ran : Trace (prepare strict global r b) w zs i t zt) :
    Prepared strict r w b i t ∧ Preserved w zs t zt := by
  cases b with
  | none =>
    obtain ⟨rfl,rfl,rfl⟩ := return_iff.mp ran
    exact ⟨.absent,unchanged _ _⟩
  | some p =>
    rw [prepare,lifted_step TemporalWorld.path_iff,lifted_step ensure_iff,
      lifted_step ensure_iff,decide_eq_true_eq,bind_iff] at ran
    obtain ⟨path,call,hit,j,u,zu,made,next⟩ := ran
    rw [lifted_step TemporalTransferComposition.binding_iff,return_iff] at next
    obtain ⟨bound,rfl,rfl,rfl⟩ := next
    exact ⟨.present path call hit (ZoneString.valid_identifier hit) (allocate_iff.mp made).1 bound,
      allocate_frame made⟩

theorem prepare_complete (src : Prepared strict r w b i t) :
    ∃ zt, Trace (prepare strict global r b) w zs i t zt := by
  cases src with
  | absent => exact ⟨zs,return_iff.mpr ⟨rfl,rfl,rfl⟩⟩
  | present path calls hit _ made bind =>
    rename_i pt bound
    rw [prepare]
    refine ⟨TemporalZone.store zs i (record pt.n pt.zone),?_⟩
    rw [lifted_step TemporalWorld.path_iff,lifted_step ensure_iff,lifted_step ensure_iff,
      decide_eq_true_eq,bind_iff]
    refine ⟨path,calls,hit,_,_,_,allocate_iff.mpr ⟨made,rfl⟩,?_⟩
    rw [lifted_step TemporalTransferComposition.binding_iff,return_iff]
    exact ⟨bind,rfl,rfl,rfl⟩

theorem valid_peer (src : Prepared strict r w b i t) : Peer r t b i := by
  cases src with
  | absent => intro p eq;cases eq
  | present _ _ hit _ made _ =>
    intro p eq
    cases eq
    have c := made.created
    exact ⟨⟨_,c.2.2.2.1,rfl,c.1,c.2.2.1⟩,c.2.2.2.1,Bool.and_eq_true_iff.mpr
      ⟨c.1,decide_eq_true hit⟩⟩

theorem prepared_frame (src : Prepared strict r w b i t) : w.extendsHeap t := by
  cases src with
  | absent => exact World.unchanged _
  | present _ _ _ _ made _ => exact made.created.2.2.2.2.2.2

end JsProof.Test262.TemporalZoneBagComposition
