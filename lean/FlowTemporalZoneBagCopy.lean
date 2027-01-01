import FlowTemporalZoneBagPeer

/-!
In compare the existing operand is copied before or after the bag
according to argument order. Read the branded peer and allocate a
distinct zoned object. A disabled copy is the identity.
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


def copy (r : Realm) (b : Option Point) (i : ObjectId) (enabled : Bool) : Plan S :=
  if enabled then
    match b with
    | none => .blocked "missing comparison peer"
    | some p =>
      .read fun state =>
        seq (lift (ensure (decide (state.1.internal i = some (.zonedUTC p.n)) &&
          state.1.slots i .zonedDateTime))) <|
          (allocate r p.n p.zone).bind fun j => lift (ensure (decide (i ≠ j)))
  else .done ()

theorem copy_frame (did : Copy r b i enabled w t) : w.extendsHeap t := by
  unfold Copy at did
  split at did
  · obtain ⟨_,_,_,_,_,made,_⟩ := did
    exact made.created.2.2.2.2.2.2
  · cases did; exact World.unchanged _

theorem copy_iff : Models (S:=S) (copy r b i enabled) (Copy r b i enabled) where
  sound := by
    intro w zs t zt run
    unfold copy at run
    unfold Copy
    cases enabled with
    | false =>
      obtain ⟨rfl,rfl⟩ := TemporalZoneComposition.done_iff.mp run
      exact ⟨rfl,unchanged _ _⟩
    | true =>
      rw [ite_eq_left rfl] at run ⊢
      cases b with
      | none => rw [TemporalZoneComposition.Trace,Flow.Counter.trace_iff] at run;cases run
      | some p =>
        rw [TemporalZoneComposition.Trace,Flow.Counter.trace_iff,Runs.read_iff,
          ← Flow.Counter.trace_iff] at run
        obtain ⟨ready,next⟩ := (lifted_step ensure_iff).mp run
        rw [Bool.and_eq_true,decide_eq_true_eq] at ready
        obtain ⟨j,u,zu,alloc,check⟩ := bind_iff.mp next
        obtain ⟨⟨diff,rfl⟩,rfl⟩ := (lift_iff.trans (and_congr_left' ensure_iff)).mp check
        exact ⟨⟨p,j,rfl,ready.1,ready.2,(allocate_iff.mp alloc).1,of_decide_eq_true diff⟩,
          allocate_frame alloc⟩
  complete := by
    intro w zs t given
    unfold Copy at given
    unfold copy
    cases enabled with
    | false =>
      rw [ite_eq_right (by decide : false ≠ true)] at given
      exact ⟨zs,TemporalZoneComposition.done_iff.mpr ⟨given,rfl⟩⟩
    | true =>
      rw [ite_eq_left rfl] at given ⊢
      obtain ⟨p,j,rfl,slot,brand,made,ne⟩ := given
      refine ⟨TemporalZone.store zs j (record p.n p.zone),?_⟩
      rw [TemporalZoneComposition.Trace,Flow.Counter.trace_iff,Runs.read_iff,← Flow.Counter.trace_iff]
      exact (lifted_step ensure_iff).mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true slot,brand⟩,
        bind_iff.mpr ⟨j,t,_,allocate_iff.mpr ⟨made,rfl⟩,
          lift_iff.mpr ⟨ensure_iff.mpr ⟨decide_eq_true ne,rfl⟩,rfl⟩⟩⟩

end JsProof.Test262.TemporalZoneBagComposition
