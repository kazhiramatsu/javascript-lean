import FlowTemporalZoneBagProjection
import FlowTemporalZoneBagCopy
import FlowTemporalInvalidThrow

/-!
A successful conversion publishes the new object, makes a deferred
comparison copy when required and then computes the response. The
invalid branch allocates only the caught RangeError at this stage.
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
  {zs zt zu : Zones} {global : Object} {k : TemporalZoneBag.Kind} {x : Text} {z : Zone} {d : Civil}
  {i j l : ObjectId} {a : Item} {b : Option Point} {p : Point} {n : Int}
  {g : Block} {q : Group} {prog : TemporalZoneBag.Program} {choice : Verdict}
  {goal : TemporalZoneBag.Goal} {enabled rev : Bool} {dur : Duration}
open TemporalTransferComposition (binding binding_iff reads)


def reject (r : Realm) : TemporalZoneBag.Goal → Plan S
  | .raises => lift (TemporalInvalidComposition.catchRange r)
  | _ => .blocked "expected a valid time zone"

theorem reject_iff : Trace (reject r goal) w zs () t zt ↔
    goal = .raises ∧ TemporalInvalid.Caught r w t ∧ zs = zt := by
  cases goal with
  | raises => rw [reject,lift_iff,TemporalInvalidComposition.catch_iff,and_iff_right rfl]
  | label | zero | equal | completes | blank =>
    rw [TemporalZoneComposition.Trace,Flow.Counter.trace_iff]
    exact ⟨(fun bad => by cases bad),fun bad => nomatch bad.1⟩

def finish (strict : Bool) (global : Object) (r : Realm) (k : TemporalZoneBag.Kind)
    (b : Option Point) (i : ObjectId) (a : Item) (x : Text) : Verdict → Plan S
  | .invalid _ => reject r a.goal
  | .valid z =>
    let n := a.civil.ns z
    (allocate r n z).bind fun j =>
      seq (copy r b i (last k a))
        (lift (answer j strict global a.reversed x z n r k b a.goal))

def Finished (strict : Bool) (r : Realm) (k : TemporalZoneBag.Kind) (b : Option Point)
    (i : ObjectId) (a : Item) (x : Text) (choice : Verdict) (w t : World S) : Prop :=
  match choice with
  | .invalid _ => a.goal = .raises ∧ TemporalInvalid.Caught r w t
  | .valid z => ∃ j v u, Allocated r w (a.civil.ns z) z j v ∧
    Copy r b i (last k a) v u ∧ Answer j strict a.reversed x z (a.civil.ns z) r u t k b a.goal

theorem finish_iff : Models (S:=S) (finish strict global r k b i a x choice)
    (Finished strict r k b i a x choice) where
  sound := by
    intro w zs t zt run
    cases choice with
    | invalid =>
      obtain ⟨bad,caught,rfl⟩ := reject_iff.mp run
      exact ⟨⟨bad,caught⟩,unchangedLabels (TemporalFutureComposition.exception caught).extendsHeap _⟩
    | valid z =>
      obtain ⟨j,u,zu,made,next⟩ := bind_iff.mp run
      obtain ⟨v,zv,cp,last⟩ := seq_iff.mp next
      obtain ⟨other,keep⟩ := copy_iff.sound cp
      obtain ⟨ans,rfl⟩ := lift_iff.mp last
      have got := answer_iff.mp ans
      exact ⟨⟨j,u,v,(allocate_iff.mp made).1,other,got⟩,
        chain (chain (allocate_frame made) keep) (unchangedLabels (returns_frame (returned got)) _)⟩
  complete := by
    intro w zs t given
    cases choice with
    | invalid => exact ⟨zs,reject_iff.mpr ⟨given.1,given.2,rfl⟩⟩
    | valid z =>
      obtain ⟨j,u,v,made,cp,last⟩ := given
      obtain ⟨zt,copy⟩ := copy_iff.complete
        (zs:=TemporalZone.store zs j (record (a.civil.ns z) z)) cp
      exact ⟨zt,bind_iff.mpr ⟨j,u,_,allocate_iff.mpr ⟨made,rfl⟩,seq_iff.mpr
        ⟨v,zt,copy,lift_iff.mpr ⟨answer_iff.mpr last,rfl⟩⟩⟩⟩

theorem finished (h : Finished strict r k b i a x choice w t) :
    Finish strict r k b i a x w t choice := by
  cases choice with
  | invalid => exact h
  | valid =>
    obtain ⟨_,_,_,first,cp,last⟩ := h
    exact ⟨_,_,_,first,cp,returned last⟩

end JsProof.Test262.TemporalZoneBagComposition
