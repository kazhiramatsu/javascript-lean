import FlowTemporalTransferGetter
import Test262TemporalZoneBag

/-!
A ZonedDateTime publication installs the value's zone on its fresh
index. Check readability by invoking the getter and then recover the
old specification for every incoming label map. This read witnesses
a postcondition and cannot affect the heap.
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


def allocate (r : Realm) (n : Int) (z : Zone) : Code S ObjectId :=
  (TemporalZoneComposition.create r.prototype (record n z)).bind fun i =>
    seq (TemporalZoneComposition.getter r (ends r).getter i z) (.done i)

theorem return_iff {answer y : A} : Trace (.done answer) w zs y t zt ↔
    answer = y ∧ w = t ∧ zs = zt := by
  rw [TemporalZoneComposition.Trace,Flow.Counter.trace_iff,Runs.done_iff]
  exact ⟨fun ⟨eq,x⟩ => ⟨eq,Prod.mk.inj x⟩,fun ⟨eq,x,y⟩ => by cases x;cases y; exact ⟨eq,rfl⟩⟩

theorem allocate_iff : Trace (allocate r n z) w zs i t zt ↔
    Allocated r w n z i t ∧ zt = TemporalZone.store zs i (record n z) := by
  rw [allocate,bind_iff]
  constructor
  · rintro ⟨j,u,zu,first,next⟩
    obtain ⟨made,created,rfl⟩ := TemporalZoneComposition.create_iff.mp first
    obtain ⟨_,_,read,last⟩ := seq_iff.mp next
    obtain ⟨output,rfl,rfl⟩ := TemporalZoneComposition.getter_iff.mp read
    obtain ⟨rfl,rfl,rfl⟩ := return_iff.mp last
    exact ⟨⟨made,created,TemporalTransferComposition.all_maps output⟩,rfl⟩
  · rintro ⟨given,rfl⟩
    exact ⟨i,t,_,TemporalZoneComposition.create_iff.mpr ⟨given.effect,given.created,rfl⟩,
      seq_iff.mpr ⟨_,_,TemporalZoneComposition.getter_iff.mpr ⟨(given.readable zs).1,rfl,rfl⟩,
        return_iff.mpr ⟨rfl,rfl,rfl⟩⟩⟩

theorem allocate_frame (ran : Trace (allocate r n z) w zs i t zt) : Preserved w zs t zt := by
  obtain ⟨given,rfl⟩ := allocate_iff.mp ran
  exact TemporalZoneComposition.preserved (sample:=record n z) given.created

end JsProof.Test262.TemporalZoneBagComposition
