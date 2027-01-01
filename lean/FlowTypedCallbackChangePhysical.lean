import FlowTypedCallbackChangeImage
import Test262TypedCallbackChangeProof

/-! Relate the projected getter to the actual typed array at each prefix.
After the last callback, replay the source-level postconditions against
the same bytes, for every external ordinary heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackChangeComposition
open TypedCallbackChange
open TypedArrayWrite (Layout fromView fromHeap)
open TypedArrayUpdate (Image image)
open Objects.Assign (indexKey)
open GeneratorMeta (V)
open Flow.Linear (Code machine effect store sequence lookup_eq continue_eq expansion)
open Flow.VM (start)
open Objects.ArrayCallback (Trail Event)
open TypedArrayStates (callbackId)
variable {q : Task} {out : Trail Journal} {call : Objects.ArrayCallback.Invocation}
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Snapshot)
variable {k : Element} {f : Factory} {le : Bool}

def Fresh (q : Task) (c : Layout) {S : Type} (s : TypedArrayWrite.State S) (event : Event) :=
  event.index < q.cells.length ∧
  ∃ h v b, Flow.VM.Trace expansion (Flow.VM.start (lookup h event.index) (image q.sample))
      (Flow.VM.start (.done v) b) ∧ event.slot = .normal (some v) ∧
    SnapshotRead c s h.extra.steps event.index v

theorem fresh_iff {c : Layout} {S : Type} {s : TypedArrayWrite.State S} {e : Event} :
    Fresh q c s e ↔ TypedCallbackChange.Fresh q c s e := by
  constructor
  · rintro ⟨valid,h,v,b,seen,slot,bytes⟩
    obtain ⟨t,edits,read⟩ := snapshot_iff.mp bytes
    exact ⟨valid,h,v,t,lookup_iff.mp ⟨b,seen⟩,slot,edits,read⟩
  · rintro ⟨valid,h,v,t,get,slot,edits,read⟩
    obtain ⟨b,run⟩ := lookup_iff.mpr get
    exact ⟨valid,h,v,b,run,slot,snapshot_iff.mpr ⟨t,edits,read⟩⟩

def Physical (q : Task) (out : Trail Journal) (a : Snapshot) :=
  ∀ (S : Type) (h : Objects.Heap S),
    let c := fromView a
    let s := fromHeap a h
    (∀ event ∈ out.events, Fresh q c s event) ∧
    ∃ mid last, Replay c s out.heap.extra.steps mid ∧ Replay c mid q.post last

theorem physical_iff {a : Snapshot} :
    Physical q out a ↔ TypedCallbackChange.Physical q out a := by
  constructor
  · intro done S h
    obtain ⟨reads,mid,last,before,after⟩ := done S h
    exact ⟨fun e seen => fresh_iff.mp (reads e seen),
      last,replay_iff.mp (append_iff.mpr ⟨mid,before,after⟩)⟩
  · intro done S h
    obtain ⟨reads,last,joined⟩ := done S h
    obtain ⟨mid,before,after⟩ := append_iff.mp (replay_iff.mpr joined)
    exact ⟨fun e seen => fresh_iff.mpr (reads e seen),mid,last,before,after⟩

theorem Physical.end_unique {a : Snapshot} (done : Physical q out a)
    {S : Type} (h : Objects.Heap S) :
    ∃ mid last, Replay (fromView a) (fromHeap a h) out.heap.extra.steps mid ∧
      Replay (fromView a) mid q.post last ∧
      ∀ u v, Replay (fromView a) (fromHeap a h) out.heap.extra.steps u →
        Replay (fromView a) u q.post v → u = mid ∧ v = last := by
  obtain ⟨_,mid,last,before,after⟩ := done S h
  refine ⟨mid,last,before,after,?_⟩
  intro u v first second
  cases first.unique before
  exact ⟨rfl,second.unique after⟩

end JsProof.Test262.TypedCallbackChangeComposition
