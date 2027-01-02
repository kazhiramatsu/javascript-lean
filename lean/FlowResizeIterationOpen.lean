import FlowResizeIterationStart
import FlowTypedResizeMemory
import FlowTypedResizeView
import FlowTypedArrayVisits
import FlowTypedSetStoreHistory
import Test262TypedRABIterator

/-! Both entry routes use the same initial four-cell buffer and view.
Each visit opens a fresh view. Postconditions additionally range over
every permitted initialization of the backing bytes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeIteration
open IteratorResize
open Objects.Iteration
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Linear (Code machine isolate isolate_iff require require_iff)
open Flow (Runs)
variable {e : Element} {le : Bool} {p : IteratorResize.Plan}
  {s t : IteratorResize.State} {b c : Block} {w u : Level} {out : Answer}
  {x : Row} {z : Final} {exit : IteratorResize.Exit} {fuel : Nat}
open Objects.DataViews (zeros Bytes)
open TypedArrayFamily (Visits visits_iff)
open TypedArrayVisits (visit visit_iff)
open TypedResizeComposition (openView open_iff Initialized initialized_iff snapshot snapshot_iff)
open TypedSetStoreComposition (assertResult assert_iff)
variable {r : Region} {a : IteratorResize.Case} {mem : Bytes}

def allocate (r : Region) (e : Element) :=
  let b := extent e 4 zeros
  assertResult (openView owner (r.view e) b) (r.record e b)

theorem allocated_iff : DataViewFlow.Trace (allocate r e) () () () ↔
    (r.view e).offset % e.bytes = 0 ∧ (r.view e).Fits (4*e.bytes) := by
  rw [allocate]
  dsimp only
  rw [assert_iff,open_iff,Objects.Resizable.create_iff]
  exact ⟨fun ready => ⟨ready.aligned,ready.fits⟩,fun h => ⟨h.1,h.2,rfl⟩⟩

def Roster (r : Region) (goal : Element → Prop) (kinds : List Element) :=
  DataViewFlow.Trace (visit (allocate r) kinds) () kinds () ∧
    ∀ e ∈ kinds, goal e

theorem roster_iff {kind : List Element} {goal existing : Element → Prop}
    (pair : ∀ e, (DataViewFlow.Trace (allocate r e) () () () ∧ goal e) ↔ existing e) :
    Roster r goal kind ↔ Visits existing kind := by
  rw [Roster,visit_iff,visits_iff]
  constructor
  · rintro ⟨⟨_,all⟩,side⟩ e mem
    exact (pair e).mp ⟨all e mem,side e mem⟩
  · intro all
    have one := fun e mem => (pair e).mpr (all e mem)
    exact ⟨⟨rfl,fun e mem => (one e mem).1⟩,fun e mem => (one e mem).2⟩

def Finished (a : IteratorResize.Case) (z : Final) (e : Element) (le : Bool) (mem : Bytes) :=
  ∃ last, Physical e le a.plan {memory:=written 4} (extent e 4 mem) (iterator a.kind).active z last ∧
    DataViewFlow.Trace (snapshot e le z.2.memory last) () () ()

theorem finished_iff : Finished a z e le mem ↔
    ∃ last, IteratorResize.Trace e le a.plan {memory:=written 4}
      (extent e 4 mem) (iterator a.kind).active z last ∧ Image e le z.2.memory last :=
  exists_congr fun _ => and_congr physical_iff snapshot_iff

def Borrowed (a : IteratorResize.Case) (z : Final) (le : Bool) (e : Element) :=
  Borrow a.kind ∧ (∃ mem, Initialized e le 4 4 zeros mem) ∧
    ∀ mem, Initialized e le 4 4 zeros mem → Finished a z e le mem

theorem borrowed_iff :
    (DataViewFlow.Trace (allocate a.src.region e) () () () ∧ Borrowed a z le e) ↔
      IteratorResize.Callback a z le e := by
  rw [allocated_iff,Borrowed,borrow_iff]
  constructor
  · rintro ⟨valid,loan,⟨mem,init⟩,ran⟩
    exact ⟨valid,loan,⟨mem,initialized_iff.mp init⟩,fun xs filled =>
      finished_iff.mp (ran xs (initialized_iff.mpr filled))⟩
  · rintro ⟨valid,loan,⟨mem,init⟩,ran⟩
    exact ⟨valid,loan,⟨mem,initialized_iff.mpr init⟩,fun xs filled =>
      finished_iff.mpr (ran xs (initialized_iff.mp filled))⟩

def Typed (a : IteratorResize.Case) (z : Final) (le : Bool) (e : Element) :=
  (∃ mem, Initialized e le 4 4 zeros mem) ∧
    ∀ mem, Initialized e le 4 4 zeros mem →
      Begins a.src.region e (extent e 4 mem) a.kind ∧ Finished a z e le mem

theorem typed_callback :
    (DataViewFlow.Trace (allocate a.src.region e) () () () ∧ Typed a z le e) ↔
      TypedRABIterator.Callback a z le e := by
  rw [allocated_iff,Typed]
  constructor
  · rintro ⟨valid,⟨mem,init⟩,ran⟩
    refine ⟨valid,⟨mem,initialized_iff.mp init⟩,fun xs filled => ?_⟩
    exact (and_congr begins_iff finished_iff).mp (ran xs (initialized_iff.mpr filled))
  · rintro ⟨valid,⟨mem,init⟩,ran⟩
    refine ⟨valid,⟨mem,initialized_iff.mpr init⟩,fun xs filled => ?_⟩
    exact (and_congr begins_iff finished_iff).mpr (ran xs (initialized_iff.mp filled))

end JsProof.Test262.ResizeIteration
