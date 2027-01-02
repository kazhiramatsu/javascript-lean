import FlowResizeSearchPair
import FlowResizeAtLogical
import FlowTypedRABSequenceBatch

/-! The very same caller heap is used to witness the coercion and
the second search. The fill and resize traces meet at the same block
and a snapshot checks all stored bytes at either side. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSearch
open IteratorResizeCallback (Memory State)
open IteratorResize (Image owner extent)
open IteratorSearch (Case Ready entry start update Searched)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.ArraySearch (Trail Visits answer)
open Objects.Assign (lengthKey)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {e : Element} {le last : Bool} {c : Case} {before after b : Block}
  {left right z : Trail IteratorResizeCallback.State} {t : Memory}
open TypedResizeComposition (adjust adjust_iff snapshot snapshot_iff)
open IteratorSearch (Physical argument)
open IteratorStable (empty)
open Objects.DataViews (zeros)
open Objects.Iteration.ArrayFrom (index)

structure Stored (c : Case) (e : Element) (le : Bool) (before after : Block)
    (left right : Trail IteratorResizeCallback.State) : Prop where
  bounds : Ready c
  alignment : (c.region.view e).offset % e.bytes = 0 ∧
    (c.region.view e).Fits (c.size*e.bytes)
  helper : ResizeAt.Helpers e
  initialized : ResizeAccess.Changed e le (empty c.size)
    (extent e c.size zeros) (.fill c.write) before
  content : Trace (snapshot e le c.buffer before) () () ()
  length : Trace ((methods c e).get owner lengthKey) IteratorSearch.start
    (.normal (index ((c.region.record e before).length.getD 0))) IteratorSearch.start
  ordered : Trace (ResizeAt.primitive c.change (.object argument)) left.heap
    (.normal (.primitive (.number c.change.value))) (update left.heap)
  resized : Trace (adjust 0 (c.change.size*e.bytes) true) before true after
  retained : Trace (snapshot e le (c.buffer.after c.change.size) after) () () ()
  both : Trace (pair c e) IteratorSearch.start (left,right) right.heap

theorem stored_iff :
    Stored c e le before after left right ↔ Physical c e le before after left right := by
  constructor
  · intro h
    have first := snapshot_iff.mp h.content
    have last := snapshot_iff.mp h.retained
    obtain ⟨a,b,_⟩ := (pair_iff h.bounds first last).mp h.both
    exact ⟨h.bounds,h.alignment,ResizeAt.helpers_iff.mp h.helper,
      ResizeAccess.changed_iff.mp h.initialized,first,
      ((models c e).get ..).mp (Flow.VM.execution_iff.mp h.length),a,ResizeAt.primitive_iff.mp h.ordered,
      adjust_iff.mp h.resized,last,b⟩
  · intro h
    exact ⟨h.bounds,h.alignment,ResizeAt.helpers_iff.mpr h.helper,
      ResizeAccess.changed_iff.mpr h.initialized,snapshot_iff.mpr h.content,
      Flow.VM.execution_iff.mpr (((models c e).get ..).mpr h.length),ResizeAt.primitive_iff.mpr h.ordered,
      adjust_iff.mpr h.resized,snapshot_iff.mpr h.retained,
      (pair_iff h.bounds h.content h.retained).mpr ⟨h.first,h.last,rfl⟩⟩

end JsProof.Test262.ResizeSearch
