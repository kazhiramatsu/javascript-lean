import FlowResizeProbePair
import FlowResizeSearchBytes
import FlowResizeStableTyped

/-! Keep one pair of actual blocks throughout, from the writes and
captured count to validation, conversion, resize and late reads. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeProbe
open IteratorResize (Image Region owner extent)
open IteratorSearch (Case Edit argument entry update)
open IteratorResizeCallback (Memory)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.ArraySearch (Method truncate)
open Objects.TypedArrays.Search (Input Backing Invoked)
open Flow.Linear (Code machine effect require require_iff isolate ask ask_iff)
open Flow (Runs)
open TypedSearchComposition (invoke OffsetPlan Snapshots)
open DataViewFlow (Trace)
variable {e : Element} {le last : Bool} {before after b : Block} {r : Region}
  {c : Case} {h t : Memory} {a : Edit} {m : Method}
open IteratorStable (empty)
open Objects.DataViews (zeros)
open TypedResizeComposition (adjust adjust_iff snapshot snapshot_iff)
open ResizeStable (validate validate_iff)

structure Checked (c : Case) (le : Bool) (e : Element) (before after : Block) : Prop where
  ready : IteratorSearch.Ready c
  allocated : (c.region.view e).offset % e.bytes = 0 ∧
    (c.region.view e).Fits (c.size*e.bytes)
  helper : ResizeAt.Helpers e
  initialized : ResizeAccess.Changed e le (empty c.size)
    (extent e c.size zeros) (.fill c.write) before
  content : Trace (snapshot e le c.buffer before) () () ()
  accepted : Trace (validate (c.region.record e before)) () (.normal (c.region.record e before)) ()
  captured : (c.region.record e before).length = some c.size
  converted : Trace (ResizeAt.primitive c.change (.object argument)) IteratorSearch.start
    (.normal (.primitive (.number c.change.value))) (update IteratorSearch.start)
  resized : Trace (adjust 0 (c.change.size*e.bytes) true) before true after
  retained : Trace (snapshot e le (c.buffer.after c.change.size) after) () () ()
  tested : Probed c e le before after

theorem checked_iff : Checked c le e before after ↔ TypedRABProbe.Checked c le e before after := by
  constructor
  · intro x
    obtain ⟨first,second⟩ := probed_iff.mp x.tested
    exact ⟨x.ready,x.allocated,ResizeAt.helpers_iff.mp x.helper,
      ResizeAccess.changed_iff.mp x.initialized,snapshot_iff.mp x.content,validate_iff.mp x.accepted,
      x.captured,first,ResizeAt.primitive_iff.mp x.converted,adjust_iff.mp x.resized,
      snapshot_iff.mp x.retained,second⟩
  · intro x
    exact ⟨x.ready,x.allocated,ResizeAt.helpers_iff.mpr x.helper,
      ResizeAccess.changed_iff.mpr x.initialized,snapshot_iff.mpr x.content,validate_iff.mpr x.accepted,
      x.captured,ResizeAt.primitive_iff.mpr x.converted,adjust_iff.mpr x.resized,
      snapshot_iff.mpr x.retained,probed_iff.mpr ⟨x.first,x.last⟩⟩

end JsProof.Test262.ResizeProbe
