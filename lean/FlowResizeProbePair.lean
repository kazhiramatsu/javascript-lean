import FlowResizeProbeConvert
import FlowTypedSetStoreHistory

/-! Both calls use one threaded search heap. The second starts at
the first return state and ends exactly at the callback update. -/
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
open TypedRABProbe (input backing Answer)
open TypedSetStoreComposition (assertResult assert_iff)

def invocation (c : Case) (e : Element) (le : Bool) (before after : Block) (last : Bool) :=
  assertResult (call e (backing c e) (input c e le before after last) (argumentPlan c last))
    (.normal (.primitive (c.assertion last).expected))

def pair (c : Case) (e : Element) (le : Bool) (before after : Block) :=
  (invocation c e le before after false).bind fun _ => invocation c e le before after true

theorem pair_runs (first : Trial c e le before after false) (last : Trial c e le before after true) :
    Trace (pair c e le before after) IteratorSearch.start () (update IteratorSearch.start) :=
  Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr ⟨(),entry false,
    Flow.VM.execution_iff.mp (assert_iff.mpr first.2.2),
    Flow.VM.execution_iff.mp (assert_iff.mpr last.2.2)⟩)

def Probed (c : Case) (e : Element) (le : Bool) (before after : Block) :=
  Trial c e le before after false ∧ Trial c e le before after true ∧
    Trace (pair c e le before after) IteratorSearch.start () (update IteratorSearch.start)

theorem probed_iff : Probed c e le before after ↔
    Answer c e le before after false ∧ Answer c e le before after true := by
  constructor
  · exact fun ok => ⟨trial_iff.mp ok.1,trial_iff.mp ok.2.1⟩
  · rintro ⟨x,y⟩
    have first := trial_iff.mpr x
    have last := trial_iff.mpr y
    exact ⟨first,last,pair_runs first last⟩

end JsProof.Test262.ResizeProbe
