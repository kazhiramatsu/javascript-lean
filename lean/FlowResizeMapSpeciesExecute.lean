import FlowResizeMapSpeciesWalk
import FlowResizeMapSpeciesConvert
import FlowResizeSpeciesForward
import FlowResizeStableTyped
import FlowTypedRABChange

/-! Validate the original view, construct and resize, then map the
current cells into a distinct typed destination in logical order. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeMapSpecies
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open IteratorResizeCallback (concrete normalize emitted)
open TypedRABMapSpecies (Scenario Memory callback initial load event shape)
open Objects.ArrayCallback (Trail)
open TypedArrayResize (format)
open Flow.Callback.Typed (Supports)
variable {e : Element} {le big d : Bool} {r : Scenario}
  {b t : Block} {i : Nat} {out : Trail TypedRABMapSpecies.State} {v : V}
open TypedResizeComposition (snapshot snapshot_iff)
open IteratorStable (empty)
open ResizeSpecies (Forwarded forwarded_iff)

structure Executed (r : Scenario) (e : Element) (le : Bool)
    (b t : Block) (out : Trail TypedRABMapSpecies.State) : Prop where
  writes : ResizeAccess.Fill e le .linear 0 r.writes (empty 4) (extent e 4 zeros) b
  bytes : Trace (snapshot e le r.before b) () () ()
  aligned : (r.view.view e).offset % e.bytes = 0 ∧ (r.view.view e).Fits (4*e.bytes)
  live : (r.view.record e b).length = some 4
  validated : Trace (ResizeStable.validate (r.view.record e b)) () (.normal (r.view.record e b)) ()
  change : Trace (ResizeSpan.change 0 (r.size*e.bytes)) b () t
  constructing : ∀ d, Forwarded r.view e b t 4 (r.size*e.bytes) d
  post : Trace (snapshot e le r.after t) () () ()
  traversal : Walk r e le t out
  casts : ∀ d i, Flow.Linear.Query.eval (collectPlan (shape e d) (load r (format e).big i)) =
    normalize (load r (format e).big i)
  typed : ∀ d, Trace (responsePlan (shape e d)) () (emitted (format e).big 0) ()
  stored : Trace (ResizeClosure.store e le 4 out.heap.extra.out.reverse) () () ()

theorem executed_iff : Executed r e le b t out ↔
    TypedRABMapSpecies.Executed r e le b t out := by
  constructor
  · intro h
    have changed := ResizeSpan.change_iff.mp h.change
    exact ⟨ResizeAccess.fill_iff.mp h.writes,snapshot_iff.mp h.bytes,h.aligned,h.live,
      ResizeStable.validate_iff.mp h.validated,changed.1,
      fun _ => forwarded_iff.mp (h.constructing _),snapshot_iff.mp h.post,
      (walk_iff.mp h.traversal).1,access_iff.mp h.traversal.reads,h.traversal.observed,
      fun d i => (collect_eq _ _).symm.trans (h.casts d i),fun d => response_iff.mp (h.typed d),
      ResizeClosure.store_iff.mp h.stored,by cases changed.2; rfl⟩
  · intro h
    exact ⟨ResizeAccess.fill_iff.mpr h.writes,snapshot_iff.mpr h.bytes,h.aligned,h.live,
      ResizeStable.validate_iff.mpr h.validated,ResizeSpan.change_iff.mpr
        ⟨h.size,(h.constructing false).hook⟩,
      fun d => forwarded_iff.mpr (h.constructing d),snapshot_iff.mpr h.post,
      walk_iff.mpr ⟨h.traversal,access_iff.mpr h.accessed⟩,
      fun d i => (collect_eq _ _).trans (h.casts d i),fun d => response_iff.mpr (h.typed d),
      ResizeClosure.store_iff.mpr h.stored⟩

end JsProof.Test262.ResizeMapSpecies
