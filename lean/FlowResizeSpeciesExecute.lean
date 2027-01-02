import FlowResizeSpeciesOrder
import FlowTypedRABChange
import FlowTypedResizeMemory

/-! Reuse the original request and the pre-resize span for both
constructor variants, then compare the new image before any output reads. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSpecies
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {r : Region} {s : Buffer} {a : Span}
  {b t : Block} {n i : Nat} {h u : Bytes}
open TypedRABSpecies (family selected marked completed factory superCall after)
open TypedRABSlice (current verdict output)
open TypedSpeciesComposition (returning returning_ok fire dispatches)
open TypedSpeciesDefault (fresh)
open TypedResizeComposition (adjust adjust_iff)
variable {bytes : Nat} {d : Bool}
open TypedRABSpecies (Scenario)
open TypedRABWindow (initial)
open IteratorStable (empty)
open TypedResizeComposition (snapshot snapshot_iff)
variable {p : Scenario}

structure Executed (p : Scenario) (e : Element) (le : Bool) (b t : Block) : Prop where
  write : ResizeAccess.Fill e le p.rule 0 p.count (empty p.n) (extent e p.n zeros) b
  start : Trace (snapshot e le p.data b) () () ()
  layout : (p.view.view e).offset % e.bytes = 0 ∧ (p.view.view e).Fits (p.n*e.bytes)
  live : (p.view.record e b).length = some p.n
  prepare : Trace (Flow.TypedWindows.prepare ResizeWindow.port (p.view.record e b) p.args.request)
    initial (.normal p.span) initial
  change : Trace (ResizeSpan.change 0 (p.next*e.bytes)) b () t
  resize : ∀ d, Forwarded p.view e b t p.span.count (p.next*e.bytes) d
  latest : Trace (snapshot e le (p.data.after p.next) t) () () ()
  result : Observed p.view p.span e le b t (p.next*e.bytes) p.result

theorem executed_iff : Executed p e le b t ↔ TypedRABSpecies.Executed p e le b t := by
  constructor
  · intro h
    exact ⟨ResizeAccess.fill_iff.mp h.write,snapshot_iff.mp h.start,h.layout,h.live,
      (Flow.TypedWindows.prepare_iff ResizeWindow.models).mp h.prepare,
      (ResizeSpan.change_iff.mp h.change).1,fun d => forwarded_iff.mp (h.resize d),
      snapshot_iff.mp h.latest,(observed_iff (h.resize false).hook).mp h.result⟩
  · intro h
    have hook := (h.resize false).hook
    exact ⟨ResizeAccess.fill_iff.mpr h.write,snapshot_iff.mpr h.initial,h.layout,h.live,
      (Flow.TypedWindows.prepare_iff ResizeWindow.models).mpr h.prepared,
      ResizeSpan.change_iff.mpr ⟨h.index,hook⟩,fun d => forwarded_iff.mpr (h.resize d),
      snapshot_iff.mpr h.latest,(observed_iff (adjust_iff.mpr hook)).mpr h.result⟩

end JsProof.Test262.ResizeSpecies
