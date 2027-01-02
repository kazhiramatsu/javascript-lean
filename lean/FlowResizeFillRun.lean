import FlowResizeFillReject
import FlowResizeSpanEffect
import FlowTypedRangeLookup

/-! Tie each length check to the correct buffer image. A rejected
fixed-length fill never enters the element write loop. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeFill
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedRABFill (Scenario fixed initial bigBranch)
open TypedResizeComposition (snapshot snapshot_iff)
open IteratorStable (empty)
open IteratorSearch (start)
open IteratorResizeCallback (Memory shape)
open TypedArrayResize (format)
open GeneratorMeta (num)
variable {e : Element} {le big d : Bool} {r : Scenario} {b : Block}
open TypedRangeComposition (Linked member member_iff)

def layout (e : Element) : TypedArrayStates.Layout := ⟨e,0,some 4⟩

structure Run (r : Scenario) (le : Bool) (e : Element) : Prop where
  fits : (fixed.view e).offset % e.bytes = 0 ∧ (fixed.view e).Fits (4*e.bytes)
  branchSelection : ∀ d, Trace (branch (shape e d)) () (format e).big ()
  lookup : Trace (member "fill" TypedRange.filler e) () () () ∧
    Linked "fill" TypedRange.filler (layout e) (.live (initial e).size)
  conversion : ResizeSpan.Converted r.change
  writes : ∃ b, Trace (ResizeSpan.change 0 (r.size*e.bytes)) (initial e) () b ∧
    Trace (snapshot e le ((empty 4).after r.size) b) () () () ∧
    ∀ h, capacity r h = (fixed.record e (if h.extra.resized then b else initial e)).length
  result : Rejected r (format e).big

theorem run_iff : Run r le e ↔ TypedRABFill.Run r le e := by
  have lookup := member_iff (l:=layout e) (name:="fill") (m:=TypedRange.filler)
    (cap:=.live (initial e).size)
  constructor
  · intro h
    obtain ⟨b,resize,image,check⟩ := h.writes
    obtain ⟨index,ok⟩ := ResizeSpan.change_iff.mp resize
    exact ⟨h.fits,fun d => branch_iff.mp (h.branchSelection d),lookup.mp h.lookup,
      ResizeSpan.converted_iff.mp h.conversion,index,⟨b,ok,snapshot_iff.mp image,check⟩,
      rejected_iff.mp h.result⟩
  · intro h
    obtain ⟨b,resize,image,check⟩ := h.writes
    exact ⟨h.fits,fun d => branch_iff.mpr (h.branchSelection d),lookup.mpr h.lookup,
      ResizeSpan.converted_iff.mpr h.conversion,⟨b,ResizeSpan.change_iff.mpr ⟨h.exact,resize⟩,
      snapshot_iff.mpr image,check⟩,rejected_iff.mpr h.result⟩

end JsProof.Test262.ResizeFill
