import FlowResizeCopyCheck
import FlowResizeSpanEffect
import FlowTypedRABChange
import FlowTypedRangeLookup

/-! Extending the view and initializing its tail occur in the
conversion hook, so a later throw retains both effects. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeCopy
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedRABCopy (Scenario Action Call tracking updated written moved values layout result)
open IteratorSearch (start)
open IteratorStable (empty)
open TypedResizeComposition (snapshot snapshot_iff)
open Objects.ArrayRange (Copy)
open Values (Datum)
variable {e : Element} {le : Bool} {r : Scenario} {s u y : Buffer}
  {b t z : Block} {q : Call} {c : Copy} {p : Option Copy} {a : Action}
  {want : List Datum} {xs ys : List Action}
open TypedRangeComposition (Linked member member_iff)

structure Hook (r : Scenario) (s : Buffer) (e : Element) (le : Bool)
    (b t : Block) : Prop where
  lookup : Trace (member "copyWithin" TypedRange.method e) () () () ∧
    Linked "copyWithin" TypedRange.method (layout r e) (.live b.size)
  conversion : ResizeSpan.Converted r.edit
  resized : ∃ mid, Trace (ResizeSpan.change 0 (r.resize*e.bytes)) b () mid ∧
    ResizeAccess.Fill e le .linear 4 r.tail (s.after r.resize) mid t
  after : Trace (snapshot e le (r.after s) t) () () ()
  witnesses : ∀ h, (TypedRABCopy.machine r s).check h =
    (r.view.record e (if h.extra.resized then t else b)).length

theorem hook_iff : Hook r s e le b t ↔ TypedRABCopy.Hook r s e le b t := by
  constructor
  · rintro ⟨lookup,converted,⟨mid,resize,writes⟩,post,measure⟩
    obtain ⟨indexed,ok⟩ := ResizeSpan.change_iff.mp resize
    exact ⟨(member_iff (l:=layout r e) (cap:=.live b.size) (m:=TypedRange.method) (name:="copyWithin")).mp lookup,ResizeSpan.converted_iff.mp converted,indexed,
      ⟨mid,ok,ResizeAccess.fill_iff.mp writes⟩,snapshot_iff.mp post,measure⟩
  · rintro ⟨lookup,converted,indexed,⟨mid,resize,writes⟩,post,measure⟩
    exact ⟨(member_iff (l:=layout r e) (cap:=.live b.size) (m:=TypedRange.method) (name:="copyWithin")).mpr lookup,ResizeSpan.converted_iff.mpr converted,
      ⟨mid,ResizeSpan.change_iff.mpr ⟨indexed,resize⟩,ResizeAccess.fill_iff.mpr writes⟩,
      snapshot_iff.mpr post,measure⟩

end JsProof.Test262.ResizeCopy
