import FlowResizeRangesCast
import FlowResizeSpanEffect
import FlowTypedRangeLookup
import FlowTypedStorageGetter
import Test262TypedRABFillOne

/-! Read the auto-length getter on both sides of the conversion.
The destination length can grow but the fill bound cannot. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeFillOne
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedRABFillOne (layout receiver edit initial grown origin beforeWrite count scalar request)
open GeneratorMeta (num)
open IteratorSearch (start update)
variable {p : TypedRABFillOne.Program} {le : Bool}
open TypedRangeComposition (Linked member member_iff)
open TypedArrayBrands (number)
open Objects.DataViews (toIndex)
open TypedRABFill (tracking)

def prepare (p : TypedRABFillOne.Program) :=
  ResizeRanges.prepare
    (fun h => tracking.length (if h.extra.resized then p.changed else p.initial))
    (edit p) false request

structure Setup (p : TypedRABFillOne.Program) : Prop where
  fits : receiver.view.Fits p.initial
  size : toIndex (.ofNat p.initial) = .ok p.initial
  capacity : toIndex (.ofNat p.maximum) = .ok p.maximum
  valid : p.initial ≤ p.maximum
  getter : TypedStorage.Returned receiver (.live p.initial) .length (number p.oldLength)
  target : Trace (member "fill" TypedRange.filler .int8) () () () ∧
    Linked "fill" TypedRange.filler receiver (.live p.initial)
  primitive : ResizeSpan.Converted (edit p)
  growth : Trace (ResizeSpan.change 0 p.changed) (initial p) () (grown p)
  bound : ∀ le h, (TypedRABFillOne.ops p).check h =
    ((layout le).record (if h.extra.resized then beforeWrite p else origin p)).length
  plan : Trace (prepare p) start (.normal (.fill (scalar p) 0 (count p))) (update start)
  getNew : TypedStorage.Returned receiver (.live p.changed) .length (number p.newLength)

theorem setup_iff : Setup p ↔ TypedRABFillOne.Setup p := by
  have lookup := member_iff (l:=receiver) (name:="fill") (m:=TypedRange.filler)
    (cap:=.live p.initial)
  constructor
  · intro h
    obtain ⟨index,changed⟩ := ResizeSpan.change_iff.mp h.growth
    exact ⟨h.fits,h.size,h.capacity,h.valid,TypedStorage.returned_iff.mp h.getter,
      lookup.mp h.target,ResizeSpan.converted_iff.mp h.primitive,index,changed,h.bound,
      ResizeRanges.prepare_iff.mp h.plan,TypedStorage.returned_iff.mp h.getNew⟩
  · intro h
    exact ⟨h.fit,h.size,h.capacity,h.valid,TypedStorage.returned_iff.mpr h.getter,
      lookup.mpr h.target,ResizeSpan.converted_iff.mpr h.valueOf,
      ResizeSpan.change_iff.mpr ⟨h.index,h.growth⟩,h.bound,
      ResizeRanges.prepare_iff.mpr h.plan,TypedStorage.returned_iff.mpr h.getNew⟩

end JsProof.Test262.ResizeFillOne
