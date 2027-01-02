import FlowTypedWindowNative
import ObjectTypedWindowClip
import FlowResizeSliceSeed

/-! Zero the allocation and copy the surviving byte range in order.
The original requested count determines allocation. The refreshed
source length only shortens the copy and leaves the rest at zero. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSlice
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
open Objects.TypedArrays.Transfer (position lane)
open Objects.TypedArrays.Window (FreshCopy cleared)
open Flow.TypedTransfer (moves)
open TypedWindowComposition (clone_iff)
variable {w dst : Witness}

def copy (w dst : Witness) (a : Span) (n : Nat) : Code Bytes Unit :=
  .read fun h => .write (cleared dst.view.buffer h) <|
    moves (position w.view a.first) (position dst.view 0) none
      ((a.clipped n).count*w.view.element.bytes)

structure Fresh (w dst : Witness) (a : Span) (n : Nat) (h u : Bytes) : Prop where
  start : dst.view.offset = 0
  size : dst.length = some a.count
  separate : w.view.buffer ≠ dst.view.buffer
  same : dst.view.element = w.view.element
  ran : Trace (copy w dst a n) h () u

theorem fresh_iff : Fresh w dst a n h u ↔ FreshCopy w dst a n h u := by
  constructor
  · intro ok
    refine ⟨ok.start,ok.size,clone_iff.mp ⟨ok.separate,ok.same,?_⟩⟩
    exact Flow.VM.execution_iff.mpr (Runs.write_iff.mp
      (Runs.read_iff.mp (Flow.VM.execution_iff.mp ok.ran)))
  · intro ok
    obtain ⟨apart,same,run⟩ := clone_iff.mpr ok.copied
    exact ⟨ok.zeroStart,ok.size,apart,same,Flow.VM.execution_iff.mpr
      (Runs.read_iff.mpr (Runs.write_iff.mpr (Flow.VM.execution_iff.mp run)))⟩

theorem lanes (ok : Fresh w dst a n h u) (le : Bool) (i : Nat) :
    (lane dst.view le i).read u =
      if i < (a.clipped n).count then (lane w.view le (a.first+i)).read h else 0 := by
  by_cases within : i < (a.clipped n).count
  · rw [ite_eq_left within]; exact (fresh_iff.mp ok).bits le within
  · rw [ite_eq_right within]; exact (fresh_iff.mp ok).suffix le (Nat.le_of_not_lt within)

end JsProof.Test262.ResizeSlice
