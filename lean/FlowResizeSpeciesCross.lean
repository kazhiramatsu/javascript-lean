import FlowResizeSpeciesOrder
import FlowResizeBackwardFill

/-! Fill through Uint8Array, copy through Uint16Array. Even when one
trailing byte survives, the final incomplete word never enters the copy. -/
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
open TypedRABSpecies (Cross Args tracking full sourceView copied)
open TypedRABWindow (initial)
variable {p : Cross}

theorem writes_iff : ResizeBackward.Writes .uint8 le n 255 zeros i h ↔
    TypedRABSpecies.Filled le n i h := by
  constructor
  · induction i generalizing h with
    | zero =>
      intro eq
      rw [ResizeBackward.Writes] at eq
      exact eq ▸ .empty
    | succ _ ih =>
      rintro ⟨prev,earlier,cell⟩
      exact .next (ih earlier) (TypedStorage.cell_iff.mp cell)
  · intro run
    induction run with
    | empty => rfl
    | next _ write ih => exact ⟨_,ih,TypedStorage.cell_iff.mpr write⟩

structure Partial (p : Cross) (le : Bool) (h : Bytes) (t : Block) : Prop where
  writes : ResizeBackward.Writes .uint8 le 8 255 zeros 8 h
  receiver : Trace (ResizeWindow.compare le p.before) (sourceView ⟨8,16,h⟩) ()
    (sourceView ⟨8,16,h⟩)
  started : Trace (Flow.TypedWindows.prepare ResizeWindow.port
    (tracking.record .uint16 ⟨8,16,h⟩) Args.full.request) initial (.normal full) initial
  change : Trace (ResizeSpan.change 0 p.next) ⟨8,16,h⟩ () t
  resized : Forwarded tracking .uint16 ⟨8,16,h⟩ t 4 p.next false
  latest : (tracking.record .uint16 t).length = some (p.next/2)
  invoked : Trace (invoke tracking full .uint16 ⟨8,16,h⟩ t p.next) (family false)
    (verdict tracking full .uint16 t (some (p.next/2))) (completed false)
  bytes : ResizeSlice.Fresh (tracking.record .uint16 t) (fresh .uint16 4)
    full (p.next/2) t.data (copied t).data
  returned : Trace (ResizeWindow.compare le p.after) (copied t) () (copied t)

theorem excluded (ok : Partial p le h t) (outside : p.next/2 ≤ i) :
    (copied t).get le i = .primitive (.number (.ofNat 0)) := by
  have eq := (ResizeSlice.fresh_iff.mp ok.bytes).suffix (i:=i) le
    (Nat.le_trans (Nat.min_le_right 4 (p.next/2)) outside)
  exact Eq.trans (congrArg (TypedArrayResize.format .uint16).decode eq) (ForOf.Resize.zero .uint16)

theorem partial_iff : Partial p le h t ↔ TypedRABSpecies.Partial p le h t := by
  constructor
  · intro run
    have changed := ResizeSpan.change_iff.mp run.change
    exact ⟨writes_iff.mp run.writes, ResizeWindow.compare_iff.mp run.receiver,
      (Flow.TypedWindows.prepare_iff ResizeWindow.models).mp run.started,changed.1,
      forwarded_iff.mp run.resized,by cases changed.2; rfl,run.latest,
      (invoked_iff run.resized.hook).mp run.invoked,ResizeSlice.fresh_iff.mp run.bytes,
      ResizeWindow.compare_iff.mp run.returned,fun _ outside _ => excluded run outside⟩
  · intro run
    exact ⟨writes_iff.mpr run.writes, ResizeWindow.compare_iff.mpr run.receiver,
      (Flow.TypedWindows.prepare_iff ResizeWindow.models).mpr run.started,
      ResizeSpan.change_iff.mpr ⟨run.index,run.resized.hook⟩,
      forwarded_iff.mpr run.resized,run.latest,
      (invoked_iff (adjust_iff.mpr run.resized.hook)).mpr run.invoked,
      ResizeSlice.fresh_iff.mpr run.bytes,ResizeWindow.compare_iff.mpr run.returned⟩

end JsProof.Test262.ResizeSpecies
