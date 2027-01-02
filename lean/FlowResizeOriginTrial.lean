import FlowResizeOriginPath
import FlowResizePairs

/-! Empty target and source instances are classified before the
mismatch skip. Compatible pairs run all constructor and edit steps. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeOrigin
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Copy (geometry target plan plan_iff)
open Objects.TypedArrays.Species (big)
open Objects.Resizable (Block)
open Objects.DataViews (Bytes)
open ForOf.Resize (scalar observed)
open TypedCtorCopy (readAt)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResizeEdit (Packet unpackCells)
open TypedRABOrigin (Cells)
open Flow.Linear (Code machine fetch fetch_runs require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e d : Element} {le : Bool} {r : Region} {s t : Buffer} {b u : Block}
  {h k : Bytes} {src w : Witness} {n i id : Nat} {xs : Cells} {ys : Packet}
open Objects.TypedArrays.Construction (Geometry layout initialized_iff)
open ResizePacket (Completed)
open IteratorResizeEdit (transfer)
variable {p : TypedRABOrigin.Script} {derived : Bool}

def empty (e : Element) : Code Unit Geometry := fetch (layout e .absent) .done

theorem empty_iff :
    Trace (empty e) () ⟨none,0⟩ () ↔ Objects.TypedArrays.Construction.Initialized e .absent ⟨none,0⟩ := by
  rw [← initialized_iff]
  exact ⟨fun _ => rfl,fun _ => .refl⟩

def Classified (e : Element) :=
  Trace (empty e) () ⟨none,0⟩ () ∧ ResizePairs.Classified e

theorem classified_iff : Classified e ↔ TypedRABOrigin.Classified e := by
  rw [Classified,empty_iff,ResizePairs.classified_iff]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.called,h.result⟩⟩

def Visit (p : TypedRABOrigin.Script) (le : Bool) (d e : Element) :=
  Classified d ∧ Classified e ∧ (big d = big e →
    Completed p.setup.initial p.commands (language p.setup.views d le e))

theorem visit_iff (small : p.setup.initial ≤ 8) :
    Visit p le d e ↔ TypedRABOrigin.Visit p le d e := by
  rw [Visit,Classified,Classified]
  constructor
  · rintro ⟨dst,src,body⟩
    have xd := classified_iff.mp dst
    have xe := classified_iff.mp src
    by_cases same : big d = big e
    · obtain ⟨helper,path⟩ := body same
      exact .entered xd xe same (ResizePacket.helper_iff.mp helper)
        ((route_iff (transfer (IteratorStable.empty_image e le small))).mp path)
    · exact .continued xd xe same
  · intro ok
    cases ok with
    | continued xd xe mixed =>
      exact ⟨classified_iff.mpr xd,classified_iff.mpr xe,fun same => (mixed same).elim⟩
    | entered xd xe _ helper path =>
      exact ⟨classified_iff.mpr xd,classified_iff.mpr xe,fun _ =>
        ⟨ResizePacket.helper_iff.mpr helper,(route_iff
          (transfer (IteratorStable.empty_image e le small))).mpr path⟩⟩

def trial (p : TypedRABOrigin.Script) (le derived : Bool) (d e : Element) : Code Unit Bool :=
  (empty d).bind fun _ => (empty e).bind fun _ =>
    ResizePairs.pair derived d e
      (ResizePacket.execute p.setup.initial p.commands (language p.setup.views d le e))

theorem runs (ok : Visit p le d e) :
    Runs machine (trial p le derived d e) () (decide (big d = big e)) () := by
  obtain ⟨dst,src,body⟩ := ok
  exact Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp dst.1,
    Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp src.1,ResizePairs.matched dst.2 src.2
      (fun same => Flow.VM.execution_iff.mp (ResizePacket.executes (body same)))⟩⟩

end JsProof.Test262.ResizeOrigin
