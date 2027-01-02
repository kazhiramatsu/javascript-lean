import FlowResizeBatchMotion
import FlowTypedRABSequenceMutate
import Test262TypedRABOrigin

/-! Source edits are shared by the constructor and set scripts.
Writes execute the ordered indexed store plan, while resizing uses
the physical maximum and the typed element width. -/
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
open TypedRABOrigin (Edit full loads)
open TypedResizeComposition (adjust adjust_iff)
variable {op : Edit}

def Edited (s : Buffer) (e : Element) (le : Bool) (b : Block) :
    Edit → Buffer → Block → Prop
  | .write n,t,u => ResizeBatch.Updated full e le s b (loads n) t u
  | .resize n,t,u => Trace (adjust 0 (n*e.bytes) true) b true u ∧ t = s.after n

theorem edited_iff : Edited s e le b op t u ↔ TypedRABOrigin.Edited s e le b op t u := by
  constructor
  · intro ok
    cases op with
    | write => exact .write (ResizeBatch.updated_iff.mp ok)
    | resize =>
      obtain ⟨resize,rfl⟩ := ok
      exact .resize (adjust_iff.mp resize)
  · intro ok
    cases ok with
    | write writes => exact ResizeBatch.updated_iff.mpr writes
    | resize resize => exact ⟨adjust_iff.mpr resize,rfl⟩

def edit (e : Element) : Edit → Code Buffer Unit
  | .write n => ResizeBatch.execute full e n (.values (loads n))
  | .resize n => ResizeSequence.mutate (.resize n)

theorem edited (image : Image e le s b) (ok : Edited s e le b op t u) :
    Runs machine (edit e op) s () t := by
  cases op with
  | write n =>
    exact ResizeBatch.executes (motion:=.values (loads n))
      (r:=full) (le:=le) (b:=b) (d:=u) (n:=n) ok
  | resize n =>
    rw [ok.2]
    exact ResizeSequence.mutates (m:=.resize n) (d:=u) image ok.1

end JsProof.Test262.ResizeOrigin
