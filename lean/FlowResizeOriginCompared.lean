import Test262TypedRABOriginImage
import FlowTypedStorageRead
import FlowLinearFetch
import FlowTypedCtorNewData

/-! The packet is extracted from a fresh typed view. Retain every
indexed property read without fixing the caller's heap, hook or fuel.
Independently normalize each scalar to a Number. -/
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
open TypedRABOrigin (values)
open TypedCtorNewComposition (expect expect_iff)

def Inspect (w : Witness) (le : Bool) (h : Bytes) (i x : Nat) :=
  ∀ (S : Type) (fn : Objects.Calls S) (heap : Objects.Heap S) (fuel : Nat),
    TypedStorage.Read fn ⟨w,le,h⟩ heap (Objects.Assign.indexKey i) (.object w.id)
      fuel (.normal (.primitive (scalar w.view.element x))) heap

theorem inspect_iff {x : Nat} :
    Inspect w le h i x ↔ TypedRABOrigin.Indexed w le h i x :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => TypedStorage.read_iff

def convert (w : Witness) (le : Bool) (i : Nat) : Code Bytes Values.Number :=
  .read fun h => fetch (observed (readAt w le i h)) .done

theorem convert_iff {x : Values.Number} :
    Trace (convert w le i) h x h ↔ observed (readAt w le i h) = some x := by
  rw [Trace,Flow.VM.execution_iff,convert,Runs.read_iff,fetch_runs]
  exact ⟨fun ⟨_,hit,done⟩ => by cases done;exact hit,fun hit => ⟨_,hit,.done⟩⟩

structure Compared (w : Witness) (le : Bool) (h : Bytes) (n : Nat)
    (xs : Cells) (ys : Packet) : Prop where
  size : w.length = some n
  element : ∀ i, i < n → Inspect w le h i (xs i)
  converted : ∀ i, i < n → Trace (convert w le i) h (.ofNat (xs i)) h
  copied : Trace (expect (values xs n = ys)) () () ()
  length : ys.length = n
  matchesAt : ∀ i, i < n → IteratorResizeEdit.cell ys i = xs i

theorem compared_iff : Compared w le h n xs ys ↔ TypedRABOrigin.Compared w le h n xs ys :=
  ⟨fun c => ⟨c.size,fun i j => inspect_iff.mp (c.element i j),
    fun i j => convert_iff.mp (c.converted i j),expect_iff.mp c.copied,c.length,c.matchesAt⟩,
   fun c => ⟨c.size,fun i j => inspect_iff.mpr (c.element i j),
    fun i j => convert_iff.mpr (c.converted i j),expect_iff.mpr c.copied,c.length,c.matchesAt⟩⟩

end JsProof.Test262.ResizeOrigin
