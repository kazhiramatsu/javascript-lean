import FlowTypedStorageSetRead
import FlowDataViewEvents
import Test262IteratorResizeSliceWrites

/-! Write values one through the requested prefix length. Each
cell uses its numeric conversion and the certified backing image
of the previous write. Unvisited cells start at zero. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSlice
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {r : Region} {s : Buffer}
  {b t : Block} {n i : Nat} {h u : Bytes}
open TypedArrayResize (format)
open ForOf.Resize (scalar conversion)
open IteratorResizeSlice (Stored)

def Seed (e : Element) (le : Bool) (size : Nat) : Nat → Block → Prop
  | 0,b => b = extent e size zeros
  | k+1,b => ∃ prior bytes,
      Seed e le size k prior ∧
      TypedStorage.Cell (span e size) (format e) le k (conversion e (k+1))
        (.primitive (scalar e (k+1))) prior.data bytes ∧ b = extent e size bytes

theorem seed_iff : Seed e le n i b ↔ Stored e le n i b := by
  constructor
  · induction i generalizing b with
    | zero => intro eq; rw [Seed] at eq; cases eq; exact .empty
    | succ _ ih =>
      rintro ⟨prior,bytes,seed,cell,rfl⟩
      exact .more (ih seed) (TypedStorage.cell_iff.mp cell)
  · intro h
    induction h with
    | empty => rfl
    | more _ write ih => exact ⟨_,_,ih,TypedStorage.cell_iff.mpr write,rfl⟩

end JsProof.Test262.ResizeSlice
