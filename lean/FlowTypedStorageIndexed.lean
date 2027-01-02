import FlowTypedStorageRead
import Test262TypedSpan

/-! Read each expected index through the typed exotic dispatch. No
constraint is put on the caller, auxiliary heap, or prototype fuel. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.TypedStorage
open Objects (Calls Heap)
open Objects.TypedArrays (Witness)
open Objects.DataViews (Bytes)
open ByteConversions (Column atIndex)
variable {w : Witness} {le : Bool} {h : Bytes} {xs : Column}

def Indexed (w : Witness) (le : Bool) (h : Bytes) (xs : Column) :=
  ∀ i x, atIndex xs i = some x → ∀ (S : Type) (call : Calls S) (heap : Heap S) (fuel : Nat),
    Read call ⟨w,le,h⟩ heap (Objects.Assign.indexKey i) (.object w.id)
      fuel (.normal (.primitive x)) heap

theorem indexed_iff : Indexed w le h xs ↔ TypedSpan.Indexed w le h xs :=
  ⟨fun ok i x m S call heap fuel => read_iff.mp (ok i x m S call heap fuel),
    fun ok i x m S call heap fuel => read_iff.mpr (ok i x m S call heap fuel)⟩

end JsProof.Test262.TypedStorage
