import FlowTypedNaNReads
import FlowTypedWindowNative
import Test262TypedNaNCopySlice

/-! The slice operation copies bytes into a disjoint destination.
Source preservation follows from the byte moves themselves. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NaNFlow
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open Objects.DataViews (Encoding History Admits replay Bytes)
open Objects.TypedArrays (Witness Element)
open TypedArrayFamily (Factory Features floats)
open TypedNaNCopy (column count nan)
variable {e : Element} {f : Factory} {le half : Bool}
  {log : History} {a b : Witness} {s t : Bytes} {n i : Nat}
open TypedNaNCopy (source loaded span Sliced front back)
open TypedSpecies (sourceBuffer outputBuffer)
open TypedSpeciesDefault (fresh)
open TypedWindowComposition (Clone clone_iff)
open TypedArrayStates (bufferId)
open Objects.TypedArrays.Transfer (position)
open Flow.TypedTransfer (moves)

def Cloned (e : Element) (s t : Bytes) :=
  Clone (source e) (fresh e count) span (loaded s) t ∧
    Compared (front sourceBuffer (count*e.bytes)) (back outputBuffer (count*e.bytes))
      (count*e.bytes) t

theorem untouched (run : Cloned e s t) (i : Nat) : t sourceBuffer i = s bufferId i :=
  (clone_iff.mp run.1).preserves i

theorem cloned_iff : Cloned e s t ↔ Sliced e s t :=
  ⟨fun ok => ⟨clone_iff.mp ok.1,untouched ok,compared_iff.mp ok.2⟩,
    fun ok => ⟨clone_iff.mpr ok.copy,compared_iff.mpr ok.compared⟩⟩

def cloneAndRead (e : Element) (le : Bool) : Code Bytes Unit :=
  let n := count*e.bytes
  (moves (position (source e).view span.first) (position (fresh e count).view 0) none n).bind
    fun _ => inspect (cell (front sourceBuffer n) le) (cell (back outputBuffer n) le) n

theorem checked_after_copy (run : Cloned e s t) :
    Trace (cloneAndRead e le) (loaded s) () t :=
  Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
    ⟨(),t,Flow.VM.execution_iff.mp run.1.2.2,Flow.VM.execution_iff.mp (run.2.2.2 le)⟩)

end JsProof.Test262.NaNFlow
