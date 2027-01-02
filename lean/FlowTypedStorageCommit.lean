import FlowTypedColumnWrites
import Test262TypedStaticStoreBytes

/-! A committed array is a sequence of scalar conversions and byte
writes. The caller fixes its previous history and all its observable reads. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStorage
open Objects.DataViews (History Encoding Admits)
open Objects.TypedArrays (Witness)
open ByteConversions (Column)
open DataViewFlow (Trace)
open TypedColumnPlans (writes writes_iff)
variable {w : Witness} {le : Bool} {n : Nat} {xs ys : Column} {s t : History}

def Stored (w : Witness) (le : Bool) (n : Nat) (xs ys : Column) (s t : History) :=
  n ≤ 10 ∧ w.length = some n ∧ xs.length ≤ n ∧
    Trace (writes w le 0 xs) s ys t ∧ TypedStaticStore.Valid t

theorem stored_iff : Stored w le n xs ys s t ↔ TypedStaticStore.Committed w le n xs ys s t := by
  rw [Stored,writes_iff]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun run =>
    ⟨run.small,run.size,run.fits,run.writes,run.valid⟩⟩

end JsProof.Test262.TypedStorage
