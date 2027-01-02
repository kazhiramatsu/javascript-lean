import FlowTypedWithRead
import FlowTypedSpeciesReturn
import FlowTypedColumnWrites

/-! The same-type copy path invokes the intrinsic constructor directly.
Preserve all byte histories and all compatible encodings of the final
store, including payload choices invisible to element comparison. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStorage
open TypedArrayIndex (Snapshot)
open TypedSameType (intrinsic allocate)
open TypedSpeciesDefault (fresh)
open TypedSpeciesComposition (returning returning_ok)
open Objects.TypedArrays (Element)
open Objects.DataViews (History Admits replay)
open ByteConversions (Column)
open DataViewFlow (Trace)
open TypedColumnPlans (writes writes_iff)
variable {e : Element} {n : Nat} {le : Bool} {xs ys : Column} {log : History}

def create (e : Element) (n : Nat) :=
  Flow.TypedSpecies.create (allocate e n) (returning (intrinsic e) (.size n) (fresh e n) id)
    e (.size n) (intrinsic e)

theorem create_iff {h : TypedSpecies.Memory} :
    Trace (create e n) h (.normal (fresh e n)) h ↔
      Objects.TypedArrays.Species.Created (allocate e n) e (.size n) (intrinsic e)
        h (.normal (fresh e n),h) :=
  Flow.VM.execution_iff.trans ((Flow.TypedSpecies.create_iff
    (returning_ok (intrinsic e) (.size n) (fresh e n) id) e (.size n) (intrinsic e)).trans
      Objects.TypedArrays.Species.create_iff)

def Allocated (e : Element) (n : Nat) :=
  (∀ h, Trace (create e n) h (.normal (fresh e n)) h) ∧
  (fresh e n).length = some n ∧ (fresh e n).view.element = e ∧ (fresh e n).view.fixed = some n

theorem allocated_iff : Allocated e n ↔ TypedSameType.Allocated e n :=
  ⟨fun ⟨all,len,kind,fixed⟩ => ⟨fun h => create_iff.mp (all h),len,kind,fixed⟩,
    fun old => ⟨fun h => create_iff.mpr (old.construct h),old.size,old.same,old.fixed⟩⟩

def Copied (e : Element) (n : Nat) (le : Bool) (xs ys : Column) (log : History) :=
  Allocated e n ∧ Trace (writes (fresh e n) le 0 xs) [] ys log ∧ xs.length = n ∧
    ys.length = n ∧ (∃ pick, Admits pick log) ∧
    ∀ pick, Admits pick log → Indexed (fresh e n) le (replay pick log) ys

theorem copied_iff : Copied e n le xs ys log ↔ TypedSameType.Stored e n le xs ys log := by
  rw [Copied,allocated_iff,writes_iff]
  exact ⟨fun ⟨a,b,c,d,f,r⟩ => ⟨a,b,c,d,f,fun k h => indexed_iff.mp (r k h)⟩,
    fun old => ⟨old.allocated,old.writes,old.filled,old.size,old.existsEncoding,
      fun k h => indexed_iff.mpr (old.reads k h)⟩⟩

end JsProof.Test262.TypedStorage
