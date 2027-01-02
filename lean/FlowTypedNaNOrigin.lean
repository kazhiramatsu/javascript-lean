import FlowTypedNaNSecond
import FlowTypedNaNPair
import FlowTypedNaNLoad
import FlowTypedNaNReads
import FlowTypedStorageIndexed

/-! The right history can use the same implementation-dependent
choice as the left. Derive admissibility from corresponding writes;
no universal agreement between unrelated NaNs is used. -/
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
  {log : Objects.DataViews.History} {a b : Witness} {s t : Bytes} {n i : Nat}
open TypedNaNOrigin (Observed Row Choice combined pick)
open TypedNaNCopy (stock source front back)
open TypedArrayIndex (Snapshot)
open TypedSpeciesDefault (fresh)
open TypedSpecies (sourceBuffer outputBuffer)
open TypedStorage (Indexed indexed_iff)
variable {p : TypedNaNOrigin.Program} {l r : Objects.DataViews.History} {choose : Choice}

def ComparedReads (e : Element) (le : Bool) (mem : Bytes) :=
  (∀ h i, i < count → TypedNaNOrigin.get h i = some ((Snapshot.mk (source e) le mem).value i)) ∧
  Indexed (source e) le mem (column count) ∧ Indexed (fresh e count) le mem (column count) ∧
  Compared (front sourceBuffer (count*e.bytes)) (back outputBuffer (count*e.bytes))
    (count*e.bytes) mem

theorem comparedReads_iff (slots : Sync (stock e) (fresh e count) le l r)
    (legal : Admits (pick choose) l) :
    ComparedReads e le (combined choose l r) ↔ Observed e le l r choose := by
  constructor
  · rintro ⟨get,left,right,seen⟩
    exact ⟨(replay_at slots rfl rfl choose legal).1,get,indexed_iff.mp left,indexed_iff.mp right,
      compared_iff.mp seen⟩
  · rintro ⟨_,get,left,right,seen⟩
    exact ⟨get,indexed_iff.mpr left,indexed_iff.mpr right,compared_iff.mpr seen⟩

structure OriginRow (p : TypedNaNOrigin.Program) (e : Element) (le : Bool) : Prop where
  input : TypedNaNCopy.Float e
  separate : sourceBuffer ≠ outputBuffer
  run : ∃ l r, Stock e le l ∧ Another e le r p ∧ Sync (stock e) (fresh e count) le l r ∧
    ∀ choose : Choice, Admits (pick choose) l → ComparedReads e le (combined choose l r)

theorem originRow_iff : OriginRow p e le ↔ Row p e le := by
  constructor
  · intro ok
    obtain ⟨l,r,written,other,paired,all⟩ := ok.run
    exact ⟨ok.input,ok.separate,l,r,load_iff.mp written,another_iff.mp other,sync_iff.mp paired,
      ⟨fun _ => none,valid written⟩,fun choose legal =>
        (comparedReads_iff paired legal).mp (all choose legal)⟩
  · intro ok
    obtain ⟨l,r,written,other,paired,_,all⟩ := ok.run
    exact ⟨ok.input,ok.separate,l,r,load_iff.mpr written,another_iff.mpr other,sync_iff.mpr paired,
      fun choose legal => (comparedReads_iff (sync_iff.mpr paired) legal).mpr (all choose legal)⟩

end JsProof.Test262.NaNFlow
