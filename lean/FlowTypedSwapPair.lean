import FlowTypedWithCopy
import FlowTypedCallbackWriteIndexed
import Test262TypedSwaps

/-! Two observations of a swap. The property operations retain every
choice of primitive hook, call target and byte encoding. The byte-write
steps record the exact intermediate history. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSwapComposition
open TypedSwaps
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Mirror (upper)
open Objects.DataViews (Admits Encoding replay canonical)
open Values (Datum)
open Flow.Linear (Code ask ask_iff)
open DataViewFlow (Trace)
open TypedStorage (probe probe_iff)
open TypedWithComposition (one_iff)
open TypedColumnPlans (lane)
variable {w : Witness} {le : Bool} {i j n limit : Nat}
  {x y : Datum} {s t : Objects.DataViews.History} {a : TypedSwaps.Row}

def Read (w : Witness) (le : Bool) (s : Objects.DataViews.History) (i : Nat) (x : Datum) :=
  ∀ pick, Admits pick s → Trace (probe ⟨w,le,replay pick s⟩ i) () x ()

theorem read_iff : Read w le s i x ↔ Gets w le s i x :=
  ⟨fun ok p h => probe_iff.mp (ok p h),fun ok p h => probe_iff.mpr (ok p h)⟩

def Assigned (w : Witness) (le : Bool) (s : Objects.DataViews.History) (i : Nat)
    (x : Datum) (t : Objects.DataViews.History) :=
  ∀ (S : Type) (hook : TypedArrayWrite.Primitive S) (h : Objects.Heap S),
    Trace (TypedWriteComposition.indexed hook ⟨w.id,w.view,le⟩
      (Objects.Assign.indexKey i) (.primitive x))
      ⟨w.capacity,replay Objects.DataViews.Update.word s,h⟩ (.normal true)
      ⟨w.capacity,replay Objects.DataViews.Update.word t,h⟩

theorem assigned_iff : Assigned w le s i x t ↔ Sets w le s i x t :=
  ⟨fun ok S hook call h => TypedWriteComposition.indexed_iff.mp (ok S hook h) call,
   fun ok S hook h => TypedWriteComposition.indexed_iff.mpr (fun call => ok S hook call h)⟩

def Paired (w : Witness) (le : Bool) (i j : Nat) (s t : Objects.DataViews.History) :=
  TypedSearch.KeyProof i ∧ TypedSearch.KeyProof j ∧
  ∃ x y mid, Read w le s i x ∧ Read w le s j y ∧
    Assigned w le s i y mid ∧ Trace (lane w le i y) s y mid ∧
    Assigned w le mid j x t ∧ Trace (lane w le j x) mid x t

theorem paired_iff : Paired w le i j s t ↔ Swap w le i j s t := by
  constructor
  · rintro ⟨left,right,x,y,mid,a,b,c,d,e,f⟩
    exact ⟨left,right,x,y,mid,read_iff.mp a,read_iff.mp b,assigned_iff.mp c,one_iff.mp d,
      assigned_iff.mp e,one_iff.mp f⟩
  · rintro ⟨left,right,x,y,mid,a,b,c,d,e,f⟩
    exact ⟨left,right,x,y,mid,read_iff.mpr a,read_iff.mpr b,assigned_iff.mpr c,one_iff.mpr d,
      assigned_iff.mpr e,one_iff.mpr f⟩

end JsProof.Test262.TypedSwapComposition
