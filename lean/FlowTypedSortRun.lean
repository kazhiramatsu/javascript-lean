import FlowTypedSortPrepare
import FlowTypedChangeGather

/-! Sort a live typed view. The gather runs on the pre-write bytes.
The stable order feeds the write loop. Return the same object and
retain a transcript of gathered values, ordered values and conversions. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortComposition
open TypedSort
open TypedArrayFamily (Family Factory Features)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Admits Update History)
open TypedArrayStates (Layout target targetId)
open Objects.ArraySort (Keyer)
open ByteConversions (Column)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {e : Element} {f : Factory} {le via : Bool} {n : Nat} {l : Layout} {w : Witness}
  {c : Comparator} {key : Keyer} {xs ys : Column} {s t : Objects.DataViews.History} {r : TypedSort.Row}
open TypedChangeComposition (collect collect_iff ordered_iff)
open TypedColumnPlans (writes writes_iff)
open Flow.Linear (ask ask_iff fetch)
open Flow.SortSchedule (arrange)
open Objects.DataViews (Encoding)
open Objects.Value (primitive)
open Flow (Runs)
variable {pick : Encoding} {out : Objects.Completion Objects.Value} {zs : Column}

open Objects.TypedArrays.Order (payload payload_roundtrip)

abbrev Report := Column × List Objects.Value × Column × Objects.Completion Objects.Value

def run (w : Witness) (le : Bool) (key : Keyer) (pick : Encoding) (n : Nat) :
    Code Objects.DataViews.History Report :=
  .read fun before =>
    ask (collect (snap w le before pick) 0 n) fun items =>
    ask (arrange key (items.map primitive)) fun sorted =>
      fetch (payload sorted) fun values =>
      (writes w le 0 values).bind fun encoded =>
        .done (items,sorted,encoded,.normal (.object w.id))

theorem run_iff :
    Trace (run w le key pick xs.length) s (xs,ys.map primitive,zs,out) t ↔
      TypedChange.Gathered (snap w le s pick) 0 xs ∧
      Objects.TypedArrays.Order.InOrder key xs ys ∧
      TypedColumn.Writes w le 0 ys zs s t ∧ out = .normal (.object w.id) := by
  rw [Trace,Flow.VM.execution_iff,run,Runs.read_iff,ask_iff]
  constructor
  · rintro ⟨items,got,body⟩
    obtain ⟨sorted,ordered,commit⟩ := ask_iff.mp body
    cases h : payload sorted with
    | none => rw [h] at commit; cases commit
    | some values =>
      rw [h] at commit
      obtain ⟨encoded,_,written,last⟩ := Runs.bind_iff.mp commit
      cases last
      rw [payload_roundtrip] at h
      cases h
      exact ⟨collect_iff.mp got,ordered_iff.mp ordered,
        writes_iff.mp (Flow.VM.execution_iff.mpr written),rfl⟩
  · rintro ⟨got,ordered,written,rfl⟩
    refine ⟨xs,collect_iff.mpr got,ask_iff.mpr ⟨ys.map primitive,ordered_iff.mpr ordered,?_⟩⟩
    rw [payload_roundtrip]
    exact Runs.bind_iff.mpr ⟨zs,t,Flow.VM.execution_iff.mp (writes_iff.mpr written),.done⟩

end JsProof.Test262.TypedSortComposition
