import FlowTypedSequencePush
import ObjectIteratorDenseList
import FlowLinearFetch

/-! Construct the ordinary result array in a fresh slot of any input
heap. Each submitted element uses the existing append plan, followed
by a separate final length write and a lookup in the resulting heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ResizeViews
open Objects (Heap Object ObjectId)
open Objects.Iteration
open Objects.Arrays (lengthOf maxLength)
open Flow.Linear (Code machine fetch)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedSequencePlans (go go_store)
variable {S : Type} {h u : Heap S} {t : Object} {proto : Option ObjectId} {xs : List Objects.Value}

def result (proto : Option ObjectId) (xs : List Objects.Value) : Code (Heap S) Object :=
  .read fun h => fetch (Objects.Arrays.construct proto []) fun initial =>
    let a := h.allocate initial
    .write a.2 <| (go a.1 0 xs).bind fun _ =>
      .read fun u => fetch (u.node a.1) .done

theorem result_iff : Trace (result proto xs) h t u ↔
    Objects.Iteration.Append.go (Dense.fresh h proto).1 (Dense.fresh h proto).2 0 xs = some u ∧
    u.node (Dense.fresh h proto).1 = some t := by
  rw [Trace,Flow.VM.execution_iff,result,Runs.read_iff,Objects.Arrays.construct_empty]
  change Runs machine (.write (Dense.fresh h proto).2 ((go (Dense.fresh h proto).1 0 xs).bind
    fun _ => .read fun u => fetch (u.node (Dense.fresh h proto).1) .done)) h t u ↔ _
  rw [Runs.write_iff,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,target,put,read⟩
    rw [Runs.read_iff,Flow.Linear.fetch_done] at read
    obtain ⟨eq,rfl⟩ := read
    exact ⟨(go_store ..).symm.trans (Flow.Linear.store_iff.mp put),eq⟩
  · rintro ⟨put,read⟩
    exact ⟨(),_,Flow.Linear.store_iff.mpr ((go_store ..).trans put),
      .read (Flow.Linear.fetch_done.mpr ⟨read,rfl⟩)⟩

def Stored (h : Heap S) (proto : Option ObjectId) (xs : List Objects.Value)
    (u : Heap S) (t : Object) :=
  Trace (result proto xs) h t u ∧ lengthOf t = some (xs.length,true) ∧
  ∀ i, i < maxLength → t.own (Objects.Assign.indexKey i) =
    (Dense.lookup xs i).map Objects.Descriptor.fresh

theorem stored_iff : Stored h proto xs u t ↔ Dense.Result h proto xs u t := by
  rw [Stored,result_iff]
  exact ⟨fun ⟨⟨writes,found⟩,len,cells⟩ =>
    ⟨Objects.Arrays.construct_empty _,h.allocate_fresh _,writes,found,len,cells⟩,
    fun old => ⟨⟨old.writes,old.done⟩,old.length,old.cell⟩⟩

end JsProof.Test262.ResizeViews
