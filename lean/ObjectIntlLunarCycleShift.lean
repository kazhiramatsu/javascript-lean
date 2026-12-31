import ObjectIntlLunarCycleYear
import ObjectArrayEdit
import ObjectDelete
import ObjectArrayDenseForEach

/-!
For an abbreviated Chinese year field omit the first expectation via
the complete shift method, with a normal configurable array receiver.
In-range moves preserve length. The final length update sees that the
last key has already been removed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarCycle
open Values (Text)
open Options (ascii)
open NumberSpan (Item refs textValue render)
open TemporalWall (part heap)

open Assign (indexKey lengthKey)

def reject : Calls Unit := fun _ _ _ h => (.typeError,h)

def edits : ArrayEdit.Ops Unit where
  base := ArrayCallback.Dense.base reject
  put h i k v := do
    let (.normal yes,t) ← Objects.set reject h i k v (.object i) h.nodes.length | none
    return (if yes then .normal () else .typeError,t)
  erase h i k := do
    let (.normal yes,t) ← Deletion.remove h i k | none
    return (if yes then .normal () else .typeError,t)
  allocate := fun _ _ _ => none
  create := fun _ _ _ _ => none

def shift : ArrayUpdate.Request := ⟨.ends .shift,.object 0,[]⟩

def start : Heap Unit := ⟨[ArrayCallback.Dense.buffer none [.object 1,.object 2,.object 3]],()⟩

def finish := (ArrayUpdate.invoke edits start shift 4).getD (.typeError,start)

def claims (h : Heap Unit) :=
  ∀ cb, Get cb h 0 (indexKey 0) (.object 0) 1 (.normal (.object 2),h) ∧
        Get cb h 0 (indexKey 1) (.object 0) 1 (.normal (.object 3),h) ∧
        Get cb h 0 lengthKey (.object 0) 1 (.normal (ArrayCallback.indexValue 2),h)

theorem shifted :
    (∃ n, ArrayUpdate.Executes edits start shift (.normal (.object 1),finish.2) n ∧ n ≤ 4) ∧
    claims finish.2 := by
  have run : ArrayUpdate.invoke edits start shift 4 = some (.normal (.object 1),finish.2) :=
    by kernel_rfl
  have node : finish.2.node 0 = some ((finish.2.node 0).getD {}) := by kernel_rfl
  refine ⟨ArrayUpdate.invoke_iff.mp run,?_⟩
  intro cb
  exact ⟨⟨some ⟨0, Descriptor.fresh (.object 2)⟩,.own node (by kernel_rfl),.data⟩,
         ⟨some ⟨0, Descriptor.fresh (.object 3)⟩,.own node (by kernel_rfl),.data⟩,
         ⟨some ⟨0, Descriptor.data (ArrayCallback.indexValue 2) true false false⟩,.own node (by kernel_rfl),.data⟩⟩

end JsProof.Objects.Intl.LunarCycle
