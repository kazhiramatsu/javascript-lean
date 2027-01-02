import FlowClassOrdinarySet
import FlowClassConfirm
import FlowClassLinearFallback
import Test262StringLocked

/-! Recognize a non-enumerable, non-writable, non-configurable
    own data property. Both language modes keep the descriptor on delete. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringLocked.LockedFlow
open Objects
open Flow (Runs)
open Flow.Linear (Code effect sequence machine expectTrue fetch Confirms effect_of_implements)
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open Flow.Linear.Query (Reads)
variable {S : Type} {h t : Heap S} {i : ObjectId} {k : Key} {v w : Objects.Value}

def data (i : ObjectId) (k : Key) : Code (Heap S) Objects.Value :=
  .read fun h => fetch (h.node i) fun o => fetch (o.own k) fun
    | .data v false false false => .done v
    | _ => .blocked "expected locked data"

theorem data_reads (i k) (h : Heap S) : Reads h (data i k) (value h i k) := by
  rw [Reads,data,effect,value]
  cases h.node i with
  | none => rfl
  | some o =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    cases o.own k with
    | none => rfl
    | some d =>
      cases d with
      | accessor => rfl
      | data _ w e c => cases w <;> cases e <;> cases c <;> rfl

theorem data_iff : Runs machine (data i k) h v t ↔ Locked h i k v ∧ t = h := by
  rw [← Flow.VM.execution_iff,(data_reads ..).trace,value_iff]

def remove (strict : Bool) (i : ObjectId) (k : Key) :
    Code (Heap S) (Objects.Completion Bool) :=
  (Flow.ObjectEffect.lift (fun h => Deletion.remove h i k)).bind fun out =>
    .read fun t => .done (Deletion.enforce strict (out,t)).1

theorem remove_effect (strict i k) (h : Heap S) :
    effect (remove strict i k) h = (Deletion.remove h i k).map (Deletion.enforce strict) := by
  rw [remove,sequence,effect_of_implements (Flow.ObjectEffect.atomic _)]
  cases Deletion.remove h i k with
  | none => rfl
  | some pair =>
    rcases pair with ⟨((_|_)|_|_),t⟩ <;> rfl

theorem delete_modes (locked : Locked h i k v) :
    Runs machine (remove false i k) h (.normal false) h ∧
    Runs machine (remove true i k) h .typeError h := by
  rw [Flow.Linear.runs_iff,Flow.Linear.runs_iff,remove_effect,remove_effect]
  exact locked.delete.2

end JsProof.Test262.StringLocked.LockedFlow
