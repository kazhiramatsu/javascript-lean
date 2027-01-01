import FlowAsyncEdgeOps

/-!
Synchronous promise operations for drivers that directly own a task
store. They have the same effects on this store as a driver with an
arbitrary ambient data payload. No reaction is dequeued here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncTaskComposition
open Flow.Linear (Code machine effect fetch)
open Flow (Runs)

variable {K D : Type} {s t : Async.State K} {ops tail : List (AsyncEdge.Op K)}

def apply (op : AsyncEdge.Op K) : Code (Async.State K) Unit :=
  .read fun s => fetch (op.apply s) fun t => .write t (.done ())

def issue (ops : List (AsyncEdge.Op K)) := Flow.Series.compile apply ops

theorem apply_eq (op : AsyncEdge.Op K) (s : Async.State K) :
    effect (apply op) s = (op.apply s).map (Prod.mk ()) := by
  rw [apply,effect]
  cases op.apply s <;> rfl

theorem issue_eq (ops : List (AsyncEdge.Op K)) (s : Async.State K) :
    effect (issue ops) s = (AsyncEdge.issue s ops).map (Prod.mk ()) := by
  unfold issue
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    rw [Flow.Series.compile,Flow.Linear.sequence,apply_eq,AsyncEdge.issue]
    rcases op.apply s with _|u
    · rfl
    · exact ih u

theorem issue_iff : Runs machine (issue ops) s () t ↔ AsyncEdge.issue s ops = some t := by
  rw [Flow.Linear.runs_iff,issue_eq]
  cases AsyncEdge.issue s ops with
  | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  | some _ => constructor <;> intro h <;> cases h <;> rfl

theorem framed (d : D) :
    Runs machine (AsyncEdgeComposition.issue ops) ⟨d,s⟩ () ⟨d,t⟩ ↔
    Runs machine (issue ops) s () t := by
  rw [AsyncEdgeComposition.issue_iff,issue_iff]
  exact and_iff_left rfl

theorem append :
    Runs machine (issue (ops ++ tail)) s () t ↔
      ∃ u, Runs machine (issue ops) s () u ∧ Runs machine (issue tail) u () t :=
  Flow.Series.append

end JsProof.Test262.AsyncTaskComposition
