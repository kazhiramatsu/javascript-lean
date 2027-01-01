import FlowAsyncTasks
import FlowLinearComponent
import FlowLinearStore

/-!
Embed queue operations in a larger client. The same queue transition is
used for allocation, registration and settlement. A session's private
data is preserved by each operation and by arbitrary lists of them.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncTaskComposition
open Flow.Linear (Code Projection effect store expansion)

variable {W K : Type} (l : Projection (Async.State K) W)

def operation (op : AsyncEdge.Op K) : Code W Unit :=
  l.lift id (apply op)

def batch (ops : List (AsyncEdge.Op K)) : Code W Unit :=
  l.lift id (issue ops)

theorem operation_eq (op : AsyncEdge.Op K) (w : W) :
    store (operation l op) w = (op.apply (l.view w)).map (l.put w) := by
  rw [operation,store,Flow.Linear.lift_eq,apply_eq]
  cases op.apply (l.view w) <;> rfl

theorem batch_eq (ops : List (AsyncEdge.Op K)) (w : W) :
    store (batch l ops) w = (AsyncEdge.issue (l.view w) ops).map (l.put w) := by
  rw [batch,store,Flow.Linear.lift_eq,issue_eq]
  cases AsyncEdge.issue (l.view w) ops <;> rfl

theorem batch_iff {ops : List (AsyncEdge.Op K)} {w t : W} :
    Flow.VM.Trace expansion (Flow.VM.start (batch l ops) w) (Flow.VM.start (.done ()) t) ↔
      AsyncEdge.issue (l.view w) ops = some (l.view t) ∧ l.put w (l.view t) = t := by
  rw [Flow.VM.execution_iff,batch,Flow.Linear.lift_iff,issue_iff]

end JsProof.Test262.AsyncTaskComposition
