import FlowAsyncTaskStore
import Test262PromiseExecutorPost

/-!
A pending source is allocated once for the entire session. Installation
of a row updates the subscription before extending the list of tried
constructors. A later settlement can then expose the registration order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseExecutorComposition
open PromiseExecutor
open Flow.Linear (Code effect machine expansion store)
open Flow (Runs)

open AsyncTaskComposition (operation operation_eq)

def tasks : Flow.Linear.Projection (Async.State Nat) Session :=
  Flow.Linear.projection Session.tasks (fun w q => {w with tasks := q})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def prepare (pending : Bool) : Code Session Unit :=
  if pending then operation tasks .alloc else .done ()

theorem prepare_eq (pending : Bool) : store (prepare pending) {} = some (start pending) := by
  cases pending <;> rfl

def subscribe (r : Row) : Code Session Unit :=
  if r.registered then operation tasks (.on 0 r.id) else .done ()

def push (r : Row) : Code Session Unit :=
  (subscribe r).bind fun _ =>
    .read fun w => .write {w with rows := r::w.rows} (.done ())

theorem push_eq (s : Session) (r : Row) : store (push r) s = s.push r := by
  rw [push,Flow.Linear.store_then,subscribe,Session.push]
  cases r.registered with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,operation_eq]
    change (Option.map (tasks.put s) (s.tasks.subscribe 0 r.id) >>= _) = _
    cases s.tasks.subscribe 0 r.id <;> rfl

theorem pending_iff {pending : Bool} {s t : Session} {r : Row} (inv : Invariant pending s) :
    Flow.VM.Trace expansion (Flow.VM.start (push r) s) (Flow.VM.start (.done ()) t) ↔
      s.push r = some t ∧ Invariant pending t := by
  rw [Flow.Linear.store_trace,push_eq]
  exact ⟨fun h => ⟨h,inv.step h⟩,And.left⟩

theorem subsequent {f : File} {s : Session} (post : f.Post s) (pending : f.pending = true)
    (r : Async.Outcome) (valid : r.supported = true) :
    ∃ t, Flow.VM.Trace expansion (Flow.VM.start (operation tasks (.settle 0 r)) s)
        (Flow.VM.start (.done ()) t) ∧ t.rows = s.rows ∧
      t.tasks.queue = Async.jobs (schedule 0 [] f.trials) r := by
  have paid := post.subsequent pending r valid
  cases made : s.tasks.settle 0 r with
  | none => rw [made] at paid; cases paid
  | some q =>
    rw [made] at paid
    refine ⟨{s with tasks := q},?_,rfl,Option.some.inj paid⟩
    rw [Flow.Linear.store_trace,operation_eq]
    change (s.tasks.settle 0 r).map (tasks.put s) = _
    rw [made]
    rfl

end JsProof.Test262.PromiseExecutorComposition
