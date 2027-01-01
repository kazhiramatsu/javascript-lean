import FlowAsyncThenableNative
import FlowSeries

/-! A call claims its resolving pair before a nested thenable job is
dequeued. A later reject is recorded but cannot settle the pending slot. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncThenableComposition
open PromiseMethod (Pair World Job)
open Async (Outcome)
open Flow.Linear (Code effect store store_then store_bind store_read store_write store_fetch
  store_prefix store_continue store_test fetch insist modify_eq update_eq)

def instruction (cap : Pair) : AsyncThenable.Action → Command
  | .invoke r => request cap r
  | .increment => mutate fun s => ({s with count := s.count + 1} : Frame).log .increment
  | .push n => push n

theorem instruction_eq (cap : Pair) (a : AsyncThenable.Action) (s : Frame) :
    store (instruction cap a) s = AsyncThenable.action cap s a := by
  cases a with
  | invoke => exact request_eq ..
  | increment => rfl
  | push => exact push_eq ..

def commands (cap : Pair) := Flow.Series.compile (instruction cap)

theorem commands_eq (cap : Pair) (xs : List AsyncThenable.Action) (s : Frame) :
    store (commands cap xs) s = AsyncThenable.commands cap s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    change store ((instruction cap a).bind fun _ => commands cap xs) s = _
    rw [store_then,instruction_eq,AsyncThenable.commands]
    cases AsyncThenable.action cap s a with
    | none => rfl
    | some u => exact ih u

def Actions (cap : Pair) (xs : List AsyncThenable.Action) (s t : Frame) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (commands cap xs) s)
    (Flow.VM.start (.done ()) t)

variable {cap : Pair} {s t : Frame} {xs ys : List AsyncThenable.Action}

theorem actions_iff : Actions cap xs s t ↔ AsyncThenable.commands cap s xs = some t := by
  rw [Actions,Flow.Linear.store_trace,commands_eq]

theorem append :
    Actions cap (xs ++ ys) s t ↔ ∃ u, Actions cap xs s u ∧ Actions cap ys u t :=
  Flow.Series.trace_append

theorem once {out : Outcome} (run : Actions cap [.invoke out] s t) (later : Outcome) :
    Actions cap [.invoke later] t (t.log (.request cap later true)) := by
  have called := actions_iff.mp run
  rw [AsyncThenable.commands,AsyncThenable.action] at called
  obtain ⟨u,req,eq⟩ := Async.bind_some called
  cases eq
  rw [actions_iff,AsyncThenable.commands,AsyncThenable.action,AsyncThenable.State.once req later]
  rfl

theorem nested {v : Async.Value}
    (unused : s.world.claimed.contains cap.token = false)
    (object : PromiseMethod.nonScalar v = true) (different : v ≠ .promise cap.dest)
    (method : s.world.getThen v = .callable (.custom [])) :
    ∃ t, Actions cap [.invoke (.fulfilled v)] s t ∧
      t.world.tasks.lookup cap.dest = s.world.tasks.lookup cap.dest ∧
      t.world.tasks.queue = s.world.tasks.queue ++
        [PromiseMethod.deferredJob cap.dest v (.custom [])] ∧
      ∀ reason, Actions cap [.invoke (.rejected reason)] t
        (t.log (.request cap (.rejected reason) true)) := by
  obtain ⟨t,req,slot,queue,_⟩ := AsyncThenable.State.nested_pending unused object different method
  have ran : Actions cap [.invoke (.fulfilled v)] s t := by
    rw [actions_iff,AsyncThenable.commands,AsyncThenable.action,req]; rfl
  exact ⟨t,ran,slot,queue,fun _ => once ran _⟩

end JsProof.Test262.AsyncThenableComposition
