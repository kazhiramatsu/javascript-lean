import FlowAsyncThenableRow
import FlowAsyncThenableObserve
import FlowLinearPause
import Test262AsyncThenableQueue

/-! Decode the dequeued job using the installed callbacks, then execute
its instructions. A delayed callback uses the pair captured at its own
registration, independently of the child capability used to deliver it. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncThenableComposition
open PromiseMethod (Pair World Job)
open Async (Outcome)
open Flow.Linear (Code effect store store_then store_bind store_read store_write store_fetch
  store_prefix store_continue store_test fetch insist modify_eq update_eq)

def react (f : File) (child : Pair) (r : Outcome) : AsyncThenable.Callback → Command
  | .element i => receive f i child r
  | .inspect => inspect f child r
  | .report => report child r
  | .delayed pair code => insist (r == Async.unitResult) (resume pair child code)

theorem react_eq (f : File) (child : Pair) (r : Outcome) (cb : AsyncThenable.Callback)
    (s : Frame) : store (react f child r cb) s = AsyncThenable.react f s child r cb := by
  cases cb with
  | element => exact receive_eq ..
  | inspect => exact inspect_eq ..
  | report => exact report_eq ..
  | delayed =>
    rw [react,store_test,resume_eq,AsyncThenable.react]

def perform (f : File) : AsyncThenable.Work → Command
  | .dispatch id receiver body => .read fun s =>
    .write (s.dispatch id receiver) (enter (s.world.pair id) body)
  | .reaction cap r cb => react f cap r cb

theorem perform_eq (f : File) (work : AsyncThenable.Work) (s : Frame) :
    store (perform f work) s = AsyncThenable.perform f s work := by
  cases work with
  | dispatch => rw [perform,store_read,store_write,enter_eq]; rfl
  | reaction => exact react_eq ..

def handle (f : File) (j : Job) : Command :=
  .read fun s => fetch (AsyncThenable.decode f s j) (perform f)

theorem handle_eq (f : File) (j : Job) (s : Frame) :
    store (handle f j) s = AsyncThenable.handle f s j := by
  rw [handle,store_read,store_fetch,AsyncThenable.handle]
  cases AsyncThenable.decode f s j with
  | none => rfl
  | some work => exact perform_eq f work s

def processor (f : File) : LinearJobs.Processor Frame Job where
  fifo := f.engine
  handle := handle f
  job j s t := by
    rw [← Flow.Linear.runs_iff,Flow.Linear.store_iff,handle_eq]; rfl

theorem handled {f : File} {s t : Frame} {j : Job} :
    Ran (handle f j) s t ↔ ∃ work, AsyncThenable.decode f s j = some work ∧
      Ran (perform f work) s t := by
  rw [ran_iff,handle,store_read,store_fetch]
  constructor
  · intro h
    obtain ⟨work,decoded,run⟩ := Async.bind_some h
    exact ⟨work,decoded,ran_iff.mpr run⟩
  · rintro ⟨work,decoded,run⟩
    rw [decoded]; exact ran_iff.mp run

end JsProof.Test262.AsyncThenableComposition
