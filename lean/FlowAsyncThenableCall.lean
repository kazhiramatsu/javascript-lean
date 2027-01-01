import FlowAsyncThenableCode

/-! Immediate and deferred method bodies. The inner executor has its own
fresh token. Its installed handler retains the outer resolving pair. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncThenableComposition
open PromiseMethod (Pair World Job)
open Async (Outcome)
open Flow.Linear (Code effect store store_then store_bind store_read store_write store_fetch
  store_prefix store_continue store_test fetch insist modify_eq update_eq)

def enter (outer : Pair) : AsyncThenable.Body → Command
  | .now code abrupt =>
    (commands outer code).bind fun _ =>
      match abrupt with
      | none => .done ()
      | some reason => request outer (.rejected reason)
  | .later executor closure =>
    grant.bind fun inner =>
      .read fun s => .write (s.log (.executor inner))
        ((commands inner executor).bind fun _ => listen inner.dest (.delayed outer closure))

theorem enter_eq (outer : Pair) (body : AsyncThenable.Body) (s : Frame) :
    store (enter outer body) s = AsyncThenable.enter s outer body := by
  cases body with
  | now code abrupt =>
    rw [enter.eq_def,AsyncThenable.enter]
    dsimp only
    rw [store_then,commands_eq]
    cases AsyncThenable.commands outer s code with
    | none => rfl
    | some t =>
      cases abrupt with
      | none => rfl
      | some reason => exact request_eq outer (.rejected reason) t
  | later executor closure =>
    rw [enter.eq_def,AsyncThenable.enter]
    dsimp only
    rw [store_continue (grant_eq s),store_read,store_write,store_then,commands_eq]
    change (AsyncThenable.commands s.world.fresh s.executor executor >>= _) = _
    cases AsyncThenable.commands s.world.fresh s.executor executor with
    | none => rfl
    | some t => exact listen_eq _ _ t

def resume (captured child : Pair) (code : List AsyncThenable.Action) : Command :=
  .read fun s => .write (s.log (.resume captured))
    ((commands captured code).bind fun _ => attempt child Async.unitResult)

theorem resume_eq (captured child : Pair) (code : List AsyncThenable.Action) (s : Frame) :
    store (resume captured child code) s = AsyncThenable.resume s captured child code := by
  rw [resume,store_read,store_write,store_then,commands_eq,AsyncThenable.resume]
  cases AsyncThenable.commands captured (s.log (.resume captured)) code with
  | none => rfl
  | some t => exact attempt_eq _ _ t

def Ran (cmd : Command) (s t : Frame) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start cmd s) (Flow.VM.start (.done ()) t)

theorem ran_iff {cmd : Command} {s t : Frame} : Ran cmd s t ↔ store cmd s = some t :=
  Flow.Linear.store_trace

theorem captured {outer : Pair} {executor closure : List AsyncThenable.Action}
    {s t : Frame} (run : Ran (enter outer (.later executor closure)) s t) :
    ∃ ready, Actions s.world.fresh executor s.executor ready ∧
      Ran (listen s.world.fresh.dest (.delayed outer closure)) ready t ∧
      t.callbacks = (ready.world.fresh,.delayed outer closure) :: ready.callbacks := by
  rw [ran_iff,enter_eq] at run
  obtain ⟨ready,body,registered,callbacks⟩ := AsyncThenable.deferred_capture run
  exact ⟨ready,actions_iff.mpr body,ran_iff.mpr ((listen_eq ..).trans registered),callbacks⟩

end JsProof.Test262.AsyncThenableComposition
