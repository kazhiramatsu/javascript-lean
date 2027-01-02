import JModelAsyncUnwind
import JModelAsyncBatch

/-!
The current job has already left the queue when a link or saved
continuation starts. Missing handlers propagate the original outcome.
Recover a unique list of actual jobs from a fuel-free drain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncScript
open Test262 Flow.Linear
abbrev Job := Async.Job Async.Reaction

def enter (id : Nat) (arg : Async.Value) (body : Async.Body) : Op Unit :=
  execute ⟨id,arg,Async.unitResult,body.cleanup⟩ body.code

def handler (id : Nat) (q : Async.Outcome) (arg : Async.Value) : Async.Handler → Op Unit
  | .absent => settle id q
  | .done => (changeStore fun s => s.report arg).bind fun _ => settle id Async.unitResult
  | .callback body => enter id arg body

theorem handler_eq (id : Nat) (q : Async.Outcome) (arg : Async.Value) (h : Async.Handler)
    (s : Store) :
    effect (handler id q arg h) s = (Async.handle id s q arg h).map (Prod.mk ()) := by
  cases h with
  | absent => exact update_eq (fun u => u.settle id q) s
  | done => exact update_eq (fun u => u.settle id Async.unitResult) (s.report arg)
  | callback body => exact execute_eq ⟨id,arg,Async.unitResult,body.cleanup⟩ s body.code

def reaction : Job → Op Unit
  | (.link id pair,r) =>
    (changeStore fun s => s.push (.link id r)).bind fun _ =>
      match r with
      | .fulfilled x => handler id r x pair.success
      | .rejected e => handler id r e pair.failure
  | (.resume f mode rest,r) =>
    (changeStore fun s => s.push (.resume f.dest r)).bind fun _ => resume f mode rest r

theorem reaction_eq (j : Job) (s : Store) :
    effect (reaction j) s = (Async.runJob s j).map (Prod.mk ()) := by
  obtain ⟨tag,r⟩ := j
  cases tag with
  | link id pair =>
    cases r with
    | fulfilled x => exact handler_eq id (.fulfilled x) x pair.success (s.push (.link id (.fulfilled x)))
    | rejected e => exact handler_eq id (.rejected e) e pair.failure (s.push (.link id (.rejected e)))
  | resume f mode rest => exact resume_eq f (s.push (.resume f.dest r)) mode rest r

def scheduler : Reactions.Engine Store Job :=
  ⟨fun s => s.promises.queue,Async.Runtime.dropHead,Async.runJob⟩

def processor : LinearJobs.Processor Store Job := AsyncBatch.processor scheduler reaction reaction_eq

variable {s t : Store} {js : List Job}

theorem quiescent : Async.Quiesces s t ↔ ∃ js, Reactions.Runs scheduler s js t := by
  constructor
  · intro h
    induction h with
    | idle empty => exact ⟨[],.idle empty⟩
    | @next s u t j rest queue job _ ih =>
      obtain ⟨more,steps⟩ := ih
      exact ⟨j::more,.next queue job steps⟩
  · rintro ⟨_,run⟩
    induction run with
    | idle empty => exact .idle empty
    | next queue job _ ih => exact .next queue job ih

theorem drain_eq (s : Store) (n : Nat) :
    Async.drain s n = scheduler.run s n := by
  induction n generalizing s with
  | zero =>
    cases h : s.promises.queue with
    | nil => rw [Async.drain_idle h,Reactions.Engine.idle (eng := scheduler) h]
    | cons j js =>
      rw [Async.drain,h,Reactions.Engine.run]
      change none = (if s.promises.queue.isEmpty then some s else none)
      rw [h]
      rfl
  | succ n ih =>
    cases h : s.promises.queue with
    | nil => rw [Async.drain_idle h,Reactions.Engine.idle (eng := scheduler) h]
    | cons j js =>
      rw [Async.drain_next h,Reactions.Engine.next (eng := scheduler) h]
      change _ = (Async.runJob s.dropHead j >>= fun u => scheduler.run u n)
      rcases Async.runJob s.dropHead j with _ | u
      · rfl
      exact ih u

end JsProof.JSCert.Registered.AsyncScript
