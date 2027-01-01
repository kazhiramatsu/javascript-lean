import FlowAsyncPromiseInputsRecords
import Test262AsyncPromiseInputsQueue

/-!
A guard with a complaint reports and stops. An ordinary failing
assertion checks the host failure path, then rejects the child.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseInputsComposition
open AsyncPromiseInputs
open AsyncPromiseOrder (State Listener Entry)
open AsyncPromiseOrderComposition (Code lift lift_eq lift_store)
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Async (Outcome)
open Flow.Linear (effect machine expansion fetch insist store)

open AsyncPromiseOrderComposition (Callback Matches schedule)

def body (o : Origin) (s : State) (r : Outcome) (direct : Bool) :
    List Assertion → Small Outcome
  | [] => .read fun w => .write (if direct then w.report Async.undef else w)
      (.done Async.unitResult)
  | a::rest => (probe o s r a.probe).bind fun b => .read fun w =>
    if b then .write (onSuccess w a.complaint) (body o s r direct rest)
    else
      let failure := onFailure w a.complaint
      .write failure.2 (.done failure.1)

theorem body_eq (o : Origin) (s : State) (r : Outcome) (direct : Bool)
    (xs : List Assertion) (w : World) :
    effect (body o s r direct xs) w = inspectBody o s r direct w xs := by
  induction xs generalizing w with
  | nil => rfl
  | cons a xs ih =>
    rw [body,Flow.Linear.sequence,probe_eq,readOnly,inspectBody]
    cases inspect o s r a.probe with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true => exact ih _

theorem short_circuit {o : Origin} {s : State} {r : Outcome} {a : Assertion}
    (no : inspect o s r a.probe = some false) (direct : Bool)
    (rest : List Assertion) (w : World) :
    Flow.Runs machine (body o s r direct (a::rest)) w
      (onFailure w a.complaint).1 (onFailure w a.complaint).2 := by
  rw [Flow.Linear.runs_iff,body_eq]
  exact stop_on_failure no

def fallback (s : State) (r : Outcome) (a : Alternative) : Small Outcome :=
  let reply := other s r a
  .write reply.2 (.done reply.1)

def observe (o : Origin) (s : State) (r : Outcome) : Client → Small Outcome
  | .pending => fallback s r .throws
  | .inspect b xs alt direct =>
    if r.isRejection = b then
      .write (s.world.log (.argumentCount 1)) (body o s r direct xs)
    else fallback s r alt

theorem observe_eq (o : Origin) (s : State) (r : Outcome) (client : Client) :
    effect (observe o s r client) s.world = observer o s r client := by
  cases client with
  | pending => rfl
  | inspect b xs alt direct =>
    rw [observe,observer]
    by_cases same : r.isRejection = b
    · rw [ite_eq_left same,ite_eq_left same]; exact body_eq ..
    · rw [ite_eq_right same,ite_eq_right same]; rfl

def watcher (f : File) (c : Context) (s : State) (r : Outcome) : Small Unit :=
  (observe c.origin s r f.client).bind (PromiseNative.attempt c.watcher)

theorem watcher_eq (f : File) (c : Context) (s : State) (r : Outcome) :
    store (watcher f c s r) s.world = watch f c s r := by
  rw [watcher,Flow.Linear.store_bind,observe_eq,watch]
  cases observer c.origin s r f.client with
  | none => rfl
  | some p => obtain ⟨v,w⟩ := p; exact PromiseNative.attempt_eq c.watcher v w

def handler (f : File) (c : Context) : Callback := fun s l r =>
  if l.cap = c.watcher then watcher f c s r
  else AsyncPromiseOrderComposition.respond s l r

theorem handler_eq (f : File) (c : Context) : Matches (handler f c) (respond f c) := by
  intro s l r
  rw [handler,respond]
  by_cases selected : l.cap = c.watcher
  · rw [ite_eq_left selected,ite_eq_left selected]; exact watcher_eq ..
  · rw [ite_eq_right selected,ite_eq_right selected]
    exact AsyncPromiseOrderComposition.respond_eq s l r

def processor (f : File) (c : Context) := schedule (handler f c) (respond f c) (handler_eq f c)

theorem job_iff {f : File} {c : Context} {s t : State} {j : Job} :
    Flow.Runs machine ((processor f c).handle j) s () t ↔ dispatch f c s j = some t := by
  rw [Flow.Linear.runs_iff]
  exact (processor f c).job j s t

end JsProof.Test262.AsyncPromiseInputsComposition
