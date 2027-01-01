import FlowAsyncPromiseMixedErrors
import Test262AsyncPromiseMixedDispatch

/-!
The listener table contains three kinds of entry. The watcher tests
the aggregate result. Explicit callbacks compile only the selected
arm. Remaining jobs use the normal order dispatcher.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseMixedComposition
open AsyncPromiseMixed
open AsyncPromiseOrder (State Listener Entry Group Rows)
open AsyncPromiseOrderComposition (Code lift lift_eq lift_store)
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Async (Outcome)
open Flow.Linear (effect machine expansion fetch insist store)

open AsyncPromiseOrderComposition (Callback Matches dispatch dispatch_eq)
open PromiseMethodComposition (failure reaction reaction_exact)

def verifyAll : List Bool → Small Outcome
  | [] => .done Async.unitResult
  | false::_ => failure
  | true::rest => .read fun w => .write (w.check true) (verifyAll rest)

theorem verify_eq (xs : List Bool) (w : World) : effect (verifyAll xs) w = some (verify w xs) := by
  induction xs generalizing w with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => rfl
    | true => exact ih (w.check true)

def observer (f : File) (g : Group) (s : State) (r : Outcome) : Small Outcome :=
  if r.isRejection == rejected f.watch then
    (assertions f g s r).bind fun verdicts =>
      .write (s.world.log (.argumentCount 1)) (verifyAll verdicts)
  else
    match f.watch with
    | .joined unexpected _ =>
      .write (s.world.log (.argumentCount 1)) <|
        .read fun t => .write (t.report (.scalar (.text unexpected))) (.done Async.unitResult)
    | _ => .done r

theorem observer_eq (f : File) (g : Group) (s : State) (r : Outcome) :
    effect (observer f g s r) s.world = observe f g s r := by
  rw [observer,observe]
  cases r.isRejection == rejected f.watch with
  | false => cases f.watch <;> rfl
  | true =>
    rw [ite_eq_left rfl,Flow.Linear.sequence,assertions_eq]
    cases inspect f g s r with
    | none => rfl
    | some xs => exact verify_eq xs _

def measured (f : File) (c : Context) (s : State) (r : Outcome) : Small Unit :=
  (observer f c.group s r).bind (PromiseNative.attempt c.watcher)

theorem measured_eq (f : File) (c : Context) (s : State) (r : Outcome) :
    store (measured f c s r) s.world = watch f c s r := by
  rw [measured,Flow.Linear.store_bind,observer_eq,watch]
  cases observe f c.group s r with
  | none => rfl
  | some p => obtain ⟨v,w⟩ := p; exact PromiseNative.attempt_eq c.watcher v w

def chosen (rule : Rule) (cap : Pair) (r : Outcome) : Small Unit :=
  .read fun _ => fetch (compile rule r) (reaction cap r)

theorem chosen_eq (rule : Rule) (cap : Pair) (r : Outcome) (w : World) :
    store (chosen rule cap r) w = invoke rule w cap r := by
  rw [chosen,Flow.Linear.store_read,invoke]
  cases compile rule r with
  | none => rfl
  | some link => exact PromiseNative.changed (reaction_exact w cap r link)

def handler (f : File) (c : Context) : Callback := fun s l r =>
  if l.cap = c.watcher then measured f c s r else
    match PromiseMethod.lookup l.cap c.rules with
    | some rule => chosen rule l.cap r
    | none => AsyncPromiseOrderComposition.respond s l r

theorem handler_eq (f : File) (c : Context) : Matches (handler f c) (respond f c) := by
  intro s l r
  rw [handler,respond]
  by_cases sel : l.cap = c.watcher
  · rw [ite_eq_left sel,ite_eq_left sel]; exact measured_eq ..
  · rw [ite_eq_right sel,ite_eq_right sel]
    cases PromiseMethod.lookup l.cap c.rules with
    | some rule => exact chosen_eq rule l.cap r s.world
    | none => exact AsyncPromiseOrderComposition.respond_eq s l r

theorem process_eq (f : File) (c : Context) (j : Job) (s : State) :
    store (dispatch (handler f c) j) s = process f c s j := dispatch_eq (handler_eq f c) j s

end JsProof.Test262.AsyncPromiseMixedComposition
