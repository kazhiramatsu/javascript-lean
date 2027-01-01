import FlowAsyncPromiseReactionScript
import FlowLinearLaunchCheck
import Test262AsyncPromiseReactionAbrupt

/-!
Invoke the selected body on a projected store before settling the
result promise and writing the journal row. Throwing in a sibling
handler leaves earlier writes and other ready jobs intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseReactionComposition
open AsyncPromiseReaction hiding effect
open Async (Outcome)
open Flow.ShortSeries (compile finish)
open Flow.Linear (Code effect expansion store fetch insist)


def select (cfg : Config) (r : Outcome) : Handler → Code Core Outcome
  | .absent => .done r
  | .done => .read fun s => .write (s.note (.report (PromiseMethod.value r))) (.done Async.unitResult)
  | .callback code => callback cfg (invoke cfg.strict r) code

theorem select_eq (cfg : Config) (r : Outcome) (h : Handler) (s : Core) :
    effect (select cfg r h) s = some (respond cfg s r h) := by
  cases h with
  | callback xs => exact callback_eq cfg _ xs s
  | _ => rfl

def deliver (cfg : Config) (j : Job) : Code Core Outcome :=
  match j.1.target with
  | .ordinary l => select cfg j.2 (l.select j.2)
  | .deferred xs =>
    if j.2.isRejection then .done j.2
    else finish (perform cfg (invoke cfg.strict j.2)) Async.unitResult xs

theorem deliver_eq (cfg : Config) (j : Job) (s : Core) :
    effect (deliver cfg j) s = call cfg s j := by
  rw [deliver,call]
  cases j.1.target with
  | ordinary l => exact select_eq cfg j.2 (l.select j.2) s
  | deferred xs =>
    cases j.2.isRejection with
    | true => rfl
    | false => exact proceed_eq (perform_eq cfg (invoke cfg.strict j.2)) xs s

def core : Flow.Linear.Projection Core World :=
  Flow.Linear.projection World.core (fun s u => {s with core := u})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def reaction (cfg : Config) (j : Job) : Code World Unit :=
  .read fun w =>
    (core.lift id (deliver cfg j)).bind fun r =>
      (core.lift id (settle j.1.dest r)).bind fun _ =>
        .read fun t => .write (push cfg w j r t.core) (.done ())

theorem reaction_eq (cfg : Config) (j : Job) (w : World) :
    store (reaction cfg j) w = dispatch cfg w j := by
  rw [reaction,Flow.Linear.store_read,Flow.Linear.store_bind,Flow.Linear.lift_eq,dispatch]
  change (((effect (deliver cfg j) w.core).map _) >>= _) = _
  rw [deliver_eq]
  cases call cfg w.core j with
  | none => rfl
  | some a =>
    obtain ⟨r,u⟩ := a
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind,id]
    rw [Flow.Linear.store_then,store,Flow.Linear.lift_eq,Flow.Linear.store_effect,settle_eq]
    change (((((u.settle j.1.dest r).map _).map _).map _) >>= _) = _
    cases u.settle j.1.dest r <;> rfl

def processor (cfg : Config) : LinearJobs.Processor World Job where
  fifo := machine cfg
  handle := reaction cfg
  job j s t := by
    rw [← Flow.Linear.runs_iff,Flow.Linear.store_iff,reaction_eq]; rfl

theorem unobserved {cfg : Config} {w : World} {j : Job} {reason : Async.Value} {u : Core}
    (ran : Flow.Runs Flow.Linear.machine (deliver cfg j) w.core (.rejected reason) u)
    (alone : u.tasks.lookup j.1.dest = some (.pending [])) (distinct : j.1.dest ≠ j.1.source) :
    ∃ t, Flow.Runs Flow.Linear.machine (reaction cfg j) w () t ∧
      t.core.tasks.lookup j.1.dest = some (.settled (.rejected reason)) ∧
      t.core.tasks.lookup j.1.source = u.tasks.lookup j.1.source ∧
      t.core.tasks.queue = u.tasks.queue ∧
      t.core.tasks.unhandled = j.1.dest :: u.tasks.unhandled ∧
      view t.core.trace = view u.trace := by
  rw [Flow.Linear.runs_iff,deliver_eq] at ran
  obtain ⟨t,h,rest⟩ := thrown_result ran alone distinct
  exact ⟨t,Flow.Linear.store_iff.mpr ((reaction_eq ..).trans h),rest⟩

end JsProof.Test262.AsyncPromiseReactionComposition
