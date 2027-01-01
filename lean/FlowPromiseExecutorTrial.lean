import FlowPromiseExecutorSession
import FlowPromiseExecutorRoute
import FlowLinearTrials

/-!
A trial runs an isolated executor, records the resulting API actions,
installs a reaction when indicated and returns the verdict. A false
verdict preserves that trial's row. Unsupported API actions block.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseExecutorComposition
open PromiseExecutor
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

open Flow.Linear.Trials (run)

def checks := run (fun flag => (Flow.Plan.read fun _ : Session => .done flag) : Bool → Code Session Bool)

theorem checks_eq (bs : List Bool) (s : Session) :
    effect (checks bs) s = some (bs.all id,s) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => rfl
    | true => exact ih

def report (x : Trial) (r : PromiseExecutor.Completion) : Code Session Bool :=
  .read fun _ =>
    if (x.tests r).isEmpty then .done false else checks (x.tests r)

theorem report_eq (x : Trial) (r : PromiseExecutor.Completion) (s : Session) :
    effect (report x r) s = some (x.accepted r,s) := by
  rw [report,effect,Trial.accepted]
  cases (x.tests r).isEmpty with
  | true => rfl
  | false => exact checks_eq _ _

def record (x : Trial) (r : PromiseExecutor.Completion) (events : List Event) : Code Session Bool :=
  .read fun s => (push (x.row s r events)).bind fun _ => report x r

theorem record_eq (x : Trial) (r : PromiseExecutor.Completion) (events : List Event) (s : Session) :
    effect (record x r events) s =
      (s.push (x.row s r events)).map (fun t => (x.accepted r,t)) := by
  rw [record,effect,Flow.Linear.resume,push_eq]
  cases s.push (x.row s r events) with
  | none => rfl
  | some t => exact report_eq x r t

def trial (x : Trial) : Code Session Bool :=
  (construct x.body).bind fun r =>
    (isolate [] (routePlan x r)).bind fun result => record x r result.2

theorem trial_eq (x : Trial) (s : Session) : effect (trial x) s = step s x := by
  rw [trial,Flow.Linear.sequence,construct_eq,step]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.sequence,Flow.Linear.isolate_eq,Flow.Linear.store_effect,route_eq]
  cases route x (runBody {} x.body) with
  | none => rfl
  | some events =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
    rw [record_eq]
    cases s.push (x.row s (runBody {} x.body) events) <;> rfl

theorem trial_iff {x : Trial} {s t : Session} :
    Runs machine (trial x) s true t ↔ Checked s x t := by
  rw [Flow.Linear.runs_iff,trial_eq,step_iff]

theorem trials_eq (xs : List Trial) (s : Session) :
    effect (run trial xs) s = execute s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [run,Flow.Linear.sequence,trial_eq,execute]
    cases step s x with
    | none => rfl
    | some pair =>
      obtain ⟨ok,t⟩ := pair
      cases ok with
      | true => exact ih t
      | false => rfl

theorem trials_iff {xs : List Trial} {s t : Session} :
    Flow.Linear.Trials.Trace trial xs s true t ↔ Execution s xs t := by
  rw [Flow.Linear.Trials.trace_iff,trials_eq,execute_iff]

end JsProof.Test262.PromiseExecutorComposition
