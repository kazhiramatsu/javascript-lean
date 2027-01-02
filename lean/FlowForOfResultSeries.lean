import FlowForOfResultEngine
import FlowClassEvents
import Test262ForOfResultRun

/-!
One fresh iterator record per loop, with an initial load and up to two
pulls. Between tasks only the last head binding crosses the boundary.
The compiler records every observed answer, including acquisition errors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfResultComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf (Exit Pull Scalar Final Fault)
open ForOf.ResultAccess (Access Operand Event Shape Slot Base flag)
open ForOf.ResultAccess (Method Trial Command Expect)
open ForOfComposition (Actions Models Execution)
variable {s t : World}
open ForOf.ResultAccess (Task Answer Step valid)
variable {prior after : Scalar} {task : Task} {ts more : List Task}
  {answer : Answer} {answers : List Answer}


def loop (trial : Trial) (prior : Scalar) : Query.Op (Final World) :=
  (isolate (trial.start prior) load).bind fun
    | (.error _,_) => .blocked "unexpected failure loading next"
    | (.ok m,initial) => ForOfComposition.execute (machine m trial.body) [] 2 .undef initial

theorem loop_eq (trial : Trial) (prior : Scalar) :
    Query.eval (loop trial prior) = trial.run prior := by
  rw [loop,Query.bind,Query.run,load_eq,Trial.run]
  obtain ⟨answer,s⟩ := ForOf.ResultAccess.load (trial.start prior)
  cases answer with
  | error => rfl
  | ok m => exact ForOfComposition.execute_eq (model m trial.body) ..

def judge (trial : Trial) (r : Final World) : Query.Op Answer :=
  let done := Flow.Plan.done (Answer.iterated r)
  match trial.expect,r.why with
  | .throws,.protocol .typeError => done
  | .noChecks,.exhausted => done
  | .count n,.exhausted => insist (ForOf.sameNat r.state.i n) done
  | .cache n k,.exhausted =>
    insist (ForOf.sameNat r.state.i n) (insist (ForOf.sameNat r.state.loads k) done)
  | _,_ => .blocked "different iterator result"

theorem judge_eq (trial : Trial) (r : Final World) :
    Query.eval (judge trial r) = (do
      guard (valid trial r)
      pure (.iterated r)) := by
  unfold judge valid
  cases trial.expect with
  | throws =>
    cases r.why with
    | protocol err => cases err <;> rfl
    | _ => rfl
  | noChecks => cases r.why <;> rfl
  | count n =>
    cases r.why with
    | exhausted => exact Query.test _ _
    | _ => rfl
  | cache n k =>
    cases r.why with
    | exhausted =>
      have two (a b : Bool) :
          Query.eval (insist a (insist b (.done (Answer.iterated r)))) =
            (do guard (a && b); pure (Answer.iterated r)) := by
        cases a <;> cases b <;> rfl
      exact two (ForOf.sameNat r.state.i n) (ForOf.sameNat r.state.loads k)
    | _ => rfl

def checkTask (prior : Scalar) : Task → Query.Op Answer
  | .headError h => (missing (fun _ => false) h).bind fun e => .done (.methodError h h.base e)
  | .loop trial => (loop trial prior).bind (judge trial)

theorem task_eq (prior : Scalar) (task : Task) :
    Query.eval (checkTask prior task) = task.eval prior := by
  cases task with
  | headError h => rw [checkTask,Query.bind,missing_eq];rfl
  | loop trial =>
    rw [checkTask,Query.bind,loop_eq,Task.eval]
    exact continue_eq (judge_eq trial)

def step (task : Task) : Code Scalar Answer :=
  .read fun prior =>
    (isolate () (checkTask prior task)).bind fun r =>
      .write (r.1.carry prior) (.done r.1)

theorem step_iff : Trace (step task) prior answer after ↔
    ForOf.ResultAccess.Step prior task answer ∧ after = answer.carry prior := by
  rw [Trace,trace_iff,step,effect,sequence,isolate_eq,Query.result,
    task_eq,← ForOf.ResultAccess.step_iff]
  cases task.eval prior with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | some a =>
    constructor
    · intro eq;cases eq;exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩;cases eq;rfl

abbrev run := Flow.Events.compile step

theorem append : Trace (run (ts ++ more)) prior answers after ↔
    ∃ first mid last, Trace (run ts) prior first mid ∧
      Trace (run more) mid last after ∧ answers = first ++ last :=
  Flow.Events.trace_append

end JsProof.Test262.ForOfResultComposition
