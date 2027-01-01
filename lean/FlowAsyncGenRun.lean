import FlowAsyncGenQueue
import FlowAsyncGenLaunch

/-! Combine invocation, observer registration and all jobs in a single
    trace. The evaluator budget counts job removals rather than VM steps.
    Rejected or otherwise unaccepted final worlds are included here. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncGenComposition
open AsyncGen
open Flow (Runs)

open AsyncPost (loopJobs)
variable {p : AsyncGen.Program} {s t u : World} {sys : System}
  {j : Job} {jobs : List Job}

def program (p : AsyncGen.Program) : Code (List Job) :=
  (start p.form).bind fun _ => (scheduler p).drain

def Evaluates (p : AsyncGen.Program) (history : List Job) (t : World) : Prop :=
  Flow.VM.Trace (expansion p) (Flow.VM.start (program p) (fresh p))
    (Flow.VM.start (.done history) t)

theorem evaluates_iff :
    Evaluates p jobs t ↔ ∃ first, AsyncGen.launch p = some first ∧ Drains p first jobs t := by
  rw [Evaluates,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,mid,initial,run⟩
    exact ⟨mid,(start_exact p).mp initial,Flow.VM.execution_iff.mpr run⟩
  · rintro ⟨mid,initial,run⟩
    exact ⟨(),mid,(start_exact p).mpr initial,Flow.VM.execution_iff.mp run⟩

theorem Evaluates.unique {other : List Job} (a : Evaluates p jobs t) (b : Evaluates p other u) :
    jobs = other ∧ t = u := by
  obtain ⟨x,initial,h⟩ := evaluates_iff.mp a
  obtain ⟨y,startup,h'⟩ := evaluates_iff.mp b
  cases Option.some.inj (initial.symm.trans startup)
  exact (drains_iff.mp h).deterministic (drains_iff.mp h')

theorem Evaluates.budget (run : Evaluates p jobs t) (n : Nat) :
    p.run n = some t ↔ jobs.length ≤ n := by
  obtain ⟨_,init,drain⟩ := evaluates_iff.mp run
  exact AsyncPost.loop_budget init (drains_iff.mp drain) n

theorem run_iff (n : Nat) :
    p.run n = some t ↔ ∃ history, Evaluates p history t ∧ history.length ≤ n := by
  constructor
  · intro run
    obtain ⟨s,init,steps⟩ := AsyncGen.Program.sound run
    obtain ⟨history,drain⟩ := quiesces_iff.mpr steps
    have exec := evaluates_iff.mpr ⟨s,init,drain⟩
    exact ⟨_,exec,(exec.budget n).mp run⟩
  · rintro ⟨history,run,limit⟩
    exact (run.budget n).mpr limit

theorem Evaluates.effects (run : Evaluates p jobs t) :
    ∃ first added, AsyncGen.launch p = some first ∧
      Reactions.Runs (loopJobs p) first jobs t ∧ jobs = first.tasks.queue ++ added ∧
      Async.Change first.tasks t.tasks added ∧ Delta 0 first.record t.record ∧ Measured p t ∧
      t.host.reports = Async.notifications t.host.trace ∧ t.host.checks = Async.passed t.host.trace := by
  obtain ⟨first,init,drain⟩ := evaluates_iff.mp run
  obtain ⟨added,fifo,change⟩ := drain.fifo
  have q := quiesces_iff.mp ⟨_,drain⟩
  exact ⟨first,added,init,drains_iff.mp drain,fifo,change,
    job_effects (drains_iff.mp drain),measured init q,host_events init q⟩

end JsProof.Test262.AsyncGenComposition
