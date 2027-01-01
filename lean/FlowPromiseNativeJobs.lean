import FlowAsyncPromiseMethodReaction
import FlowLinearPause

/-!
A request-free handler can still enqueue later reactions. Supply the
native processor directly for clients that do not override dispatch,
and a single-step operation for a separate assimilation phase.
-/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.PromiseNative
open PromiseMethod (World Job)
open Flow.Linear (Code effect machine)

def processor : LinearJobs.Processor World Job where
  fifo := PromiseMethod.engine
  handle := PromiseMethodComposition.handle
  job j s _ := Flow.Linear.runs_iff.symm.trans (PromiseMethodComposition.handle_exact s j)

def tick := LinearJobs.Launch.steps processor 1

theorem tick_iff {s t : World} :
    Flow.Runs machine tick s () t ↔ PromiseMethod.engine.step s = some t := by
  rw [tick,Flow.Linear.runs_iff,LinearJobs.Launch.steps_iff,LinearJobs.prefix_succ]
  constructor
  · rintro ⟨u,h,k⟩
    cases LinearJobs.prefix_zero.mp k
    exact h
  · exact fun h => ⟨t,h,LinearJobs.prefix_zero.mpr rfl⟩

theorem ready {s t : World} (step : Flow.Runs machine tick s () t) :
    ∃ j js, s.tasks.queue = j :: js ∧
      Flow.Runs machine (PromiseMethodComposition.handle j) (PromiseMethod.pop s) () t := by
  rw [tick_iff,Reactions.Engine.step] at step
  cases q : s.tasks.queue with
  | nil =>
    change (s.tasks.queue.head? >>= _) = _ at step
    rw [q] at step; cases step
  | cons j js =>
    refine ⟨j,js,rfl,?_⟩
    change (s.tasks.queue.head? >>= _) = _ at step
    rw [q] at step
    exact (PromiseMethodComposition.handle_exact (PromiseMethod.pop s) j).mpr step

end JsProof.Test262.PromiseNative
