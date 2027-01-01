import FlowDynamicArgumentQueue

/-!
Complete the outer function, consume the observer job, then settle the
promise returned by then. The final store is retained for clean-queue,
rejection-tracking and all-capability checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicArgumentComposition
open DynamicArgument
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (Code effect fetch insist machine expansion)
open Flow (Runs)

def publish : Code Machine Report :=
  (query Machine.observer).bind fun observer =>
    (changePool fun p => p.settle 0 returned).bind fun _ =>
      (resume .done returned).bind fun _ =>
        (changePool fun p => p.settle observer returned).bind fun _ =>
          .read fun t => .done ⟨t.pool,[returned]⟩

theorem publish_eq (m : Machine) :
    effect publish m = (finish m).map (fun r => (r,{m with pool := r.pool})) := by
  obtain ⟨pool,observer⟩ := m
  rw [publish,after_query,finish]
  rcases observer with _|obs
  · rfl
  · dsimp only [Bind.bind,Option.bind]
    rw [Flow.Linear.sequence,changePool_eq]
    rcases pool.settle 0 returned with _|sent
    · rfl
    · dsimp only [Option.map,Bind.bind,Option.bind]
      rw [Flow.Linear.sequence,resume,commit_eq,report]
      rcases h : pop ⟨sent,some obs⟩ .done returned with _|t
      · rfl
      · have kept : t.observer = some obs := (popped h).2.2.2
        dsimp only [Option.map,Bind.bind,Option.bind]
        rw [Flow.Linear.sequence,changePool_eq]
        cases t.pool.settle obs returned with
        | none => rfl
        | some p =>
          change some (Report.mk p [returned],Machine.mk p t.observer) = _
          rw [kept]
          rfl

def Published (m : Machine) (r : Report) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start publish m)
    (Flow.VM.start (.done r) {m with pool := r.pool})

theorem published_iff {m : Machine} {r : Report} : Published m r ↔ Finished m r := by
  rw [Published,Flow.Linear.trace_iff,publish_eq]
  constructor
  · intro ok
    rcases eq : finish m with _|x <;> rw [eq] at ok
    · cases ok
    · cases ok; exact finished eq
  · rintro ⟨⟨obs,sent,t,watch,notify,step,_,_,settled⟩,once⟩
    have done : finish m = some r := by
      rw [finish,watch,notify]
      dsimp only [Bind.bind,Option.bind]
      rw [watch] at step
      rw [report,step]
      dsimp only [Bind.bind,Option.bind]
      rw [settled]
      cases r
      cases once
      rfl
    rw [done]
    rfl

end JsProof.Test262.DynamicArgumentComposition
