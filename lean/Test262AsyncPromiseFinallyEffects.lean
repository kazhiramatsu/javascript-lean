import Test262AsyncPromiseFinallyRun

/-!
All registered jobs run in enqueue order. Settlements, host records and the shared once-only claim invariant survive wrappers, including failure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseFinally
open PromiseMethod (Job Delta)
open Async (Outcome)

variable {f : File} {s t last : State} {r : Outcome}

variable {history : List Job}

theorem job_effects (run : Reactions.Runs f.engine s history t) :
    Delta s.world.record t.world.record := by
  apply run.monotone (fun w => w.world.record) Delta Delta.refl (fun _ _ _ x y => x.trans y)
  intro w v j js _ step
  exact (handle_segment (s := pop w) (f := f) (j := j) step).effects

theorem job_promises (run : Reactions.Runs f.engine s history t) :
    ∃ added, history = s.world.tasks.queue ++ added ∧
      Async.Change s.world.tasks t.world.tasks added := by
  apply Async.change_history (fun w => w.world.tasks) (fun _ => rfl) _ run
  intro w v j js q h
  have before : (pop w).world.tasks = { w.world.tasks with queue := js } := by
    change w.world.tasks.queue = j :: js at q
    change { w.world.tasks with queue := w.world.tasks.queue.tail } = _
    rw [q]
    rfl
  rw [← before]
  exact (handle_segment (s := pop w) (f := f) (j := j) h).tasks

theorem settled {id : Nat} (run : Reactions.Runs f.engine s history t)
    (valid : id < s.world.tasks.fresh) (ready : s.world.tasks.lookup id = some (.settled r)) :
    t.world.tasks.lookup id = some (.settled r) := by
  obtain ⟨_,_,change⟩ := job_promises run
  exact change.retain valid ready

theorem fifo {id : Nat} {ks : List PromiseMethod.Tag} (run : Reactions.Runs f.engine s history t)
    (valid : id < s.world.tasks.fresh) (pending : s.world.tasks.lookup id = some (.pending ks)) :
    (∃ more, t.world.tasks.lookup id = some (.pending (ks ++ more))) ∨
    ∃ r before after, r.supported = true ∧ t.world.tasks.lookup id = some (.settled r) ∧
      history = s.world.tasks.queue ++ (before ++ Async.jobs ks r ++ after) := by
  obtain ⟨_,q,change⟩ := job_promises run
  rcases change.waiting valid pending with remains | ⟨r,l,b,ok,done,order⟩
  · exact .inl remains
  · exact .inr ⟨r,l,b,ok,done,by rw [q,order]⟩



theorem File.Execution.effects (run : f.Execution last) :
    Delta (initialWorld f).record last.world.record := by
  obtain ⟨_,_,started,queue,_⟩ := run
  exact (launch_segment started).effects.trans (job_effects queue)

theorem File.Execution.atMostOnce (run : f.Execution last) (id : Nat) :
    PromiseMethod.wins id last.world.trace ≤ 1 := by
  obtain ⟨log,eq,_,winners⟩ := run.effects.winners
  change last.world.trace = log at eq
  rw [eq]
  have count : 0 + PromiseMethod.wins id log ≤ 1 := winners id
  rw [Nat.zero_add] at count
  exact count



theorem File.Execution.host_events (run : f.Execution last) :
    last.world.host.reports = Async.notifications last.world.host.trace ∧
    last.world.host.checks = Async.passed last.world.host.trace :=
  Async.Effects.observed run.effects.host

end JsProof.Test262.AsyncPromiseFinally
