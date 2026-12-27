import Test262AsyncReturnedSegment

/-!
Reactions preserve earlier settlements and the order of queued subscribers. The same call-once and host-event theorems cover the rejection route, including a missed private brand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open PromiseMethod (Job Delta)
open Async (Outcome)

variable {f : Client} {s t last : State} {r : Outcome}

variable {history : List Job}

theorem job_effects (run : Reactions.Runs f.engine s history t) :
    Delta s.world.record t.world.record := by
  apply run.monotone (fun w => w.world.record) Delta Delta.refl (fun _ _ _ x y => x.trans y)
  intro w v j js _ step
  exact (job_segment (s := pop w) (c := f) (j := j) step).effects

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
  exact (job_segment (s := pop w) (c := f) (j := j) h).tasks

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




theorem Client.Execution.effects (run : f.Execution history last) :
    Delta f.seed.initial.record last.world.record := by
  obtain ⟨_,started,queue⟩ := run
  exact (launch_segment started).effects.trans (job_effects queue)

theorem Client.Execution.atMostOnce (run : f.Execution history last) (id : Nat) :
    PromiseMethod.wins id last.world.trace ≤ 1 := by
  obtain ⟨log,eq,_,winners⟩ := run.effects.winners
  have eq' : last.world.trace = log := by
    have initial : f.seed.initial.trace = [] := by cases f.seed <;> rfl
    change last.world.trace = f.seed.initial.trace ++ log at eq
    rw [initial] at eq
    exact eq
  rw [eq']
  have zero : PromiseMethod.used f.seed.initial.claimed id = 0 := by cases f.seed <;> rfl
  have n := winners id
  change PromiseMethod.used f.seed.initial.claimed id + _ ≤ _ at n
  rw [zero,Nat.zero_add] at n
  exact n

theorem Client.Execution.host_events (run : f.Execution history last) :
    last.world.host.reports = Async.notifications last.world.host.trace ∧
    last.world.host.checks = Async.passed last.world.host.trace := by
  have h := run.effects.host
  have init : f.seed.initial.host = {} := by cases f.seed <;> rfl
  change Async.Effects f.seed.initial.host last.world.host at h
  rw [init] at h
  exact Async.Effects.observed h

end JsProof.Test262.AsyncReturned
