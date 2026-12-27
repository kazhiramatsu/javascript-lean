import Test262AsyncPromiseMixedDispatch

/-!
The FIFO runs include every native cleanup step. Both registered and internal dispatch preserve the same native segment and shared capability invariants.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseMixed
open PromiseMethod (Job World Delta)
open AsyncPromiseOrder (State pop)
open Async (Outcome)

variable {f : File} {c : Context} {s t : State} {r : Outcome}

variable {history : List Job}

theorem job_effects (run : Reactions.Runs (engine f c) s history t) :
    Delta s.world.record t.world.record := by
  apply run.monotone (fun w => w.world.record) Delta Delta.refl (fun _ _ _ x y => x.trans y)
  intro w v j js _ step
  exact (handle_segment (s := pop w) (j := j) step).effects

theorem job_promises (run : Reactions.Runs (engine f c) s history t) :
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
  exact (handle_segment (s := pop w) (j := j) h).tasks

theorem settled {id : Nat} (run : Reactions.Runs (engine f c) s history t)
    (valid : id < s.world.tasks.fresh) (ready : s.world.tasks.lookup id = some (.settled r)) :
    t.world.tasks.lookup id = some (.settled r) := by
  obtain ⟨_,_,change⟩ := job_promises run
  exact change.retain valid ready

theorem fifo {id : Nat} {ks : List PromiseMethod.Tag} (run : Reactions.Runs (engine f c) s history t)
    (valid : id < s.world.tasks.fresh) (pending : s.world.tasks.lookup id = some (.pending ks)) :
    (∃ more, t.world.tasks.lookup id = some (.pending (ks ++ more))) ∨
    ∃ r before after, r.supported = true ∧ t.world.tasks.lookup id = some (.settled r) ∧
      history = s.world.tasks.queue ++ (before ++ Async.jobs ks r ++ after) := by
  obtain ⟨_,q,change⟩ := job_promises run
  rcases change.waiting valid pending with remains | ⟨r,l,b,ok,done,order⟩
  · exact .inl remains
  · exact .inr ⟨r,l,b,ok,done,by rw [q,order]⟩



def File.run (f : File) : Option Snapshot := do
  let first ← f.launch
  let last ← (engine f first.context).run first.state (budget first.context first.state)
  return ⟨first.context,last⟩

def File.Execution (f : File) (last : Snapshot) : Prop :=
  ∃ s jobs, f.launch = some ⟨last.context,s⟩ ∧
    Reactions.Runs (engine f last.context) s jobs last.state ∧ jobs.length ≤ (budget last.context s)

theorem File.run_iff (f : File) (last : Snapshot) : f.run = some last ↔ f.Execution last := by
  unfold run
  constructor
  · intro h
    obtain ⟨⟨c,s⟩,launch,h⟩ := Async.bind_some h
    obtain ⟨t,ran,h⟩ := Async.bind_some h
    cases h
    obtain ⟨jobs,steps,len⟩ := Reactions.Engine.sound ran
    exact ⟨s,jobs,launch,steps,len⟩
  · rintro ⟨s,jobs,launch,steps,len⟩
    rw [launch]
    change ((engine f last.context).run s (budget last.context s) >>= _) = _
    obtain ⟨extra,total⟩ := Nat.exists_eq_add_of_le len
    rw [total,steps.replay extra]
    rfl

variable {f : File} {last t : Snapshot}

theorem File.Execution.unique (x : f.Execution last) (y : f.Execution t) : last = t :=
  Option.some.inj (((f.run_iff _).mpr x).symm.trans ((f.run_iff _).mpr y))

theorem File.Execution.effects (run : f.Execution last) :
    Delta f.initial.world.record last.state.world.record := by
  obtain ⟨_,_,started,queue,_⟩ := run
  exact (launch_ok started).effects.native.effects.trans (job_effects queue)

theorem File.Execution.atMostOnce (run : f.Execution last) (id : Nat) :
    PromiseMethod.wins id last.state.world.trace ≤ 1 := by
  obtain ⟨log,eq,_,winners⟩ := run.effects.winners
  change last.state.world.trace = log at eq
  rw [eq]
  have count : 0 + PromiseMethod.wins id log ≤ 1 := winners id
  rw [Nat.zero_add] at count
  exact count

end JsProof.Test262.AsyncPromiseMixed
