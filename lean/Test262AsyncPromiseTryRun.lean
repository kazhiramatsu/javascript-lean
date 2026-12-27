import Test262AsyncPromiseTryTape

/-!
Program execution is a synchronous launch followed by a complete FIFO history. The five-step bound includes every reaction of the throwsAsync profile. Exhausting the bound with a nonempty queue cannot certify a program.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseTry
open PromiseMethod (World Job Tag pop)
open Reactions (Runs)
open Async (Outcome bind_some)

variable {f : File} {c : Context} {s t : World} {history : List Job}

theorem job_effects (run : Runs (engine f c) s history t) : PromiseMethod.Delta s.record t.record := by
  apply run.monotone World.record PromiseMethod.Delta PromiseMethod.Delta.refl (fun _ _ _ a b => a.trans b)
  intro w v j js _ h
  exact (handle_segment (f := f) (c := c) (s := pop w) (j := j) h).effects

theorem job_promises (run : Runs (engine f c) s history t) :
    ∃ added, history = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added := by
  apply Async.change_history World.tasks (fun _ => rfl) _ run
  intro w v j js q h
  have before : (pop w).tasks = { w.tasks with queue := js } := by
    change w.tasks.queue = j :: js at q
    change { w.tasks with queue := w.tasks.queue.tail } = _
    rw [q]
    rfl
  rw [← before]
  exact (handle_segment (f := f) (c := c) (s := pop w) (j := j) h).tasks

theorem settled {id : Nat} {r : Async.Outcome} (run : Runs (engine f c) s history t)
    (valid : id < s.tasks.fresh) (ready : s.tasks.lookup id = some (.settled r)) :
    t.tasks.lookup id = some (.settled r) := by
  obtain ⟨_,_,change⟩ := job_promises run
  exact change.retain valid ready

theorem fifo {id : Nat} {ks : List Tag} (run : Runs (engine f c) s history t)
    (valid : id < s.tasks.fresh) (waiting : s.tasks.lookup id = some (.pending ks)) :
    (∃ more, t.tasks.lookup id = some (.pending (ks ++ more))) ∨
    ∃ r before after, r.supported = true ∧ t.tasks.lookup id = some (.settled r) ∧
      history = s.tasks.queue ++ (before ++ Async.jobs ks r ++ after) := by
  obtain ⟨_,q,change⟩ := job_promises run
  rcases change.waiting valid waiting with remains | ⟨r,l,f,ok,done,order⟩
  · exact .inl remains
  · exact .inr ⟨r,l,f,ok,done,by rw [q,order]⟩


structure Final where
  context : Context
  jobs : List Job
  world : World
  deriving Repr

def File.run (f : File) : Option Final := do
  let ⟨c,s⟩ ← f.launch
  let (jobs,t) ← tape (engine f c) s 5
  return ⟨c,jobs,t⟩

def File.Execution (f : File) (last : Final) : Prop :=
  ∃ s, f.launch = some ⟨last.context,s⟩ ∧
    Runs (engine f last.context) s last.jobs last.world ∧ last.jobs.length ≤ 5

theorem File.run_iff (f : File) (last : Final) :
    f.run = some last ↔ f.Execution last := by
  unfold run
  constructor
  · intro ok
    obtain ⟨⟨_,s⟩,launch,ok⟩ := bind_some ok
    obtain ⟨⟨_,_⟩,stepped,ok⟩ := bind_some ok
    cases ok
    exact ⟨s,launch,tape_iff.mp stepped⟩
  · rintro ⟨s,launch,job,len⟩
    rw [launch]
    change (tape (engine f last.context) s 5 >>= _) = _
    rw [tape_iff.mpr ⟨job,len⟩]
    rfl

variable {last other : Final}

theorem File.Execution.unique (x : f.Execution last) (y : f.Execution other) : last = other :=
  Option.some.inj (((f.run_iff _).mpr x).symm.trans ((f.run_iff _).mpr y))

theorem File.Execution.effects (run : f.Execution last) :
    PromiseMethod.Delta initial.record last.world.record := by
  obtain ⟨_,started,queue,_⟩ := run
  exact (launch_ok started).effects.effects.trans (job_effects queue)

theorem File.Execution.atMostOnce (run : f.Execution last) (id : Nat) :
    PromiseMethod.wins id last.world.trace ≤ 1 := by
  obtain ⟨log,eq,_,winners⟩ := run.effects.winners
  change last.world.trace = log at eq
  rw [eq]
  have count : 0 + PromiseMethod.wins id log ≤ 1 := winners id
  rw [Nat.zero_add] at count
  exact count

theorem File.Execution.synchronous (run : f.Execution last) :
    ∃ s, Started f last.context s ∧
      Runs (engine f last.context) s last.jobs last.world := by
  obtain ⟨s,started,queue,_⟩ := run
  exact ⟨s,launch_ok started,queue⟩

end JsProof.Test262.AsyncPromiseTry
