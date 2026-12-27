import Test262AsyncThenableStep

/-!
Effect preservation and first-call ownership for every finite execution, even failing observers. The progress bound is required only to instantiate File.Execution, never to prove invariance across FIFO work.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncThenable
open Reactions
open PromiseMethod (Pair Job Delta wins used used_le pushes)
variable {s t u : State} {f : File} {history : List Job}

theorem job_effects (run : Runs f.engine s history t) :
    Delta s.world.record t.world.record := by
  apply run.monotone (fun w => w.world.record) Delta Delta.refl (fun _ _ _ a b => a.trans b)
  intro w v j js _ h
  exact (Step.handle (f := f) (s := pop w) (j := j) h).native.effects

theorem job_account (run : Runs f.engine s history t) : Growth s.account t.account := by
  apply run.monotone State.account Growth Growth.refl (fun _ _ _ a b => a.trans b)
  intro w v j js _ h
  exact (Step.handle (f := f) (s := pop w) (j := j) h).trace

theorem job_promises (run : Runs f.engine s history t) :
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
  exact (Step.handle (f := f) (s := pop w) (j := j) h).native.tasks

theorem settled {id : Nat} {r : Async.Outcome} (run : Runs f.engine s history t)
    (valid : id < s.world.tasks.fresh) (ready : s.world.tasks.lookup id = some (.settled r)) :
    t.world.tasks.lookup id = some (.settled r) := by
  obtain ⟨_,_,change⟩ := job_promises run
  exact change.retain valid ready

theorem fifo {id : Nat} {ks : List PromiseMethod.Tag} (run : Runs f.engine s history t)
    (valid : id < s.world.tasks.fresh) (waiting : s.world.tasks.lookup id = some (.pending ks)) :
    (∃ more, t.world.tasks.lookup id = some (.pending (ks ++ more))) ∨
    ∃ r before after, r.supported = true ∧ t.world.tasks.lookup id = some (.settled r) ∧
      history = s.world.tasks.queue ++ (before ++ Async.jobs ks r ++ after) := by
  obtain ⟨_,q,change⟩ := job_promises run
  rcases change.waiting valid waiting with remains | ⟨r,l,b,ok,done,order⟩
  · exact .inl remains
  · exact .inr ⟨r,l,b,ok,done,by rw [q,order]⟩

theorem later_ignored {cap : Pair} {r : Async.Outcome} (first : s.request cap r = some t)
    (run : Runs f.engine t history u) (later : Async.Outcome) :
    u.request cap later = some (u.log (.request cap later true)) :=
  State.ignored ((job_effects run).kept (State.claimed first)) later

theorem File.Execution.effects (run : f.Execution t) : Delta f.base.record t.world.record := by
  obtain ⟨_,_,started,queue,_⟩ := run
  exact (Step.start started).native.effects.trans (job_effects queue)

theorem File.Execution.measured (run : f.Execution t) :
    t.world.sequence = f.base.sequence ++ pushes t.world.trace ∧
      ∀ key, wins key t.world.trace = used t.world.claimed key ∧ wins key t.world.trace ≤ 1 := by
  obtain ⟨log,eq,seq,n⟩ := run.effects.events
  change t.world.trace = log at eq
  rw [eq]
  refine ⟨seq,?_⟩
  intro key
  have count : used t.world.claimed key = 0 + wins key log := n key
  rw [Nat.zero_add] at count
  exact ⟨count.symm,by rw [← count]; exact used_le _ _⟩

theorem File.Execution.journal (run : f.Execution t) : Growth f.initial.account t.account := by
  obtain ⟨_,_,started,queue,_⟩ := run
  exact (Step.start started).trace.trans (job_account queue)

theorem File.Execution.account (run : f.Execution t) :
    t.count = increments t.trace ∧ t.rows.reverse = items t.trace ∧
    t.sample.toList = samples t.trace := by
  obtain ⟨log,eq,n,rows,snap,_⟩ := run.journal
  change t.trace = log at eq
  rw [eq]
  change t.count = 0 + increments log at n
  rw [Nat.zero_add] at n
  exact ⟨n,rows,snap⟩

def Sample.At (o : Sample) (s : State) : Prop :=
  ∃ before after, s.trace = before ++ .inspect o :: after ∧
    o.count = increments before ∧ o.rows.reverse = items before ∧
    s.count = o.count + increments after ∧
    s.rows.reverse = o.rows.reverse ++ items after

theorem File.Execution.cut {o : Sample} (run : f.Execution t)
    (seen : t.sample = some o) : o.At t := by
  obtain ⟨n,rows,events⟩ := run.account
  obtain ⟨log,eq,_,_,_,located⟩ := run.journal
  change t.trace = log at eq
  have member : o ∈ samples log := by
    rw [← eq,← events,seen]
    exact .head _
  obtain ⟨before,after,split,count,order⟩ := located o member
  change o.count = 0 + increments before at count
  rw [Nat.zero_add] at count
  change o.rows.reverse = items before at order
  have atCut := eq.trans split
  refine ⟨before,after,atCut,count,order,?_,?_⟩
  · rw [n,atCut,increments_append,count]; rfl
  · rw [rows,atCut,items_append,order]; rfl

end JsProof.Test262.AsyncThenable
