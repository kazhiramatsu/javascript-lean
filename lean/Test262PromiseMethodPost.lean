import Test262PromiseMethodLaunch

/-!
The following statements hold for every finite drained execution,
including those which fail to call $DONE. Unresolved promises may remain
at quiescence. The history contains every initially queued job and every
job appended during execution in enqueue order.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PromiseMethod
open Reactions

variable {s t u : World} {history : List Job} {p : Program} {helpers : Bool}

theorem job_effects (run : Runs engine s history t) : Delta s.record t.record := by
  apply run.monotone World.record Delta Delta.refl (fun _ _ _ a b => a.trans b)
  intro w v j js _ h
  exact (Segment.job (s := pop w) (j := j) h).effects

theorem job_promises (run : Runs engine s history t) :
    ∃ added, history = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added := by
  apply Async.change_history World.tasks (fun _ => rfl) _ run
  intro w v j js q h
  have before : (pop w).tasks = { w.tasks with queue := js } := by
    change w.tasks.queue = j :: js at q
    change { w.tasks with queue := w.tasks.queue.tail } = _
    rw [q]
    rfl
  rw [← before]
  exact (Segment.job (s := pop w) (j := j) h).tasks

theorem settled {id : Nat} {r : Async.Outcome} (run : Runs engine s history t)
    (valid : id < s.tasks.fresh) (ready : s.tasks.lookup id = some (.settled r)) :
    t.tasks.lookup id = some (.settled r) := by
  obtain ⟨_,_,change⟩ := job_promises run
  exact change.retain valid ready

theorem fifo {id : Nat} {ks : List Tag} (run : Runs engine s history t)
    (valid : id < s.tasks.fresh) (waiting : s.tasks.lookup id = some (.pending ks)) :
    (∃ more, t.tasks.lookup id = some (.pending (ks ++ more))) ∨
    ∃ r before after, r.supported = true ∧ t.tasks.lookup id = some (.settled r) ∧
      history = s.tasks.queue ++ (before ++ Async.jobs ks r ++ after) := by
  obtain ⟨_,q,change⟩ := job_promises run
  rcases change.waiting valid waiting with remains | ⟨r,l,f,ok,done,order⟩
  · exact .inl remains
  · exact .inr ⟨r,l,f,ok,done,by rw [q,order]⟩

theorem later_ignored {cap : Pair} {r : Async.Outcome}
    (first : s.attempt cap r = some t) (run : Runs engine t history u)
    (later : Async.Outcome) : u.attempt cap later = some u :=
  ignored ((job_effects run).kept (committed first)) later

theorem script_effects (start : p.launch helpers = some s) (run : Runs engine s history t) :
    Delta (World.record { helpers }) t.record :=
  (Segment.script (s := { helpers }) start).effects.trans (job_effects run)

theorem host_events (start : p.launch helpers = some s) (run : Runs engine s history t) :
    t.host.reports = Async.notifications t.host.trace ∧ t.host.checks = Async.passed t.host.trace :=
  Async.Effects.observed (script_effects start run).host

def Measured (t : World) : Prop :=
  t.sequence = pushes t.trace ∧
  ∀ key, wins key t.trace = used t.claimed key ∧ wins key t.trace ≤ 1

theorem measured (start : p.launch helpers = some s) (run : Runs engine s history t) :
    Measured t := by
  obtain ⟨log,eq,seq,n⟩ := (script_effects start run).events
  change t.trace = log at eq
  unfold Measured
  rw [eq]
  refine ⟨seq,?_⟩
  intro key
  have count : used t.claimed key = 0 + wins key log := n key
  rw [Nat.zero_add] at count
  exact ⟨count.symm,by rw [← count]; exact used_le _ _⟩

-- A finally callback is invoked without arguments. A synchronous throw
-- skips the temporary cleanup promise. Otherwise its settlement decides
-- whether to preserve the original outcome or replace it with a rejection.
theorem cleanup_throw (s : World) (cap : Pair) (old : Async.Outcome) (e : Async.Value) :
    cleaned s cap old (.rejected e) = s.attempt cap (.rejected e) := rfl

theorem cleanup_restore (s : World) (cap : Pair) (old : Async.Outcome) (v : Async.Value) :
    handle s (.restore cap old,.fulfilled v) = s.attempt cap old := rfl

theorem cleanup_replace (s : World) (cap : Pair) (old : Async.Outcome) (e : Async.Value) :
    handle s (.restore cap old,.rejected e) = s.attempt cap (.rejected e) := rfl

theorem cleanup_zero (s : World) (code : List Command) :
    callback s {} (.callback code) = body ⟨0,Async.undef⟩ (s.log (.argumentCount 0)) code := rfl

theorem handler_one (s : World) (code : List Command) (r : Async.Outcome) :
    callback s ⟨1,value r⟩ (.callback code) =
      body ⟨1,value r⟩ (s.log (.argumentCount 1)) code := rfl

end JsProof.Test262.PromiseMethod
