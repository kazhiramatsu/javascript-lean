import Test262AsyncForWriteOrder

/-! The shared Promise frame gives the complete FIFO history and
    retention of existing settlements. The consumer fetches exactly one
    element, even on an abrupt assignment. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForWrite
open Reactions
open Async (bind_some)

variable {p : Program} {strict helpers : Bool} {s t : World} {history : List Job}

theorem job_effects (run : Runs (engine strict helpers p) s history t) :
    AsyncGen.Delta 0 s.core.record t.core.record := by
  apply run.monotone (fun w => w.core.record) (AsyncGen.Delta 0)
    AsyncGen.Delta.refl (fun _ _ _ a b => a.trans b)
  intro w v j js q h
  have change : Delta strict helpers p (pop w) j v := handled h
  exact change.segment.effects

theorem job_promises (run : Runs (engine strict helpers p) s history t) :
    ∃ added, history = s.core.tasks.queue ++ added ∧ Async.Change s.core.tasks t.core.tasks added := by
  apply Async.change_history (fun w => w.core.tasks) (fun _ => rfl) _ run
  intro w v j js q h
  have change : Delta strict helpers p (pop w) j v := handled h
  have before : (pop w).core.tasks = { w.core.tasks with queue := js } := by
    change { w.core.tasks with queue := w.core.tasks.queue.tail } = _
    change w.core.tasks.queue = _ at q
    rw [q]
    rfl
  rw [← before]
  exact change.segment.tasks

theorem subscribers {id : Nat} {ks : List AsyncGen.Tag}
    (run : Runs (engine strict helpers p) s history t) (valid : id < s.core.tasks.fresh)
    (pending : s.core.tasks.lookup id = some (.pending ks)) :
    (∃ more, t.core.tasks.lookup id = some (.pending (ks ++ more))) ∨
    ∃ r before after, r.supported = true ∧ t.core.tasks.lookup id = some (.settled r) ∧
      history = s.core.tasks.queue ++ (before ++ Async.jobs ks r ++ after) := by
  obtain ⟨_,q,change⟩ := job_promises run
  rcases change.waiting valid pending with remains | ⟨r,pre,post,ok,final,order⟩
  · exact .inl remains
  · exact .inr ⟨r,pre,post,ok,final,by rw [← order]; exact q⟩

theorem launch_at (init : launch strict helpers p = some s) :
    initial p strict helpers = some s.start ∧ AsyncGen.launch (protocol p s.start.value) = some s.core ∧ s.stage = .waiting := by
  unfold launch at init
  obtain ⟨_,start,init⟩ := bind_some init
  obtain ⟨_,call,init⟩ := bind_some init
  cases init
  exact ⟨start,call,rfl⟩

theorem all_effects (init : launch strict helpers p = some s) (run : Runs (engine strict helpers p) s history t) :
    AsyncGen.Delta 1 (AsyncGen.fresh (protocol p s.start.value)).record t.core.record :=
  (AsyncGen.Segment.fromLaunch (launch_at init).2.1).effects.trans (job_effects run)

theorem fetched_one (init : launch strict helpers p = some s) (run : Runs (engine strict helpers p) s history t) :
    AsyncGen.pulls t.core.trace = t.core.count+1 ∧ t.core.remaining = [] ∧
    AsyncGen.fetched t.core.trace = 1 := by
  obtain ⟨xs,trace,count,tail,len⟩ := (all_effects init run).events
  change t.core.trace = (AsyncGen.fresh (protocol p s.start.value)).trace ++ xs at trace
  change t.core.count+1 = 0 + AsyncGen.pulls xs at count
  rw [Nat.zero_add] at count
  obtain ⟨started,read⟩ := AsyncGen.empty_counts (protocol p s.start.value)
  have empty : t.core.remaining = [] := by
    change t.core.remaining = [transport s.start.value].drop (AsyncGen.pulls xs) at tail
    rw [tail,← count]
    exact List.drop_eq_nil_of_le (Nat.succ_le_succ (Nat.zero_le _))
  refine ⟨?_,empty,?_⟩
  · rw [trace,AsyncGen.pulls_append,started,Nat.zero_add,count]
  · change t.core.remaining.length + AsyncGen.fetched xs = 1 at len
    rw [empty,List.length_nil,Nat.zero_add] at len
    rw [trace,AsyncGen.fetched_append,read,Nat.zero_add,len]

theorem host_events (init : launch strict helpers p = some s) (run : Runs (engine strict helpers p) s history t)
    (ok : AsyncGen.Accepted t.core) : Async.GoodEvents t.core.host.trace := by
  obtain ⟨reports,checks⟩ := Async.Effects.observed (all_effects init run).host
  obtain ⟨_,clear,v,once,success⟩ := ok.reported
  exact ⟨Async.no_failed_check (checks.symm.trans clear),v,reports.symm.trans once,success⟩

end JsProof.Test262.AsyncForWrite
