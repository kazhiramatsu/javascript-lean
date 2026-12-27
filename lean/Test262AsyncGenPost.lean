import Test262AsyncGenEffects

/-!
Whole-execution guarantees for direct and delegated for-await consumers.
The equations count successful bodies, pulls and actual fetched elements.
They remain valid for rejected and prematurely terminated runs.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncGen
open Reactions AsyncPost
variable {p : Program} {s t : World} {history : List (Async.Job Tag)}

theorem job_effects (run : Runs (loopJobs p) s history t) : Delta 0 s.record t.record := by
  apply run.monotone World.record (Delta 0) Delta.refl (fun _ _ _ a b => a.trans b)
  intro w v j js _ h
  change handle p _ j = some v at h
  exact (Segment.fromJob h).effects

theorem job_promises (run : Runs (loopJobs p) s history t) :
    ∃ added, history = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added := by
  apply Async.change_history World.tasks (fun _ => rfl) _ run
  intro w v j js q h
  change w.tasks.queue = _ at q
  rw [loop_pop p q] at h
  change handle p _ j = some v at h
  exact (Segment.fromJob h).tasks

theorem Quiesces.frame (steps : Quiesces p s t) :
    Delta 0 s.record t.record ∧ ∃ log added, Runs (loopJobs p) s log t ∧
      log = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added := by
  obtain ⟨log,r⟩ := loop_iff.mp steps
  obtain ⟨added,q,change⟩ := job_promises r
  exact ⟨job_effects r,log,added,r,q,change⟩

theorem Quiesces.count (steps : Quiesces p s t) :
    ∃ later, t.trace = s.trace ++ later ∧ t.count = s.count + pulls later ∧
      t.remaining = s.remaining.drop (pulls later) ∧
      t.remaining.length + fetched later = s.remaining.length :=
  steps.frame.1.events

theorem Quiesces.settled {id : Nat} {r : Async.Outcome}
    (steps : Quiesces p s t) (valid : id < s.tasks.fresh)
    (ready : s.tasks.lookup id = some (.settled r)) :
    t.tasks.lookup id = some (.settled r) := by
  obtain ⟨_,_,_,_,_,change⟩ := steps.frame
  exact change.retain valid ready

theorem Quiesces.subscribers {id : Nat} {ks : List Tag}
    (steps : Quiesces p s t) (valid : id < s.tasks.fresh)
    (listening : s.tasks.lookup id = some (.pending ks)) :
    (∃ more, t.tasks.lookup id = some (.pending (ks ++ more))) ∨
    ∃ r before after, r.supported = true ∧ t.tasks.lookup id = some (.settled r) ∧
      Runs (loopJobs p) s (s.tasks.queue ++ (before ++ Async.jobs ks r ++ after)) t := by
  obtain ⟨_,log,added,run,q,change⟩ := steps.frame
  rcases change.waiting valid listening with remains | ⟨r,l,f,ok,settled,order⟩
  · exact .inl remains
  · exact .inr ⟨r,l,f,ok,settled,by rw [← order,← q]; exact run⟩

def Measured (p : Program) (t : World) : Prop :=
  pulls t.trace = t.count+1 ∧
  t.remaining = p.items.drop (t.count+1) ∧
  t.remaining.length + fetched t.trace = p.items.length

theorem empty_counts (p : Program) :
    pulls (fresh p).trace = 0 ∧ fetched (fresh p).trace = 0 := by
  unfold fresh
  cases p.delegated <;> cases p.form <;> exact ⟨rfl,rfl⟩

theorem measured (init : launch p = some s) (steps : Quiesces p s t) : Measured p t := by
  obtain ⟨xs,trace,count,tail,len⟩ := ((Segment.fromLaunch init).effects.trans steps.frame.1).events
  change t.trace = (fresh p).trace ++ xs at trace
  change t.count + 1 = 0 + pulls xs at count
  rw [Nat.zero_add] at count
  obtain ⟨started,read⟩ := empty_counts p
  refine ⟨?_,?_,?_⟩
  · rw [trace,pulls_append,started,Nat.zero_add,count]
  · rw [count]
    exact tail
  · rw [trace,fetched_append,read,Nat.zero_add]
    exact len

theorem Program.measured_run {n : Nat} (run : p.run n = some t) : Measured p t := by
  obtain ⟨s,init,steps⟩ := Program.sound run
  exact measured init steps

theorem Measured.read_count (h : Measured p t) :
    fetched t.trace = p.items.length - t.remaining.length := by
  rw [← h.2.2,Nat.add_sub_cancel_left]

theorem Measured.leftover (h : Measured p t) (more : t.count+1 ≤ p.items.length) :
    fetched t.trace = t.count+1 := by
  rw [h.read_count,h.2.1,List.length_drop,Nat.sub_sub_self more]

theorem Measured.exhausted (h : Measured p t) (all : p.items.length ≤ t.count+1) :
    t.remaining = [] ∧ fetched t.trace = p.items.length := by
  have empty : t.remaining = [] := by
    rw [h.2.1]
    exact List.drop_eq_nil_of_le all
  rw [h.read_count,empty]
  exact ⟨rfl,rfl⟩

theorem host_events (init : launch p = some s) (steps : Quiesces p s t) :
    t.host.reports = Async.notifications t.host.trace ∧ t.host.checks = Async.passed t.host.trace :=
  Async.Effects.observed ((Segment.fromLaunch init).effects.trans steps.frame.1).host

theorem good_events (init : launch p = some s) (steps : Quiesces p s t) (ok : Accepted t) :
    Async.GoodEvents t.host.trace := by
  obtain ⟨reports,checks⟩ := host_events init steps
  obtain ⟨_,clear,v,once,success⟩ := ok.reported
  exact ⟨Async.no_failed_check (checks.symm.trans clear),v,reports.symm.trans once,success⟩

theorem Program.postcondition (ok : p.Passes) :
    ∃ first last log added,
      launch p = some first ∧ Runs (loopJobs p) first log last ∧
      log = first.tasks.queue ++ added ∧ Async.Change first.tasks last.tasks added ∧
      Delta 0 first.record last.record ∧ Measured p last ∧
      Async.GoodEvents last.host.trace ∧ Accepted last ∧
      ∀ n, p.run n = some last ↔ log.length ≤ n := by
  obtain ⟨first,last,init,steps,accept⟩ := ok
  obtain ⟨effects,log,added,h,q,changes⟩ := steps.frame
  exact ⟨first,last,log,added,init,h,q,changes,effects,measured init steps,
    good_events init steps accept,accept,loop_budget init h⟩

end JsProof.Test262.AsyncGen
