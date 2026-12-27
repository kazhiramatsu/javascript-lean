import Test262AsyncEffects

/-! Whole-execution postconditions for Test262 async scripts. Initial
    effects include the entire synchronous prefix of an async invocation.
    Later effects include all queued callbacks, including callbacks which
    run after the host has already received its success notification. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Async
open Reactions AsyncPost
variable {s t : Runtime} {history : List (Job Reaction)}

theorem job_effects (run : Runs scriptJobs s history t) : Effects s t := by
  apply run.monotone (fun w => w) Effects Effects.refl (fun _ _ _ a b => a.trans b)
  intro w v j js _ step
  exact (Effects.drop w).trans (Segment.fromJob step).toEffects

theorem job_promises (run : Runs scriptJobs s history t) :
    ∃ added, history = s.promises.queue ++ added ∧ Change s.promises t.promises added := by
  apply change_history Runtime.promises (fun _ => rfl) _ run
  intro w v j js q h
  have before : w.dropHead.promises = { w.promises with queue := js } := by
    change { w.promises with queue := w.promises.queue.tail } = _
    change w.promises.queue = _ at q
    rw [q]
    rfl
  rw [← before]
  exact (Segment.fromJob h).tasks

theorem Quiesces.frame (steps : Quiesces s t) :
    Effects s t ∧ ∃ log added, Runs scriptJobs s log t ∧
      log = s.promises.queue ++ added ∧ Change s.promises t.promises added := by
  obtain ⟨log,r⟩ := script_iff.mp steps
  obtain ⟨added,q,h⟩ := job_promises r
  exact ⟨job_effects r,log,added,r,q,h⟩

theorem Quiesces.settled {id : Nat} {r : Outcome}
    (steps : Quiesces s t) (valid : id < s.promises.fresh)
    (ready : s.promises.lookup id = some (.settled r)) :
    t.promises.lookup id = some (.settled r) := by
  obtain ⟨_,_,_,_,_,change⟩ := steps.frame
  exact change.retain valid ready

theorem Quiesces.subscribers {id : Nat} {ks : List Reaction}
    (steps : Quiesces s t) (valid : id < s.promises.fresh)
    (listening : s.promises.lookup id = some (.pending ks)) :
    (∃ more, t.promises.lookup id = some (.pending (ks ++ more))) ∨
    ∃ r before after, r.supported = true ∧ t.promises.lookup id = some (.settled r) ∧
      Runs scriptJobs s (s.promises.queue ++ (before ++ jobs ks r ++ after)) t := by
  obtain ⟨_,log,added,run,q,change⟩ := steps.frame
  rcases change.waiting valid listening with remains | ⟨r,l,f,ok,settled,order⟩
  · exact .inl remains
  · exact .inr ⟨r,l,f,ok,settled,by rw [← order,← q]; exact run⟩

-- A successful host verdict is witnessed by the actual occurrence of
-- exactly one successful host event and no earlier or later failed check.
def GoodEvents (xs : List Event) : Prop :=
  Event.check false ∉ xs ∧ ∃ v, notifications xs = [v] ∧ v.truth = false

theorem Effects.good {m : Main} (h : Effects {} t) (ok : Accepted m t) :
    GoodEvents t.trace := by
  obtain ⟨reports,checks⟩ := h.observed
  obtain ⟨_,_,_,clear,v,once,success⟩ := ok
  exact ⟨no_failed_check (checks.symm.trans clear),v,reports.symm.trans once,success⟩

theorem Executes.events {p : Program} {m : Main} (run : Executes p m t) :
    t.reports = notifications t.trace ∧ t.checks = passed t.trace := by
  obtain ⟨s,init,steps⟩ := run
  exact ((Segment.fromScript init).toEffects.trans steps.frame.1).observed

theorem Program.postcondition {p : Program} (ok : p.Passes) :
    ∃ first last log added,
      scriptRun {} p.statements = some (.normal,first) ∧
      Runs scriptJobs first log last ∧ log = first.promises.queue ++ added ∧
      Change first.promises last.promises added ∧
      Effects first last ∧ GoodEvents last.trace ∧ Accepted .normal last ∧
      ∀ n, p.run n = some (.normal,last) ↔ log.length ≤ n := by
  obtain ⟨m,last,⟨first,init,steps⟩,accept⟩ := ok
  have mEq := accept.1
  subst m
  obtain ⟨effects,log,added,h,q,changes⟩ := steps.frame
  have all := (Segment.fromScript init).toEffects.trans effects
  exact ⟨first,last,log,added,init,h,q,changes,effects,all.good accept,accept,
    script_budget init h⟩

theorem failed_check_sticks {m : Main} (steps : Quiesces s t)
    (failed : s.checks = false) : ¬ Accepted m t := by
  intro accepted
  have bad := steps.frame.1.no_erasure failed
  rw [accepted.2.2.2.1] at bad
  cases bad

theorem duplicate_sticks {m : Main} (steps : Quiesces s t)
    (twice : 1 < s.reports.length) : ¬ Accepted m t := by
  intro accepted
  exact Nat.not_lt_of_ge (steps.frame.1.no_duplicate accepted) twice

end JsProof.Test262.Async
