import Test262PromiseMethodPost

/-!
A Pass has a finite complete execution satisfying the asynchronous host
contract. Running out of fuel yields no result. A negative result must
also exhibit a complete execution with a failing host verdict.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PromiseMethod
open Reactions
open Async (bind_some)

def Accepted (s : World) : Prop := s.tasks.queue = [] ∧ Async.Accepted .normal s.observed

theorem World.verdict_iff (s : World) : s.verdict = .complete ↔ Accepted s := by
  unfold verdict Accepted
  cases q : s.tasks.queue with
  | nil => exact ⟨fun h => ⟨rfl,(Async.verdict_iff _ _).mp h⟩,
                     fun h => (Async.verdict_iff _ _).mpr h.2⟩
  | cons j js =>
    constructor
    · intro h; cases h
    · rintro ⟨bad,_⟩; cases bad

structure Execution (p : Program) (helpers : Bool) (s : World) (jobs : List Job)
    (t : World) : Prop where
  start : p.launch helpers = some s
  steps : Runs engine s jobs t
  accepted : Accepted t

def Program.Passes (p : Program) (helpers : Bool) : Prop :=
  ∃ s jobs t, Execution p helpers s jobs t

variable {p : Program} {helpers : Bool} {s t u : World} {jobs : List Job}

theorem Program.sound {n : Nat} (h : p.run helpers n = some t) :
    ∃ first history, p.launch helpers = some first ∧ Runs engine first history t ∧
      history.length ≤ n := by
  unfold Program.run at h
  obtain ⟨first,start,h⟩ := bind_some h
  obtain ⟨log,steps,budget⟩ := Engine.sound h
  exact ⟨first,log,start,steps,budget⟩

theorem Program.checked (h : p.check helpers = true) : p.Passes helpers := by
  unfold Program.check at h
  cases eval : p.run helpers 64 with
  | none => rw [eval] at h; cases h
  | some t =>
    rw [eval,Option.any_some] at h
    obtain ⟨first,log,start,steps,_⟩ := Program.sound eval
    exact ⟨first,log,t,start,steps,t.verdict_iff.mp (of_decide_eq_true h)⟩

theorem Execution.deterministic {first : World} {other : List Job}
    (x : Execution p helpers s jobs t) (y : Execution p helpers first other u) :
    s = first ∧ jobs = other ∧ t = u := by
  have eq := Option.some.inj (x.start.symm.trans y.start)
  subst first
  exact ⟨rfl,x.steps.deterministic y.steps⟩

theorem Program.refute {n : Nat} (h : p.run helpers n = some t)
    (bad : ¬ Accepted t) : ¬ p.Passes helpers := by
  rintro ⟨first,log,last,ok⟩
  obtain ⟨other,history,start,steps,_⟩ := Program.sound h
  have eq := Option.some.inj (start.symm.trans ok.start)
  subst other
  have final := (steps.deterministic ok.steps).2
  subst last
  exact bad ok.accepted

theorem Execution.replay (h : Execution p helpers s jobs t) (n : Nat) :
    p.run helpers n = some t ↔ jobs.length ≤ n := by
  unfold Program.run
  rw [h.start]
  constructor
  · intro eval
    exact (h.steps.budget n).mp ⟨t,eval⟩
  · intro le
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    exact h.steps.replay extra

theorem Execution.notifications (h : Execution p helpers s jobs t) :
    Async.GoodEvents t.host.trace := by
  obtain ⟨reports,checks⟩ := host_events h.start h.steps
  obtain ⟨_,_,_,clear,v,once,success⟩ := h.accepted.2
  exact ⟨Async.no_failed_check (checks.symm.trans clear),v,reports.symm.trans once,success⟩

theorem failed_check_sticks (run : Runs engine s jobs t) (failed : s.host.checks = false) :
    ¬ Accepted t := by
  intro h
  have bad : t.host.checks = false := (job_effects run).host.no_erasure failed
  have good : t.host.checks = true := h.2.2.2.2.1
  rw [bad] at good
  cases good

theorem duplicate_sticks (run : Runs engine s jobs t) (twice : 1 < s.host.reports.length) :
    ¬ Accepted t := by
  intro h
  have once : t.host.reports.length = 1 := h.2.one_done
  obtain ⟨events,_,eq,_⟩ := (job_effects run).host.events
  change t.host.reports = s.host.reports ++ _ at eq
  rw [eq,List.length_append] at once
  have limit := Nat.le_add_right s.host.reports.length (Async.notifications events).length
  rw [once] at limit
  exact Nat.not_lt_of_ge limit twice

structure Post (p : Program) (helpers : Bool) (s : World) (jobs : List Job) (t : World) :
    Prop where
  execution : Execution p helpers s jobs t
  setup : Segment { helpers } s
  effects : Delta s.record t.record
  queue : ∃ added, jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added
  observed : Measured t
  notified : Async.GoodEvents t.host.trace
  replay : ∀ n, p.run helpers n = some t ↔ jobs.length ≤ n

theorem Execution.effects (h : Execution p helpers s jobs t) :
    Post p helpers s jobs t :=
  ⟨h,Segment.script (s := { helpers }) h.start,job_effects h.steps,job_promises h.steps,
    measured h.start h.steps,h.notifications,h.replay⟩

theorem Program.postcondition (ok : p.Passes helpers) :
    ∃ first history last, Post p helpers first history last := by
  obtain ⟨first,history,last,h⟩ := ok
  exact ⟨first,history,last,h.effects⟩

end JsProof.Test262.PromiseMethod
