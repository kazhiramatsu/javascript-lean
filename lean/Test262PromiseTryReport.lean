import Test262PromiseTryAbrupt
import Test262PromiseTryConstruct

/-!
Assertion failures stop evaluation. A synchronous test reaches a complete state only with observations, no host notification, an empty job queue and no pending unhandled rejection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseTry
def verify (s : State) : List Bool → Bool × State
  | [] => (true,s)
  | true::rest => verify {s with world := s.world.check true} rest
  | false::_ => (false,{s with world := s.world.check false})

inductive Recorded : State → List Bool → State → Prop where
  | nil (s) : Recorded s [] s
  | cons {s t xs} : Recorded {s with world := s.world.check true} xs t →
      Recorded s (true::xs) t

theorem verify_iff (s t : State) (xs : List Bool) :
    verify s xs = (true,t) ↔ Recorded s xs t := by
  constructor
  · induction xs generalizing s with
    | nil => intro h; cases h; exact .nil _
    | cons b xs ih =>
      cases b with
      | false => intro h; cases h
      | true => intro h; exact .cons (ih _ h)
  · intro h
    induction h with
    | nil => rfl
    | cons _ ih => exact ih

variable {s t : State} {xs : List Bool}

theorem Recorded.accepted (ok : Recorded s xs t) : xs.all id = true := by
  induction ok with
  | nil => rfl
  | cons _ ih => exact ih

theorem Recorded.retains (ok : Recorded s xs t) :
    t.world.tasks = s.world.tasks ∧ t.trace = s.trace ∧ t.saved = s.saved ∧ t.count = s.count := by
  induction ok with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons _ ih => exact ih

def State.complete (s : State) :=
  s.world.tasks.queue.isEmpty && s.world.tasks.unhandled.isEmpty &&
    s.world.host.reports.isEmpty && s.world.host.checks && !s.world.host.trace.isEmpty

structure State.Normal (s : State) : Prop where
  drained : s.world.tasks.queue = []
  handled : s.world.tasks.unhandled = []
  silent : s.world.host.reports = []
  accepted : s.world.host.checks = true
  observed : s.world.host.trace.isEmpty = false

theorem empty {xs : List α} (ok : xs.isEmpty = true) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons => cases ok

theorem State.normal_iff (s : State) : s.complete = true ↔ s.Normal := by
  unfold complete
  constructor
  · intro ok
    obtain ⟨ok,seen⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok,checks⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok,reports⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨jobs,handled⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨empty jobs,empty handled,empty reports,checks,?_⟩
    cases observed : s.world.host.trace.isEmpty with
    | false => rfl
    | true => rw [observed] at seen; cases seen
  · intro normal
    rw [normal.drained,normal.handled,normal.silent,normal.accepted,normal.observed]
    rfl

end JsProof.Test262.PromiseTry
