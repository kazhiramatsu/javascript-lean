import Test262PromiseStaticShape

/-!
Synchronous success and a diagnostic for an unhandled rejection are disjoint. Both require all user assertions, at least one observation, no $DONE calls and an empty job queue. The diagnostic requires precisely the new promise in the unhandled list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseStatic
open PromiseTry (State Recorded verify)

def File.run : File → Option (Bool × State)
  | .prefixChecks h ps => some (attempt {} h ps)
  | .positive c => do
    guard c.valid
    let b ← invoke {} c.request
    return verify b.state (c.tests b)

inductive File.Execution : File → State → Prop where
  | prefixChecks {h ps last} : Attempted {} h ps last → Execution (.prefixChecks h ps) last
  | positive {c : Check} {b last} : c.valid = true → Invoked {} c.request b →
    Recorded b.state (c.tests b) last → Execution (.positive c) last

theorem File.run_iff (f : File) (last : State) :
    f.run = some (true,last) ↔ f.Execution last := by
  constructor
  · intro h
    cases f with
    | prefixChecks h₀ ps =>
      exact .prefixChecks ((attempt_iff _ _ _ _).mp (Option.some.inj h))
    | positive c =>
      rw [run] at h
      obtain ⟨valid,h⟩ := AsyncPromiseIter.guardSome h
      obtain ⟨b,op,h⟩ := Async.bind_some h
      exact .positive valid ((invoke_iff _ _ _).mp op)
        ((PromiseTry.verify_iff _ _ _).mp (Option.some.inj h))
  · intro h
    cases h with
    | prefixChecks done => exact congrArg some ((attempt_iff _ _ _ _).mpr done)
    | @positive c b _ valid op done =>
      rw [run,valid]
      change (do let b ← invoke {} c.request; return verify b.state (c.tests b)) = _
      rw [(invoke_iff _ _ _).mpr op]
      exact congrArg some ((PromiseTry.verify_iff _ _ _).mpr done)

def File.Success (f : File) (last : State) : Prop :=
  f.Execution last ∧ last.Normal

def File.check (f : File) : Bool :=
  f.run.any fun result => result.1 && result.2.complete

theorem File.check_iff (f : File) : f.check = true ↔ ∃ last, f.Success last := by
  unfold check
  constructor
  · intro ok
    cases e : f.run with
    | none => rw [e] at ok; cases ok
    | some result =>
      obtain ⟨b,s⟩ := result
      rw [e] at ok
      obtain ⟨pass,normal⟩ := Bool.and_eq_true_iff.mp ok
      change b = true at pass
      subst b
      exact ⟨s,(f.run_iff _).mp e,(s.normal_iff).mp normal⟩
  · rintro ⟨last,run,ok⟩
    rw [(f.run_iff _).mpr run]
    exact last.normal_iff.mpr ok

theorem File.Execution.unique {f : File} {s t : State}
    (left : f.Execution s) (right : f.Execution t) : s = t := by
  have h := Option.some.inj (((f.run_iff _).mpr left).symm.trans ((f.run_iff _).mpr right))
  exact (Prod.mk.inj h).2

def noticed (s : State) :=
  s.world.tasks.queue.isEmpty && decide (s.world.tasks.unhandled = [0]) &&
    s.world.host.reports.isEmpty && s.world.host.checks && !s.world.host.trace.isEmpty

structure Notification (s : State) : Prop where
  drained : s.world.tasks.queue = []
  unhandled : s.world.tasks.unhandled = [0]
  silent : s.world.host.reports = []
  accepted : s.world.host.checks = true
  observed : s.world.host.trace.isEmpty = false

theorem notification_iff (s : State) : noticed s = true ↔ Notification s := by
  unfold noticed
  constructor
  · intro ok
    obtain ⟨ok,seen⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok,checks⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok,reports⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨jobs,handled⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨PromiseTry.empty jobs,of_decide_eq_true handled,PromiseTry.empty reports,checks,?_⟩
    cases observed : s.world.host.trace.isEmpty with
    | false => rfl
    | true => rw [observed] at seen; cases seen
  · intro normal
    rw [normal.drained,normal.unhandled,normal.silent,normal.accepted,normal.observed]
    rfl

def File.diagnostic (f : File) : Bool :=
  f.run.any fun result => result.1 && noticed result.2

theorem File.diagnostic_iff (f : File) : f.diagnostic = true ↔ ∃ last, f.Execution last ∧ Notification last := by
  unfold diagnostic
  constructor
  · intro ok
    cases e : f.run with
    | none => rw [e] at ok; cases ok
    | some result =>
      obtain ⟨b,s⟩ := result
      rw [e] at ok
      obtain ⟨pass,normal⟩ := Bool.and_eq_true_iff.mp ok
      change b = true at pass
      subst b
      exact ⟨s,(f.run_iff _).mp e,(notification_iff s).mp normal⟩
  · rintro ⟨last,run,ok⟩
    rw [(f.run_iff _).mpr run]
    exact (notification_iff last).mpr ok

theorem File.separate {f : File} (tracked : f.diagnostic = true) : f.check = false := by
  obtain ⟨s,run,notice⟩ := f.diagnostic_iff.mp tracked
  cases c : f.check with
  | false => rfl
  | true =>
    obtain ⟨t,exec,normal⟩ := f.check_iff.mp c
    cases run.unique exec
    have e := normal.handled.symm.trans notice.unhandled
    cases e

end JsProof.Test262.PromiseStatic
