import Test262AsyncPromiseFinallySame

/-!
A successful script has an observed reaction result, a complete set of settled allocations, the right receiver list, a single empty host notification and no failed assertions or unhandled rejections.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseFinally
open Async (Outcome)

def resultAt (s : State) (id : Nat) : Option Outcome :=
  match s.world.tasks.lookup id with
  | some (.settled r) => some r
  | _ => none

theorem resultAt_iff {s : State} {id : Nat} {r : Outcome} :
    resultAt s id = some r ↔ s.world.tasks.lookup id = some (.settled r) := by
  unfold resultAt
  cases h : s.world.tasks.lookup id with
  | none => constructor <;> intro h <;> cases h
  | some slot =>
    cases slot with
    | pending => constructor <;> intro h <;> cases h
    | settled => constructor <;> intro h <;> cases h <;> rfl

def File.destination : File → Nat
  | .reuse .. => 2
  | _ => 1

def File.observations (f : File) : List Outcome :=
  if f.isResolving then [] else [f.expected]

def File.receivers : File → List Nat
  | .count .. => []
  | .reuse .. => [0,2,3,1,5]
  | .thunk .. => [3,4]
  | .resolving .. => [3]

def settledAll (s : State) : Nat → Bool
  | 0 => true
  | n+1 => (resultAt s n).isSome && settledAll s n

theorem settledAll_ok {s : State} {n : Nat} (ok : settledAll s n = true) :
    ∀ id < n, ∃ r, s.world.tasks.lookup id = some (.settled r) := by
  induction n with
  | zero => intro _ h; exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rw [settledAll] at ok
    obtain ⟨ready,prior⟩ := Bool.and_eq_true_iff.mp ok
    intro id valid
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ valid) with rfl | smaller
    · cases r : resultAt s id with
      | none => rw [r] at ready; cases ready
      | some x => exact ⟨x,resultAt_iff.mp r⟩
    · exact ih prior _ smaller

def File.complete (f : File) (s : State) : Bool :=
  decide (resultAt s f.destination = some f.expected) &&
  decide (s.observed = f.observations) &&
  decide (s.publicCalls.map Call.source = f.receivers) &&
  decide (s.allocations.map Birth.id = List.range s.world.tasks.fresh) &&
  settledAll s s.world.tasks.fresh &&
  decide (s.world.host.reports = [Async.undef]) &&
  decide (s.world.verdict = .complete)

def File.Success (f : File) (last : State) : Prop :=
  f.Execution last ∧ f.complete last = true

def File.check (f : File) := f.run.any f.complete

theorem File.check_iff (f : File) : f.check = true ↔ ∃ last, f.Success last := by
  unfold check
  constructor
  · intro h
    cases run : f.run with
    | none => rw [run] at h; cases h
    | some last =>
      rw [run] at h
      exact ⟨last,(f.run_iff last).mp run,h⟩
  · rintro ⟨last,run,h⟩
    rw [(f.run_iff last).mpr run]
    exact h


structure File.Post (f : File) (s : State) : Prop where
  delivered : s.world.tasks.lookup f.destination = some (.settled f.expected)
  observations : s.observed = f.observations
  receivers : s.publicCalls.map Call.source = f.receivers
  allocated : s.allocations.map Birth.id = List.range s.world.tasks.fresh
  settled : ∀ id < s.world.tasks.fresh, ∃ r, s.world.tasks.lookup id = some (.settled r)
  drained : s.world.tasks.queue = []
  once : ∀ id, PromiseMethod.wins id s.world.trace ≤ 1
  noUnhandled : s.world.tasks.unhandled = []
  checks : s.world.host.checks = true
  reports : s.world.host.reports = [Async.undef]

theorem File.Success.post {f : File} {s : State} (ok : f.Success s) : f.Post s := by
  obtain ⟨run,done⟩ := ok
  unfold complete at done
  obtain ⟨ok,status⟩ := Bool.and_eq_true_iff.mp done
  obtain ⟨ok,notices⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,slots⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,ids⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,receivers⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨result,observations⟩ := Bool.and_eq_true_iff.mp ok
  have valid : s.world.verdict = .complete := of_decide_eq_true status
  unfold PromiseMethod.World.verdict at valid
  cases drained : s.world.tasks.queue with
  | cons => rw [drained] at valid; cases valid
  | nil =>
    rw [drained] at valid
    obtain ⟨_,_,handled,checked,_⟩ := (Async.verdict_iff .normal s.world.observed).mp valid
    exact ⟨resultAt_iff.mp (of_decide_eq_true result),of_decide_eq_true observations,
      of_decide_eq_true receivers,of_decide_eq_true ids,settledAll_ok slots,drained,
      run.atMostOnce,handled,checked,of_decide_eq_true notices⟩

end JsProof.Test262.AsyncPromiseFinally
