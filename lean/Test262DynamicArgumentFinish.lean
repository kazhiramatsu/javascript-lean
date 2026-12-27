import Test262DynamicArgumentQueue

/-!
The test helper observes the async function and performs one success notification. A positive certificate requires the outer function, every import, each inner text suspension and the unobserved then result all to be fulfilled. Both job and rejection tracking queues must be empty.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgument
open Async (Outcome)
open Objects.Assign (bind_some_iff)

def returned : Outcome := .fulfilled (.scalar .undef)

structure Report where
  pool : Pool
  calls : List Outcome
  deriving Repr

def report (m : Machine) (observer : Nat) (answer : Outcome) : Option Report := do
  let resumed ← pop m .done answer
  let chain ← resumed.pool.settle observer returned
  return ⟨chain,[answer]⟩

def finish (m : Machine) : Option Report := do
  let observer ← m.observer
  let sent ← m.pool.settle 0 returned
  report {m with pool := sent} observer returned

structure Finished (m : Machine) (r : Report) : Prop where
  notified : ∃ observer sent, ∃ t : Machine,
    m.observer = some observer ∧ m.pool.settle 0 returned = some sent ∧
    pop {m with pool := sent} .done returned = some t ∧
    sent.queue = (.done,returned) :: t.pool.queue ∧ sent.table = t.pool.table ∧
    t.pool.settle observer returned = some r.pool
  once : r.calls = [returned]

theorem finished {m r} (h : finish m = some r) : Finished m r := by
  unfold finish at h
  obtain ⟨observer,watch,h⟩ := bind_some_iff.mp h
  obtain ⟨sent,settle,h⟩ := bind_some_iff.mp h
  unfold report at h
  obtain ⟨resumed,resume,h⟩ := bind_some_iff.mp h
  obtain ⟨_,chain,h⟩ := bind_some_iff.mp h
  cases h
  exact ⟨⟨observer,sent,resumed,watch,settle,resume,(popped resume).1,
      (popped resume).2.1.symm,chain⟩,rfl⟩

def allFulfilled (s : Pool) : Nat → Bool
  | 0 => true
  | n+1 => match s.lookup n with
    | some (.settled (.fulfilled _)) => allFulfilled s n
    | _ => false

theorem allFulfilled_iff (s : Pool) (n : Nat) :
    allFulfilled s n = true ↔
      ∀ i, i < n → ∃ v, s.lookup i = some (.settled (.fulfilled v)) := by
  induction n with
  | zero => exact ⟨fun _ i lt => False.elim (Nat.not_lt_zero i lt),fun _ => rfl⟩
  | succ n ih =>
    constructor
    · intro h
      rw [allFulfilled] at h
      cases eq : s.lookup n with
      | none => rw [eq] at h; cases h
      | some p =>
        rw [eq] at h
        cases p with
        | pending => cases h
        | settled answer =>
          cases answer with
          | rejected => cases h
          | fulfilled value =>
            intro i lt
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | before
            · exact ⟨value,eq⟩
            · exact ih.mp h i before
    · intro h
      obtain ⟨_,eq⟩ := h n (Nat.lt_succ_self _)
      rw [allFulfilled,eq]
      exact ih.mpr fun i lt => h i (Nat.lt_succ_of_lt lt)

def Report.clean (r : Report) : Bool :=
  r.pool.queue.isEmpty && r.pool.unhandled.isEmpty && allFulfilled r.pool r.pool.fresh

structure Quiet (r : Report) : Prop where
  jobs : r.pool.queue = []
  unhandled : r.pool.unhandled = []
  settled : ∀ i, i < r.pool.fresh → ∃ v, r.pool.lookup i = some (.settled (.fulfilled v))

theorem quiet {r} (ok : Report.clean r = true) : Quiet r := by
  rw [Report.clean,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨List.isEmpty_iff.mp ok.1.1,List.isEmpty_iff.mp ok.1.2,(allFulfilled_iff _ _).mp ok.2⟩

end JsProof.Test262.DynamicArgument
