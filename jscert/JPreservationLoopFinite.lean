import JPreservationLoopCount

/-!
Completeness of schedules for finite derivations with total iteration
components. The invariant may depend on the store and carried value.
The test can change the store, and the body runs only on its true path.
The premise supplies an iteration, never an answer for the loop itself.

JsPrettyRules.v 280–338 and JsInterpreter.v 2079–2096. The proof of
run_stat_while_correct in JsCorrect.v follows the same control choices.
Here inversion goes from arbitrary derivations back to those choices.
-/
namespace JsProof.JSCert.Typed.Invariant.Loop
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {cfg : Input} {s c l e p v t r out : T} {n : Nat} {I : T → T → Prop}

theorem Iteration.descend (step : Iteration cfg s c e p t r) (ready : Ready s c l e p v)
    (run : Within cfg (n+1) s c (head l e p v) out) :
    followsAt cfg n t c l e p (update v r) r out := by
  obtain ⟨u,test,body⟩ := step.active
  have before := ready.move test.final test.typed test.frame
  have after := before.move body.final body.typed body.frame
  exact pending_at after body.result (guard_at before body (test_at ready test run))

/-- At every reachable head, the test finishes and the selected body finishes.
    Only re-entry must preserve the user's loop invariant. -/
def Progress (cfg : Input) (c l e p : T) (I : T → T → Prop) :=
  ∀ {s v}, Ready s c l e p v → I s v →
    (∃ t, Branch.Test cfg s c e t false) ∨
    ∃ t r, Iteration cfg s c e p t r ∧ (mode l r = .again → I t (update v r))

theorem Progress.schedule_at (next : Progress cfg c l e p I) (ready : Ready s c l e p v)
    (inv : I s v) (run : Within cfg n s c (head l e p v) out) :
    ∃ m t q, m ≤ n ∧ Schedule cfg c l e p s v m t q ∧ out = done t q := by
  induction n generalizing s v with
  | zero => exact False.elim run.zero
  | succ n ih =>
    rcases next ready inv with ⟨t,test⟩ | ⟨u,r,step,preserved⟩
    · have schedule := Schedule.halt (c := c) (l := l) (p := p) (v := v) test
      exact ⟨0,t,_,Nat.zero_le _,schedule,(schedule.runs_iff ready).mp run.erase⟩
    have result := step.descend ready run
    cases selected : mode l r with
    | exit =>
      have schedule := Schedule.finish (v := v) step selected
      exact ⟨1,u,_,Nat.succ_le_succ (Nat.zero_le n),schedule,(schedule.runs_iff ready).mp run.erase⟩
    | propagate =>
      have schedule := Schedule.escape (v := v) step selected
      exact ⟨1,u,_,Nat.succ_le_succ (Nat.zero_le n),schedule,(schedule.runs_iff ready).mp run.erase⟩
    | again =>
      obtain ⟨m,t,q,le,schedule,same⟩ :=
        ih (step.next ready) (preserved selected) (result.again selected)
      exact ⟨m+1,t,q,Nat.succ_le_succ le,.more step selected schedule,same⟩

theorem Progress.finite_iff (next : Progress cfg c l e p I)
    (ready : Ready s c l e p emptyRV) (inv : I s emptyRV) :
    Runs cfg s c (loop l e p) out ↔
      ∃ n t q, Schedule cfg c l e p s emptyRV n t q ∧ out = done t q := by
  rw [start_iff ready]
  constructor
  · intro run
    obtain ⟨_,tree⟩ := within_iff.mp run
    obtain ⟨m,t,q,_,schedule,same⟩ := next.schedule_at ready inv tree
    exact ⟨m,t,q,schedule,same⟩
  · rintro ⟨_,_,_,schedule,same⟩
    exact (schedule.runs_iff ready).mpr same

theorem Progress.effect_of_run (next : Progress cfg c l e p I)
    (ready : Ready s c l e p emptyRV) (inv : I s emptyRV)
    (run : Runs cfg s c (loop l e p) out) :
    ∃ n t q, Schedule cfg c l e p s emptyRV n t q ∧ out = done t q ∧
      Effect cfg s c (loop l e p) t q := by
  obtain ⟨n,t,q,schedule,same⟩ := (next.finite_iff ready inv).mp run
  exact ⟨n,t,q,schedule,same,schedule.effect ready⟩

end JsProof.JSCert.Typed.Invariant.Loop
