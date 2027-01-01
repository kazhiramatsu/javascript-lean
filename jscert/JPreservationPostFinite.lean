import JPreservationPostSchedule

/-!
Every finite derivation yields a schedule, provided each reachable
condition has a test certificate and a true condition has a body effect.
No termination assumption on the loop is needed.
-/
namespace JsProof.JSCert.Typed.Invariant.PostLoop
open Concrete Total Window Control
open Loop (Ready update mode Mode ordinary stop skip targeted skip_iff stop_iff normal_iff Returned Labels Slot)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {n : Nat} {s c l e p v t r out : T}
variable {I : T → T → Prop}

theorem descend (step : Loop.Iteration cfg s c e p t r) (ready : Ready s c l e p v)
    (run : Within cfg (n+1) s c (testAt l e p v) out) :
    finish l t (update v r) r out (Within cfg n t c (testAt l e p (update v r)) out) := by
  obtain ⟨u,test,body⟩ := step.active
  have before := ready.move test.final test.typed test.frame
  obtain ⟨st,cx,x,o,a,b,d,f,child⟩ := guard_at before (test_at ready test run)
  exact step_at before body (Within.adjust child.grow a b d f)

theorem schedule_at (next : Loop.Progress cfg c l e p I)
    (ready : Ready s c l e p v) (inv : I s v) (run : Within cfg n s c (testAt l e p v) out) :
    ∃ m t q, m ≤ n ∧ Loop.Schedule cfg c l e p s v m t q ∧ out = done t q := by
  induction n generalizing s v with
  | zero => exact False.elim run.zero
  | succ n ih =>
    rcases next ready inv with ⟨t,test⟩ | ⟨u,r,step,preserved⟩
    · have schedule := Loop.Schedule.halt (c := c) (l := l) (p := p) (v := v) test
      exact ⟨0,t,_,Nat.zero_le _,schedule,(suffix_iff schedule ready).mp run.erase⟩
    have result := descend step ready run
    unfold finish at result
    cases selected : mode l r with
    | exit =>
      have schedule := Loop.Schedule.finish (v := v) step selected
      exact ⟨1,u,_,Nat.succ_le_succ (Nat.zero_le n),schedule,(suffix_iff schedule ready).mp run.erase⟩
    | propagate =>
      have schedule := Loop.Schedule.escape (v := v) step selected
      exact ⟨1,u,_,Nat.succ_le_succ (Nat.zero_le n),schedule,(suffix_iff schedule ready).mp run.erase⟩
    | again =>
      rw [selected] at result
      obtain ⟨m,t,q,le,schedule,same⟩ := ih (step.next ready) (preserved selected) result
      exact ⟨m+1,t,q,Nat.succ_le_succ le,.more step selected schedule,same⟩

/-- A do-while continuation and a while head have identical derivable
    outputs, including when neither has any finite derivation. -/
theorem tails_iff (next : Loop.Progress cfg c l e p I)
    (ready : Ready s c l e p v) (inv : I s v) :
    Runs cfg s c (testAt l e p v) out ↔ Runs cfg s c (Loop.head l e p v) out := by
  constructor
  · intro run
    obtain ⟨_,tree⟩ := within_iff.mp run
    obtain ⟨_,_,_,_,sched,_⟩ := schedule_at next ready inv tree
    exact (tail_agrees sched ready).mp run
  · intro run
    obtain ⟨_,tree⟩ := within_iff.mp run
    obtain ⟨_,_,_,_,sched,_⟩ := Loop.Progress.schedule_at next ready inv tree
    exact (tail_agrees sched ready).mpr run

theorem finite_iff (next : Loop.Progress cfg c l e p I)
    (ready : Ready s c l e p emptyRV) (first : Effect cfg s c p t r)
    (inv : mode l r = .again → I t (update emptyRV r)) :
    Runs cfg s c (loop l e p) out ↔
      ∃ n u q, Schedule cfg c l e p s emptyRV n u q ∧ out = done u q := by
  rw [start_iff ready]
  constructor
  · intro run
    cases h : mode l r with
    | exit =>
      have sched := Schedule.halt (e := e) (v := emptyRV) first h
      exact ⟨1,t,_,sched,(sched.runs_iff ready).mp run⟩
    | propagate =>
      have sched := Schedule.escape (e := e) (v := emptyRV) first h
      exact ⟨1,t,_,sched,(sched.runs_iff ready).mp run⟩
    | again =>
      have reached := (step_iff ready first).mp run
      unfold finish at reached
      rw [h] at reached
      have after := (ready.move first.final first.typed first.frame).update first.result
      obtain ⟨_,tree⟩ := within_iff.mp reached
      obtain ⟨m,u,q,_,sched,same⟩ := schedule_at next after (inv h) tree
      exact ⟨m+1,u,q,.next first h sched,same⟩
  · rintro ⟨_,_,_,sched,same⟩
    exact (sched.runs_iff ready).mpr same

end JsProof.JSCert.Typed.Invariant.PostLoop
