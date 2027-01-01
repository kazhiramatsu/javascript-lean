import JPreservationPostTest

/-!
Once the first body has reached the condition, a while schedule
is also an exact do-while continuation. This is an equality between
sets of derivable results and includes all terminating abrupt exits.
-/
namespace JsProof.JSCert.Typed.Invariant.PostLoop
open Concrete Total Window Control
open Loop (Ready update mode Mode ordinary stop skip targeted skip_iff stop_iff normal_iff Returned Labels Slot)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {n : Nat} {s c l e p v t r out : T}
variable {u q a w : T} {m : Nat}

theorem iteration_iff (step : Loop.Iteration cfg s c e p u r) (ready : Ready s c l e p v) :
    Runs cfg s c (testAt l e p v) out ↔
    finish l u (update v r) r out (Runs cfg u c (testAt l e p (update v r)) out) := by
  obtain ⟨t,test,body⟩ := step.active
  have before := ready.move test.final test.typed test.frame
  rw [test_iff ready test,guard_true ready.typed before,step_iff before body]

theorem suffix_iff (h : Loop.Schedule cfg c l e p s v n t q) (ready : Ready s c l e p v) :
    Runs cfg s c (testAt l e p v) out ↔ out = done t q := by
  induction h with
  | halt test =>
    rw [test_iff ready test,guard_false ready.typed (ready.move test.final test.typed test.frame)]
    rfl
  | finish step selected | escape step selected =>
    rw [iteration_iff step ready]
    unfold finish
    rw [selected] <;> rfl
  | more step selected _ ih =>
    rw [iteration_iff step ready]
    unfold finish
    rw [selected]
    exact ih (step.next ready)

theorem tail_agrees (h : Loop.Schedule cfg c l e p s v n t q) (ready : Ready s c l e p v) :
    Runs cfg s c (testAt l e p v) out ↔ Runs cfg s c (Loop.head l e p v) out :=
  (suffix_iff h ready).trans (h.runs_iff ready).symm

/-- Count the unconditional body in addition to the while suffix. -/
inductive Schedule (cfg : Input) (c l e p : T) : T → T → Nat → T → T → Prop where
  | halt {s v u r : T} : Effect cfg s c p u r → mode l r = .exit →
      Schedule cfg c l e p s v 1 u (result "normal" (update v r))
  | escape {s v u r : T} : Effect cfg s c p u r → mode l r = .propagate →
      Schedule cfg c l e p s v 1 u r
  | next {s v u r : T} {n : Nat} {t q : T} : Effect cfg s c p u r → mode l r = .again →
      Loop.Schedule cfg c l e p u (update v r) n t q →
      Schedule cfg c l e p s v (n+1) t q

theorem Schedule.positive (h : Schedule cfg c l e p s v n t q) : 0 < n := by
  cases h <;> exact Nat.zero_lt_succ _

theorem Schedule.closed (h : Schedule cfg c l e p s v n t q) (ready : Ready s c l e p v) :
    StateOK t ∧ Has .t_state t ∧ Later s t ∧ Result t q := by
  cases h with
  | halt eff _ =>
    have after := (ready.move eff.final eff.typed eff.frame).update eff.result
    exact ⟨eff.final,eff.typed,eff.frame,.normal after.saved⟩
  | escape eff _ => exact ⟨eff.final,eff.typed,eff.frame,eff.result⟩
  | next eff _ sched =>
    have after := (ready.move eff.final eff.typed eff.frame).update eff.result
    obtain ⟨final,typed,frame,result⟩ := sched.closed after
    exact ⟨final,typed,eff.frame.trans frame,result⟩

theorem Schedule.runs_iff (h : Schedule cfg c l e p s v n t q) (ready : Ready s c l e p v) :
    Runs cfg s c (beginAt l e p v) out ↔ out = done t q := by
  cases h with
  | halt eff selected | escape eff selected =>
    rw [step_iff ready eff]
    unfold finish
    rw [selected] <;> rfl
  | next eff selected sched =>
    rw [step_iff ready eff]
    unfold finish
    rw [selected]
    exact suffix_iff sched ((ready.move eff.final eff.typed eff.frame).update eff.result)

theorem Schedule.effect (h : Schedule cfg c l e p s emptyRV n t q)
    (ready : Ready s c l e p emptyRV) : Effect cfg s c (loop l e p) t q := by
  obtain ⟨final,typedPost,frame,result⟩ := h.closed ready
  have exact (o : T) : Runs cfg s c (loop l e p) o ↔ o = done t q :=
    (start_iff ready).trans (h.runs_iff ready)
  exact ⟨ready.state,ready.context,source ready.toProgram,typed ready.toProgram,
    final,typedPost,frame,result,(exact _).mpr rfl,fun run => (exact _).mp run⟩

theorem Schedule.count_unique (h : Schedule cfg c l e p s v n t q)
    (other : Schedule cfg c l e p s v m w a) : n = m := by
  cases h with
  | halt eff selected | escape eff selected =>
    cases other with
    | halt | escape => rfl
    | next body again _ =>
      obtain ⟨rfl,rfl⟩ := pair_args (T.node.inj (body.force eff.witness)).2
      cases selected.symm.trans again
  | next eff repeatMode sched =>
    cases other with
    | halt body selected | escape body selected =>
      obtain ⟨rfl,rfl⟩ := pair_args (T.node.inj (body.force eff.witness)).2
      cases repeatMode.symm.trans selected
    | next body _ tail =>
      obtain ⟨rfl,rfl⟩ := pair_args (T.node.inj (body.force eff.witness)).2
      exact congrArg Nat.succ (sched.count_unique tail)

theorem Schedule.unique (h : Schedule cfg c l e p s v n t q)
    (other : Schedule cfg c l e p s v m w a) (ready : Ready s c l e p v) :
    n = m ∧ t = w ∧ q = a := by
  have actual : Runs cfg s c (beginAt l e p v) (done t q) := (h.runs_iff ready).mpr rfl
  exact ⟨h.count_unique other,pair_args (T.node.inj ((other.runs_iff ready).mp actual)).2⟩

end JsProof.JSCert.Typed.Invariant.PostLoop
