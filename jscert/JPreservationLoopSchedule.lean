import JPreservationLoopBody

/-!
Finite iteration certificates. Every step inspects the test in its
current store and, when true, evaluates the body in the delivered store.
No fuel is supplied to the actual execution judgment.
-/
namespace JsProof.JSCert.Typed.Invariant.Loop
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

structure Iteration (cfg : Input) (s c e p u r : T) : Prop where
  active : ∃ t, Branch.Test cfg s c e t true ∧ Effect cfg t c p u r

/-- The index counts actual executions of the body, excluding a final
    false test. An initial false test need not supply a body derivation. -/
inductive Schedule (cfg : Input) (c l e p : T) : T → T → Nat → T → T → Prop where
  | halt {s v t} : Branch.Test cfg s c e t false →
      Schedule cfg c l e p s v 0 t (result "normal" v)
  | finish {s v u r} : Iteration cfg s c e p u r → mode l r = .exit →
      Schedule cfg c l e p s v 1 u (result "normal" (update v r))
  | escape {s v u r} : Iteration cfg s c e p u r → mode l r = .propagate →
      Schedule cfg c l e p s v 1 u r
  | more {s v u r n t q} : Iteration cfg s c e p u r → mode l r = .again →
      Schedule cfg c l e p u (update v r) n t q →
      Schedule cfg c l e p s v (n+1) t q

variable {cfg : Input} {s c l e p v t r out : T}
variable {u q : T} {n : Nat}

theorem Iteration.result (step : Iteration cfg s c e p u r) : Result u r := by
  obtain ⟨_,_,body⟩ := step.active
  exact body.result

theorem Iteration.frame (step : Iteration cfg s c e p u r) : Later s u := by
  obtain ⟨_,test,body⟩ := step.active
  exact test.frame.trans body.frame

theorem Iteration.next (step : Iteration cfg s c e p u r) (ready : Ready s c l e p v) :
    Ready u c l e p (update v r) := by
  obtain ⟨_,_,body⟩ := step.active
  exact (ready.move body.final body.typed step.frame).update body.result

theorem Iteration.runs_iff (step : Iteration cfg s c e p u r) (ready : Ready s c l e p v) :
    Runs cfg s c (head l e p v) out ↔ follows cfg u c l e p (update v r) r out := by
  obtain ⟨t,test,body⟩ := step.active
  have before := ready.move test.final test.typed test.frame
  have after := before.move body.final body.typed body.frame
  rw [test_iff ready test,guard_true ready.typed before body,pending_iff before.typed after body.result]

theorem Schedule.closed (h : Schedule cfg c l e p s v n t q) (ready : Ready s c l e p v) :
    StateOK t ∧ Has .t_state t ∧ Later s t ∧ Result t q := by
  induction h with
  | halt test => exact ⟨test.final,test.typed,test.frame,.normal (ready.saved.later test.frame)⟩
  | finish step _ =>
    have next := step.next ready
    exact ⟨next.state,next.typed,step.frame,.normal next.saved⟩
  | escape step _ =>
    have next := step.next ready
    exact ⟨next.state,next.typed,step.frame,step.result⟩
  | more step _ _ ih =>
    obtain ⟨final,typed,frame,result⟩ := ih (step.next ready)
    exact ⟨final,typed,step.frame.trans frame,result⟩

theorem Schedule.runs_iff (h : Schedule cfg c l e p s v n t q) (ready : Ready s c l e p v) :
    Runs cfg s c (head l e p v) out ↔ out = done t q := by
  induction h with
  | halt test =>
    rw [test_iff ready test,guard_false ready.typed (ready.move test.final test.typed test.frame)]
    rfl
  | finish step selected | escape step selected =>
    rw [step.runs_iff ready]
    unfold follows
    rw [selected] <;> rfl
  | more step selected _ ih =>
    rw [step.runs_iff ready]
    unfold follows
    rw [selected]
    exact ih (step.next ready)

theorem start_iff (ready : Ready s c l e p emptyRV) :
    Runs cfg s c (loop l e p) out ↔ Runs cfg s c (head l e p emptyRV) out := by
  constructor
  · rintro ⟨st,cx,x,o,entry,env,code,rfl,d⟩
    unfold loop at code
    rcases reveal d code (by decide) with b | rule
    · exact False.elim (b.invalid (by rw [code]; rfl))
    change Clause cfg .stat_while st cx x o at rule
    cases rule with
    | red_stat_while _ _ labs expr body _ child =>
      change op {} "stat_while" [labs.val,expr.val,body.val] = _ at code
      obtain ⟨a,b,d⟩ := triple (unwrap r974 code).2
      refine Runs.adjust child entry env ?_ rfl
      change op {} "stat_while_1" [labs.val,expr.val,body.val,emptyRV] = _
      rw [a,b,d]
      exact ready.head
  · intro run
    obtain ⟨o,eq,d⟩ := ready.take ready.head run
    have code : (F.stat_while_3 ready.labs ready.x ready.stmt).val = loop l e p :=
      node_eq (k := "stat_while") r974 (three_ok ready.labels.clean ready.expression.clean ready.body.clean)
    exact Runs.adjust (.red_stat_while ready.st ready.cx ready.labs ready.x ready.stmt o d) rfl rfl code eq

theorem Schedule.effect (h : Schedule cfg c l e p s emptyRV n t q)
    (ready : Ready s c l e p emptyRV) : Effect cfg s c (loop l e p) t q := by
  obtain ⟨final,typed,frame,result⟩ := h.closed ready
  have exact (o : T) : Runs cfg s c (loop l e p) o ↔ o = done t q :=
    (start_iff ready).trans (h.runs_iff ready)
  exact ⟨ready.state,ready.context,ready.source,ready.toProgram.typed,
    final,typed,frame,result,(exact _).mpr rfl,fun run => (exact _).mp run⟩

end JsProof.JSCert.Typed.Invariant.Loop
