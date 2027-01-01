import JPreservationBridgeWithSyntax

/-! ES5 preserves the original (possibly empty) result. Continuing
    performs the test in the original context and the updated heap. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.WithScopes
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}
open Posted (Jump)
open Statements (Component Grammar)
open JsProof.Test262.Completions.Flow (evaluation_grows)

variable {n : Nat}

theorem Breakout.effect (b : Breakout) (h : WithStmt.Prepared st.val n)
    (hc : Context st.val cx.val) (bridge : Projects (Execution.Derives cfg)) :
    Effect cfg st.val cx.val b.code (WithStmt.enteredState st.val n)
      (encode ⟨b.jump.kind,b.old⟩) := by
  have inner := b.jump.inside (st := h.post hc) (cx := h.ctx hc) bridge h.entered (h.context hc) b.inner
  have scope := h.compose bridge hc inner
  have front := arm_plan (st := st) (cx := cx) bridge h.state hc b.front
  have exit := front.next (saved b.front _) scope
  rw [Posted.fill_result] at exit
  have tail := arm_plan (st := st) (cx := cx) bridge h.state hc b.tail
  have abrupt : Sequence.Abrupt (encode ⟨b.jump.kind,b.old⟩) := by
    intro normal
    have bad : b.jump.kind = .normal := (is_normal _).mp normal
    cases eq : b.jump <;> rw [eq] at bad <;> contradiction
  exact (exit.skip abrupt tail.each).asBlock.effect

theorem Breakout.loop (b : Breakout) (h : WithStmt.Prepared st.val n)
    (hc : Context st.val cx.val) (bridge : Projects (Execution.Derives cfg)) :
    Effect cfg st.val cx.val (b.term Loop.plain) (WithStmt.enteredState st.val n)
      (result "normal" (slot b.old)) := by
  have body := b.effect h hc bridge
  have init := Branch.literal_test (s := st) (c := cx) bridge h.state hc false
  have ready := Loop.literal_ready init body.source body.statement
  have test := Branch.literal_test (s := h.post hc) (c := cx) bridge h.entered (hc.later body.frame) false
  rw [← Posted.remember b.jump.kind b.old]
  cases eq : b.jump <;> rw [eq] at body
  · exact PostLoop.stopped ready body rfl
  · exact PostLoop.once ready body rfl test

theorem Body.effect (p : Body) (h : WithStmt.Prepared st.val n)
    (hc : Context st.val cx.val) (bridge : Projects (Execution.Derives cfg)) :
    Effect cfg st.val cx.val p.component.code (WithStmt.enteredState st.val n)
      (result "normal" (slot p.component.old)) := by
  cases p with
  | plain a =>
    exact h.compose bridge hc (arm_effect (st := h.post hc) (cx := h.ctx hc)
      bridge h.entered (h.context hc) a)
  | once b => exact b.loop h hc bridge

def post := WithStmt.enteredState F.state_initial_0.val 1

theorem initial : WithStmt.Prepared F.state_initial_0.val 1 := ⟨initial_typed_state,Series.at_start⟩

theorem updated : Allocation post 3 ∧ post ≠ F.state_initial_0.val := by
  have after : Allocation post 3 := initial.recorded.1
  refine ⟨after,?_⟩
  intro eq
  have counter := after.counter
  rw [eq,Series.at_start.counter] at counter
  exact (by decide : 1 ≠ 3) (index_inj.mp counter)

theorem Body.raw (p : Body) (bridge : Projects (Execution.Derives cfg)) :
    Source .t_stat p.component.raw ∧ Has .t_stat p.component.raw := by
  cases p with
  | plain a =>
    have checked := (Body.plain a).effect initial (Global.entry_context false) bridge
    exact ⟨checked.source,checked.statement⟩
  | once b =>
    have checked := b.effect initial (Global.entry_context false) bridge
    have raw := raw_loop false checked.source checked.statement
    exact ⟨PostLoop.source raw,PostLoop.typed raw⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.WithScopes
