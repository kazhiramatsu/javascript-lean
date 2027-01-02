import JSourceForFlowMachine
import JSourceForSpinDeterministic

/-! Reconstruct the exact statement node for each accepted body and show its effect. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels emptyLabel)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}

def ParsedFor.block (jump : Bool) : E .t_stat :=
  F.stat_block_1 (if jump then F.sym47 (F.stat_continue_1 emptyLabel) F.nil_0 else F.nil_0)

def ParsedFor.guard := F.Some_1 (Branch.literal true)

def ParsedFor.statement (jump : Bool) :=
  F.stat_for_5 labels F.None_0 ParsedFor.guard F.None_0 (ParsedFor.block jump)

def ParsedFor.lower (m : Flow.Module) :=
  (ParsedFor.recognize m).map ParsedFor.statement

theorem ParsedFor.block_eq (jump : Bool) : (ParsedFor.block jump).val = Loop.bodyOf jump := by
  cases jump with
  | false => exact Sequence.block_code Sequence.nil_list .nil
  | true =>
    have code : (F.stat_continue_1 emptyLabel).val = Loop.againStmt :=
      node_eq r908 (single_ok (Typed.Invariant.Source.clean .emptyLabel))
    have src : Typed.Invariant.Source .t_stat Loop.againStmt :=
      .node rfl (.group28 .stat_continue_1) r908 (.args .emptyLabel .noArgs)
    have items : (F.sym47 (F.stat_continue_1 emptyLabel) F.nil_0).val = ls [Loop.againStmt] := by
      change op {} "::" [(F.stat_continue_1 emptyLabel).val,(F.nil_0 (a:=.t_stat)).val] = _
      rw [code]
      exact Sequence.singleton_list src.clean
    exact Sequence.block_code items (.cons src .nil)

theorem ParsedFor.body_effect (cfg : Input) (state : StateOK st.val)
    (context : Typed.Invariant.Context st.val cx.val) (jump : Bool) :
    Effect cfg st.val cx.val (ParsedFor.block jump).val st.val
      (Concrete.result (if jump then "continue" else "normal")) := by
  rw [ParsedFor.block_eq]
  cases jump with
  | false => exact (Sequence.Block.empty cfg st cx state context).effect
  | true =>
    exact (Sequence.singleton_block (Loop.continue_statement (st:=st) (cx:=cx)
      (execution_projects cfg) state context)).effect

theorem ParsedFor.source_term (jump : Bool) :
    Typed.Invariant.Source .t_stat (ParsedFor.statement jump).val := by
  have h := ParsedFor.body_effect {} initial_typed_state
    (initial_typed_context (b:=Branch.bit true) (v:=true) rfl) jump
  have read := Branch.literal_test (s:=F.state_initial_0)
    (c:=F.execution_ctx_initial_1 (Branch.bit true)) (execution_projects {})
    initial_typed_state (initial_typed_context (v:=true) rfl) true
  have src : Typed.Invariant.Source (.opt .t_expr) ParsedFor.guard.val := by
    rw [ParsedFor.guard,ForLoop.some_value read.source.clean]
    exact .some read.source
  exact Spin.loop_source (labs:=labels) (p:=ParsedFor.block jump) Loop.plain_source
    src (ForLoop.no_init.symm ▸ .none) h.source

theorem ParsedFor.iteration (cfg : Input) (state : StateOK st.val)
    (context : Typed.Invariant.Context st.val cx.val) (jump : Bool) :
    Spin.Turn cfg cx labels ParsedFor.guard F.None_0 (ParsedFor.block jump)
      st F.resvalue_empty_0 st F.resvalue_empty_0 := by
  have read := Branch.literal_test (s:=st) (c:=cx) (execution_projects cfg) state context true
  exact Spin.effect (labs:=labels) (p:=ParsedFor.block jump) Loop.plain_source.clean
    Spin.empty_clean Spin.empty_clean (.holds read)
    (ParsedFor.body_effect cfg state context jump)
    (by cases jump <;> rfl) (by cases jump; exact .inl rfl; exact .inr rfl) .omitted

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ParsedFor.block_eq
#print axioms JsProof.JSCert.Source.ParsedFor.body_effect
#print axioms JsProof.JSCert.Source.ParsedFor.source_term
#print axioms JsProof.JSCert.Source.ParsedFor.iteration
