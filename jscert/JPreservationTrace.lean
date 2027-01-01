import JPreservationStatements

/-!
The induction is over the actual recursive premises, with no assumption
about intermediate answers. Dispatch supplies the two projections from
the independently defined derivation relations.
-/
namespace JsProof.JSCert.Typed.Invariant.Window
open Concrete Total
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

private theorem first {x xs} (ih : ∀ j ∈ x :: xs, Claim j) : Claim x :=
  ih _ (.head _)

private theorem second {x y xs} (ih : ∀ j ∈ x :: y :: xs, Claim j) : Claim y :=
  ih _ (.tail _ (.head _))

theorem Action.agrees {j xs} (h : Action j xs) (ih : ∀ a ∈ xs, Claim a) : Claim j := by
  cases h with
  | other skip => exact Window.other skip
  | red_prog_abort _ _ p o extracted guard _ =>
    exact aborted (e := p.val) (v := o.val) r376 rfl (congrArg Subtype.val extracted) guard
  | red_prog_nil => exact nil_action
  | red_prog_cons => exact cons_action
  | red_stat_abort _ _ st o extracted guard _ =>
    exact aborted (e := st.val) (v := o.val) r378 rfl (congrArg Subtype.val extracted) guard
  | red_stat_expr => exact eval_action (first ih) (second ih)
  | red_stat_expr_1 => exact evaluated_action
  | red_stat_continue => exact continue_action
  | red_stat_break => exact break_action
  | red_stat_return_none => exact no_return_action
  | red_stat_return_some => exact return_expr_action (first ih) (second ih)
  | red_stat_return_1 => exact return_value_action
  | red_stat_throw => exact throw_expr_action (first ih) (second ih)
  | red_stat_throw_1 => exact throw_value_action
  | red_stat_try_5_finally_result => exact cleanup_action
  | red_stat_debugger => exact debugger_action
  | red_expr_abort _ _ e o extracted guard _ =>
    exact aborted (e := e.val) (v := o.val) r375 rfl (congrArg Subtype.val extracted) guard
  | red_expr_this _ _ _ eq => exact receiver_action (congrArg Subtype.val eq)
  | red_expr_literal _ _ _ _ eq => exact literal_action (congrArg Subtype.val eq)
  | red_spec_returns => exact resume_action
  | red_spec_abort _ _ _ e o extracted guard _ =>
    exact aborted (e := e.val) (v := o.val) r377 rfl (congrArg Subtype.val extracted) guard
  | red_spec_ref_get_value_value => exact get_value_action
  | red_spec_ref_get_value_ref_a _ _ _ _ test => exact no_unresolvable_action test
  | red_spec_ref_get_value_ref_b_has_primitive_base _ _ _ _ _ _ test _ _ =>
    exact no_property_action test
  | red_spec_ref_get_value_ref_b_has_not_primitive_base _ _ _ _ _ _ test _ _ =>
    exact no_property_action test
  | red_spec_ref_get_value_ref_c _ _ _ _ _ _ eq =>
    exact no_environment_action (congrArg Subtype.val eq)
  | red_spec_expr_get_value => exact read_action (first ih) (second ih)
  | red_spec_expr_get_value_1 => exact read_result_action (first ih)

theorem Trace.agrees {j} (h : Trace j) : Claim j := by
  induction h with
  | infer step _ ih => exact step.agrees ih


end JsProof.JSCert.Typed.Invariant.Window
