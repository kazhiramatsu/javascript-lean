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

private def specialHead : String → Bool
  | "spec_to_boolean" | "spec_expr_get_value_conv"
  | "spec_expr_get_value_conv_1" | "spec_expr_get_value_conv_2"
  | "spec_env_record_create_mutable_binding"
  | "spec_env_record_create_mutable_binding_1"
  | "spec_env_record_create_set_mutable_binding"
  | "spec_env_record_create_set_mutable_binding_1"
  | "spec_env_record_set_mutable_binding"
  | "spec_env_record_set_mutable_binding_1" => true
  | _ => false

/-- The retained binding and conversion transitions have their own specification. -/
private theorem separate {s c o : T} {k : String} {xs : List T}
    (r : route k xs.length = some (k,xs.length,"node")) (bind : specialHead k = true) :
    Agrees s c (op {} k xs) o := by
  intro key args post _ _ _ code
  have old : specialHead key.spelling = false := by cases key <;> rfl
  rw [(unwrap r code).1,old] at bind
  contradiction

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
  | red_spec_env_record_create_mutable_binding v0 v1 v2 v3 v4 v5 v6 v7 _ _ =>
    exact separate (k := "spec_env_record_create_mutable_binding")
      (xs := [v2.val, v3.val, v4.val]) r695 rfl
  | red_spec_env_record_create_mutable_binding_1_decl_indom v0 v1 v2 v3 v4 v5 v6 _ _ =>
    exact separate (k := "spec_env_record_create_mutable_binding_1")
      (xs := [v2.val, v3.val, v4.val, (F.env_record_decl_1 v5).val]) r696 rfl
  | red_spec_env_record_create_mutable_binding_1_object v0 v1 v2 v3 v4 v5 v6 v7 v8 =>
    exact separate (k := "spec_env_record_create_mutable_binding_1")
      (xs := [v3.val, v4.val, v5.val, (F.env_record_object_2 v6 v7).val]) r696 rfl
  | red_spec_env_record_set_mutable_binding v0 v1 v2 v3 v4 v5 v6 v7 _ =>
    exact separate (k := "spec_env_record_set_mutable_binding")
      (xs := [v2.val, v3.val, v4.val, v5.val]) r711 rfl
  | red_spec_env_record_set_mutable_binding_1_decl_mutable v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _ _ =>
    exact separate (k := "spec_env_record_set_mutable_binding_1")
      (xs := [v4.val, v5.val, v6.val, v7.val, (F.env_record_decl_1 v8).val]) r712 rfl
  | red_spec_env_record_set_mutable_binding_1_decl_non_mutable v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _ _ =>
    exact separate (k := "spec_env_record_set_mutable_binding_1")
      (xs := [v4.val, v5.val, v6.val, v7.val, (F.env_record_decl_1 v8).val]) r712 rfl
  | red_spec_env_record_set_mutable_binding_1_object v0 v1 v2 v3 v4 v5 v6 v7 v8 =>
    exact separate (k := "spec_env_record_set_mutable_binding_1")
      (xs := [v2.val, v3.val, v4.val, v5.val, (F.env_record_object_2 v6 v7).val]) r712 rfl
  | red_spec_env_record_create_set_mutable_binding v0 v1 v2 v3 v4 v5 v6 v7 v8 =>
    exact separate (k := "spec_env_record_create_set_mutable_binding")
      (xs := [v2.val, v3.val, v4.val, v5.val, v6.val]) r699 rfl
  | red_spec_env_record_create_set_mutable_binding_1 v0 v1 v2 v3 v4 v5 v6 v7 =>
    exact separate (k := "spec_env_record_create_set_mutable_binding_1")
      (xs := [(F.out_void_1 v0).val, v3.val, v4.val, v5.val, v6.val]) r700 rfl
  | red_spec_to_boolean _ _ x _ _ =>
    exact separate (k := "spec_to_boolean") (xs := [x.val]) r864 rfl
  | red_spec_expr_get_value_conv _ _ e f _ _ =>
    exact separate (k := "spec_expr_get_value_conv") (xs := [f.val,e.val]) r726 rfl
  | red_spec_expr_get_value_conv_1 _ t _ f x _ _ =>
    exact separate (k := "spec_expr_get_value_conv_1") (xs := [f.val,(F.ret_2 t x).val]) r727 rfl
  | red_spec_expr_get_value_conv_2 _ t _ x =>
    exact separate (k := "spec_expr_get_value_conv_2") (xs := [(F.out_ter_2 t x).val]) r728 rfl

theorem Trace.agrees {j} (h : Trace j) : Claim j := by
  induction h with
  | infer step _ ih => exact step.agrees ih


end JsProof.JSCert.Typed.Invariant.Window
