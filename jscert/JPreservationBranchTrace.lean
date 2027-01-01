import JPreservationBranchAction

/-!
The traced premises include abort propagation, all alternatives of the
specification family and every retained internal expression rule.
-/
namespace JsProof.JSCert.Typed.Invariant.Branch
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

private theorem first {x xs} (ih : ∀ j ∈ x :: xs, Checked j) : Checked x :=
  ih _ (.head _)

private theorem second {x y xs} (ih : ∀ j ∈ x :: y :: xs, Checked j) : Checked y :=
  ih _ (.tail _ (.head _))

private theorem skipped {s c e o : T} (skip : watch e.tag = false) : Check s c e o := by
  intro i _ _ _ _ _ code
  rw [code] at skip
  exact False.elim (Bool.noConfusion (skip.symm.trans i.watched))

private theorem expr {s c e o xs} (step : Action (.expr s c e o) xs) :
    Check s.val c.val e.val o.val := by
  cases step with
  | other skip => exact skipped skip
  | red_expr_abort _ _ _ _ extract guard _ =>
    exact aborted (e := e.val) (v := o.val) r375 rfl (congrArg Subtype.val extract) guard
  | red_spec_to_boolean _ _ _ _ guard => exact base_action (congrArg Subtype.val guard)
  | red_expr_this => exact outside (tag := "expr_this") (xs := []) r277 rfl
  | red_expr_literal _ _ l _ _ => exact outside (tag := "expr_literal") (xs := [l.val]) r256 rfl
  | red_spec_returns => exact outside (tag := "spec_returns") (xs := [o.val]) r856 rfl
  | red_spec_env_record_create_mutable_binding v0 v1 v2 v3 v4 v5 v6 v7 _ _ =>
    exact outside (tag := "spec_env_record_create_mutable_binding")
      (xs := [v2.val, v3.val, v4.val]) r695 rfl
  | red_spec_env_record_create_mutable_binding_1_decl_indom v0 v1 v2 v3 v4 v5 v6 _ _ =>
    exact outside (tag := "spec_env_record_create_mutable_binding_1")
      (xs := [v2.val, v3.val, v4.val, (F.env_record_decl_1 v5).val]) r696 rfl
  | red_spec_env_record_create_mutable_binding_1_object v0 v1 v2 v3 v4 v5 v6 v7 v8 =>
    exact outside (tag := "spec_env_record_create_mutable_binding_1")
      (xs := [v3.val, v4.val, v5.val, (F.env_record_object_2 v6 v7).val]) r696 rfl
  | red_spec_env_record_set_mutable_binding v0 v1 v2 v3 v4 v5 v6 v7 _ =>
    exact outside (tag := "spec_env_record_set_mutable_binding")
      (xs := [v2.val, v3.val, v4.val, v5.val]) r711 rfl
  | red_spec_env_record_set_mutable_binding_1_decl_mutable v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _ _ =>
    exact outside (tag := "spec_env_record_set_mutable_binding_1")
      (xs := [v4.val, v5.val, v6.val, v7.val, (F.env_record_decl_1 v8).val]) r712 rfl
  | red_spec_env_record_set_mutable_binding_1_decl_non_mutable v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _ _ =>
    exact outside (tag := "spec_env_record_set_mutable_binding_1")
      (xs := [v4.val, v5.val, v6.val, v7.val, (F.env_record_decl_1 v8).val]) r712 rfl
  | red_spec_env_record_set_mutable_binding_1_object v0 v1 v2 v3 v4 v5 v6 v7 v8 =>
    exact outside (tag := "spec_env_record_set_mutable_binding_1")
      (xs := [v2.val, v3.val, v4.val, v5.val, (F.env_record_object_2 v6 v7).val]) r712 rfl
  | red_spec_env_record_create_set_mutable_binding v0 v1 v2 v3 v4 v5 v6 v7 v8 =>
    exact outside (tag := "spec_env_record_create_set_mutable_binding")
      (xs := [v2.val, v3.val, v4.val, v5.val, v6.val]) r699 rfl
  | red_spec_env_record_create_set_mutable_binding_1 v0 v1 v2 v3 v4 v5 v6 v7 =>
    exact outside (tag := "spec_env_record_create_set_mutable_binding_1")
      (xs := [(F.out_void_1 v0).val, v3.val, v4.val, v5.val, v6.val]) r700 rfl

private theorem spec {α s c e o xs} (step : Action (@Judgment.spec α s c e o) xs)
    (proof : ∀ a ∈ xs, Trace a) (ih : ∀ a ∈ xs, Checked a) :
    Check s.val c.val e.val o.val := by
  cases step with
  | other skip => exact skipped skip
  | red_spec_abort _ _ _ _ v extract guard _ =>
    exact aborted (e := e.val) (v := v.val) r377 rfl (congrArg Subtype.val extract) guard
  | red_spec_expr_get_value_conv => exact query_action (proof _ (.head _)).agrees (second ih)
  | red_spec_expr_get_value_conv_1 => exact convert_action (first ih) (second ih)
  | red_spec_expr_get_value_conv_2 => exact finish_action
  | red_spec_ref_get_value_value _ _ x =>
    exact outside (tag := "spec_get_value") (xs := [(F.resvalue_value_1 x).val]) r762 rfl
  | red_spec_ref_get_value_ref_a _ _ x _ _
  | red_spec_ref_get_value_ref_b_has_primitive_base _ _ _ x _ _ _ _ _
  | red_spec_ref_get_value_ref_b_has_not_primitive_base _ _ _ x _ _ _ _ _
  | red_spec_ref_get_value_ref_c _ _ _ x _ _ _ =>
    exact outside (tag := "spec_get_value") (xs := [(F.resvalue_ref_1 x).val]) r762 rfl
  | red_spec_expr_get_value _ _ x _ _ =>
    exact outside (tag := "spec_expr_get_value") (xs := [x.val]) r724 rfl
  | red_spec_expr_get_value_1 _ t _ x _ =>
    exact outside (tag := "spec_expr_get_value_1") (xs := [(F.out_ter_2 t x).val]) r725 rfl

theorem verified {j} (h : Trace j) : Checked j := by
  induction h with
  | @infer g _ step proof ih =>
    cases g with
    | expr => exact expr step
    | spec => exact spec step proof ih
    | _ => exact True.intro

theorem forced {s : St} {c : Ctx} {p : E (.request .t_value)} {v : E (.reply .t_value)}
    {e x : T} (atom : Atom c.val e x) (safe : UniqueRaw x) (hs : StateOK s.val)
    (hc : Context s.val c.val) (h : Trace (.spec s c p v)) (code : p.val = request e) :
    v.val = answer s.val (flag (truth x)) := by
  have test : Check s.val c.val p.val v.val := verified h
  exact test hs hc (.atom atom safe) code

end JsProof.JSCert.Typed.Invariant.Branch
