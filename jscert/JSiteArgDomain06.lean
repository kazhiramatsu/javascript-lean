import JSiteArgDomain

namespace JsProof.JSCert.Typed.Total.Site.Arguments
open Concrete Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem domain_0901 (v1 : E .t_state) (v3 : E .t_value) : Safe (@F.spec_expr_get_value_conv_2_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_expr_get_value_conv_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] h.2)))), (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_expr_get_value_conv_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] h.2)))))))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.spec_expr_get_value_conv_2_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))) (@total_spec_expr_get_value_conv_2_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 av3).2).2).2).2

theorem domain_0902 (v2 : E (.seq .t_expr)) : Safe (@F.spec_list_expr_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_list_expr" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_list_expr_1 v2) (@total_spec_list_expr_1 v2 av2).2

theorem domain_0903 (v2 : E (.seq .t_value)) : Safe (@F.spec_list_expr_1_2 v2 (@F.nil_0 .t_expr)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_list_expr_1" [v2.val,(@F.nil_0 .t_expr).val] h.2))
  · rintro av2
    exact safe (@F.spec_list_expr_1_2 v2 (@F.nil_0 .t_expr)) (@total_spec_list_expr_1_2 v2 (@F.nil_0 .t_expr) av2 (@total_nil_0 .t_expr).2).2

theorem domain_0904 (v2 : E (.seq .t_value)) (v3 : E (.seq .t_expr)) (v4 : E .t_expr) : Safe (@F.spec_list_expr_1_2 v2 (@F.sym47 .t_expr v4 v3)) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "spec_list_expr_1" [v2.val,(@F.sym47 .t_expr v4 v3).val] h.2)), (first (rest (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_list_expr_1" [v2.val,(@F.sym47 .t_expr v4 v3).val] h.2)))))), (first (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_list_expr_1" [v2.val,(@F.sym47 .t_expr v4 v3).val] h.2)))))⟩
  · rintro ⟨av2, av3, av4⟩
    exact safe (@F.spec_list_expr_1_2 v2 (@F.sym47 .t_expr v4 v3)) (@total_spec_list_expr_1_2 v2 (@F.sym47 .t_expr v4 v3) av2 (@total_sym47 .t_expr v4 v3 av4 av3).2).2

theorem domain_0905 (v1 : E .t_state) (v3 : E .t_value) (v4 : E (.seq .t_value)) (v5 : E (.seq .t_expr)) : Safe (@F.spec_list_expr_2_3 v4 (@F.ret_2 .t_value v1 v3) v5) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v3.val] (first (rest (inputs "spec_list_expr_2" [v4.val,(@F.ret_2 .t_value v1 v3).val,v5.val] h.2))))), (first (rest (inputs "ret" [v1.val,v3.val] (first (rest (inputs "spec_list_expr_2" [v4.val,(@F.ret_2 .t_value v1 v3).val,v5.val] h.2)))))), (first (inputs "spec_list_expr_2" [v4.val,(@F.ret_2 .t_value v1 v3).val,v5.val] h.2)), (first (rest (rest (inputs "spec_list_expr_2" [v4.val,(@F.ret_2 .t_value v1 v3).val,v5.val] h.2))))⟩
  · rintro ⟨av1, av3, av4, av5⟩
    exact safe (@F.spec_list_expr_2_3 v4 (@F.ret_2 .t_value v1 v3) v5) (@total_spec_list_expr_2_3 v4 (@F.ret_2 .t_value v1 v3) v5 av4 (@total_ret_2 .t_value v1 v3 av1 av3).2 av5).2

theorem domain_0906 (v2 : E .t_value) : Safe (@F.spec_to_descriptor_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_to_descriptor" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_to_descriptor_1 v2) (@total_spec_to_descriptor_1 v2 av2).2

theorem domain_0907 (v3 : E .t_object_loc) (v4 : E .t_descriptor) : Safe (@F.spec_to_descriptor_1a_2 v3 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_to_descriptor_1a" [v3.val,v4.val] h.2)))
  · rintro av4
    exact safe (@F.spec_to_descriptor_1a_2 v3 v4) (@total_spec_to_descriptor_1a_2 v3 v4 (Witness.total v3 rfl) av4).2

theorem domain_0908 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_descriptor) : Safe (@F.spec_to_descriptor_1b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] h.2)))), (first (rest (rest (inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_to_descriptor_1b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4) (@total_spec_to_descriptor_1b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2 (Witness.total v3 rfl) av4).2

theorem domain_0909 (v1 : E .t_state) (v4 : E .t_object_loc) (v5 : E .t_descriptor) : Safe (@F.spec_to_descriptor_1b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5) ↔ v1.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] h.2)))), (first (rest (rest (inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av1, av5⟩
    exact safe (@F.spec_to_descriptor_1b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5) (@total_spec_to_descriptor_1b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2 (Witness.total v4 rfl) av5).2

theorem domain_0910 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (v6 : E .t_descriptor) : Safe (@F.spec_to_descriptor_1c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v6) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_1c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] h.2)))), (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_1c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] h.2))))))))), (first (rest (rest (inputs "spec_to_descriptor_1c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] h.2))))⟩
  · rintro ⟨av1, av4, av6⟩
    exact safe (@F.spec_to_descriptor_1c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v6) (@total_spec_to_descriptor_1c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v6 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v4) (@total_resvalue_value_1 v4 av4).2).2).2 (Witness.total v3 rfl) av6).2

theorem domain_0911 (v3 : E .t_object_loc) (v4 : E .t_descriptor) : Safe (@F.spec_to_descriptor_2a_2 v3 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_to_descriptor_2a" [v3.val,v4.val] h.2)))
  · rintro av4
    exact safe (@F.spec_to_descriptor_2a_2 v3 v4) (@total_spec_to_descriptor_2a_2 v3 v4 (Witness.total v3 rfl) av4).2

theorem domain_0912 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_descriptor) : Safe (@F.spec_to_descriptor_2b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] h.2)))), (first (rest (rest (inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_to_descriptor_2b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4) (@total_spec_to_descriptor_2b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2 (Witness.total v3 rfl) av4).2

theorem domain_0913 (v1 : E .t_state) (v4 : E .t_object_loc) (v5 : E .t_descriptor) : Safe (@F.spec_to_descriptor_2b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5) ↔ v1.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] h.2)))), (first (rest (rest (inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av1, av5⟩
    exact safe (@F.spec_to_descriptor_2b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5) (@total_spec_to_descriptor_2b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2 (Witness.total v4 rfl) av5).2

theorem domain_0914 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (v6 : E .t_descriptor) : Safe (@F.spec_to_descriptor_2c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v6) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_2c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] h.2)))), (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_2c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] h.2))))))))), (first (rest (rest (inputs "spec_to_descriptor_2c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] h.2))))⟩
  · rintro ⟨av1, av4, av6⟩
    exact safe (@F.spec_to_descriptor_2c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v6) (@total_spec_to_descriptor_2c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v6 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v4) (@total_resvalue_value_1 v4 av4).2).2).2 (Witness.total v3 rfl) av6).2

theorem domain_0915 (v3 : E .t_object_loc) (v4 : E .t_descriptor) : Safe (@F.spec_to_descriptor_3a_2 v3 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_to_descriptor_3a" [v3.val,v4.val] h.2)))
  · rintro av4
    exact safe (@F.spec_to_descriptor_3a_2 v3 v4) (@total_spec_to_descriptor_3a_2 v3 v4 (Witness.total v3 rfl) av4).2

theorem domain_0916 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_descriptor) : Safe (@F.spec_to_descriptor_3b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] h.2)))), (first (rest (rest (inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_to_descriptor_3b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4) (@total_spec_to_descriptor_3b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2 (Witness.total v3 rfl) av4).2

theorem domain_0917 (v1 : E .t_state) (v4 : E .t_object_loc) (v5 : E .t_descriptor) : Safe (@F.spec_to_descriptor_3b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5) ↔ v1.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] h.2)))), (first (rest (rest (inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av1, av5⟩
    exact safe (@F.spec_to_descriptor_3b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5) (@total_spec_to_descriptor_3b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2 (Witness.total v4 rfl) av5).2

theorem domain_0918 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_descriptor) : Safe (@F.spec_to_descriptor_3c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_3c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] h.2)))), (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_3c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] h.2))))))))), (first (rest (rest (inputs "spec_to_descriptor_3c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] h.2))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.spec_to_descriptor_3c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5) (@total_spec_to_descriptor_3c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v4) (@total_resvalue_value_1 v4 av4).2).2).2 (Witness.total v3 rfl) av5).2

theorem domain_0919 (v3 : E .t_object_loc) (v4 : E .t_descriptor) : Safe (@F.spec_to_descriptor_4a_2 v3 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_to_descriptor_4a" [v3.val,v4.val] h.2)))
  · rintro av4
    exact safe (@F.spec_to_descriptor_4a_2 v3 v4) (@total_spec_to_descriptor_4a_2 v3 v4 (Witness.total v3 rfl) av4).2

theorem domain_0920 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_descriptor) : Safe (@F.spec_to_descriptor_4b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] h.2)))), (first (rest (rest (inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_to_descriptor_4b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4) (@total_spec_to_descriptor_4b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2 (Witness.total v3 rfl) av4).2

theorem domain_0921 (v1 : E .t_state) (v4 : E .t_object_loc) (v5 : E .t_descriptor) : Safe (@F.spec_to_descriptor_4b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5) ↔ v1.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] h.2)))), (first (rest (rest (inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av1, av5⟩
    exact safe (@F.spec_to_descriptor_4b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5) (@total_spec_to_descriptor_4b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2 (Witness.total v4 rfl) av5).2

theorem domain_0922 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (v6 : E .t_descriptor) : Safe (@F.spec_to_descriptor_4c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v6) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_4c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] h.2)))), (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_4c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] h.2))))))))), (first (rest (rest (inputs "spec_to_descriptor_4c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] h.2))))⟩
  · rintro ⟨av1, av4, av6⟩
    exact safe (@F.spec_to_descriptor_4c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v6) (@total_spec_to_descriptor_4c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v6 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v4) (@total_resvalue_value_1 v4 av4).2).2).2 (Witness.total v3 rfl) av6).2

theorem domain_0923 (v3 : E .t_object_loc) (v4 : E .t_descriptor) : Safe (@F.spec_to_descriptor_5a_2 v3 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_to_descriptor_5a" [v3.val,v4.val] h.2)))
  · rintro av4
    exact safe (@F.spec_to_descriptor_5a_2 v3 v4) (@total_spec_to_descriptor_5a_2 v3 v4 (Witness.total v3 rfl) av4).2

theorem domain_0924 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_descriptor) : Safe (@F.spec_to_descriptor_5b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] h.2)))), (first (rest (rest (inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_to_descriptor_5b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4) (@total_spec_to_descriptor_5b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2 (Witness.total v3 rfl) av4).2

theorem domain_0925 (v1 : E .t_state) (v4 : E .t_object_loc) (v5 : E .t_descriptor) : Safe (@F.spec_to_descriptor_5b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5) ↔ v1.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] h.2)))), (first (rest (rest (inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av1, av5⟩
    exact safe (@F.spec_to_descriptor_5b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5) (@total_spec_to_descriptor_5b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2 (Witness.total v4 rfl) av5).2

theorem domain_0926 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_descriptor) : Safe (@F.spec_to_descriptor_5c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] h.2)))), (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] h.2))))))))), (first (rest (rest (inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] h.2))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.spec_to_descriptor_5c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5) (@total_spec_to_descriptor_5c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v4) (@total_resvalue_value_1 v4 av4).2).2).2 (Witness.total v3 rfl) av5).2

theorem domain_0927 (v3 : E .t_object_loc) (v4 : E .t_descriptor) : Safe (@F.spec_to_descriptor_6a_2 v3 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_to_descriptor_6a" [v3.val,v4.val] h.2)))
  · rintro av4
    exact safe (@F.spec_to_descriptor_6a_2 v3 v4) (@total_spec_to_descriptor_6a_2 v3 v4 (Witness.total v3 rfl) av4).2

theorem domain_0928 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_descriptor) : Safe (@F.spec_to_descriptor_6b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] h.2)))), (first (rest (rest (inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_to_descriptor_6b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4) (@total_spec_to_descriptor_6b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2 (Witness.total v3 rfl) av4).2

theorem domain_0929 (v1 : E .t_state) (v4 : E .t_object_loc) (v5 : E .t_descriptor) : Safe (@F.spec_to_descriptor_6b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5) ↔ v1.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] h.2)))), (first (rest (rest (inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av1, av5⟩
    exact safe (@F.spec_to_descriptor_6b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5) (@total_spec_to_descriptor_6b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2 (Witness.total v4 rfl) av5).2

theorem domain_0930 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_descriptor) : Safe (@F.spec_to_descriptor_6c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] h.2)))), (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] h.2))))))))), (first (rest (rest (inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] h.2))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.spec_to_descriptor_6c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5) (@total_spec_to_descriptor_6c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v4) (@total_resvalue_value_1 v4 av4).2).2).2 (Witness.total v3 rfl) av5).2

theorem domain_0931 (v2 : E .t_object_loc) (v3 : E .t_descriptor) : Safe (@F.spec_to_descriptor_7_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_to_descriptor_7" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_to_descriptor_7_2 v2 v3) (@total_spec_to_descriptor_7_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0932 (v2 : E .t_object_loc) (v3 : E .t_string) : Safe (@F.spec_object_get_own_prop_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_object_get_own_prop" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_object_get_own_prop_2 v2 v3) (@total_spec_object_get_own_prop_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0933 (v0 : E .t_state) (v2 : E .t_object_loc) (v4 : E .t_builtin_get_own_prop) (i1 : v0.val.ok = true) : Safe (@F.object_method_4 .t_builtin_get_own_prop (@F.object_get_own_prop__0) v0 v2 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (rest (inputs "object_method" [(@F.object_get_own_prop__0).val,v0.val,v2.val,v4.val] h.2)))))
  · rintro av4
    exact safe (@F.object_method_4 .t_builtin_get_own_prop (@F.object_get_own_prop__0) v0 v2 v4) (@total_object_method_4 .t_builtin_get_own_prop (@F.object_get_own_prop__0) v0 v2 v4 (@total_object_get_own_prop__0).2 i1 (Witness.total v2 rfl) av4).2

theorem domain_0934 (v2 : E .t_object_loc) (v3 : E .t_string) : Safe (@F.spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_default_0) v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "spec_object_get_own_prop_1" [(@F.builtin_get_own_prop_default_0).val,v2.val,v3.val] h.2))))
  · rintro av3
    exact safe (@F.spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_default_0) v2 v3) (@total_spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_default_0) v2 v3 (@total_builtin_get_own_prop_default_0).2 (Witness.total v2 rfl) av3).2

theorem domain_0935 (v0 : E .t_state) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E (.opt .t_attributes)) (i1 : v0.val.ok = true) (i3 : (@F.spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_default_0) v2 v3).val.ok = true) : Safe (@F.object_property_4 v0 v2 v3 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (rest (inputs "object_property" [v0.val,v2.val,v3.val,v4.val] h.2)))))
  · rintro av4
    exact safe (@F.object_property_4 v0 v2 v3 v4) (by obtain ⟨w_2_0, w_2_1⟩ := shapeString v3 (Stored.stringFits v3 (first (rest (rest (inputs "spec_object_get_own_prop_1" [(@F.builtin_get_own_prop_default_0).val,v2.val,v3.val] i3))))); exact (@total_object_property_4 v0 v2 v3 v4 i1 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_get_own_prop_1" [(@F.builtin_get_own_prop_default_0).val,v2.val,v3.val] i3)))) av4 w_2_0 w_2_1).2)

theorem domain_0936 (v2 : E .t_object_loc) (v3 : E .t_string) : Safe (@F.spec_object_get_own_prop_2_3 v2 v3 (@F.None_0 .t_attributes)) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_object_get_own_prop_2" [v2.val,v3.val,(@F.None_0 .t_attributes).val] h.2)))
  · rintro av3
    exact safe (@F.spec_object_get_own_prop_2_3 v2 v3 (@F.None_0 .t_attributes)) (@total_spec_object_get_own_prop_2_3 v2 v3 (@F.None_0 .t_attributes) (Witness.total v2 rfl) av3 (@total_None_0 .t_attributes).2).2

theorem domain_0937 (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_attributes) : Safe (@F.spec_object_get_own_prop_2_3 v2 v3 (@F.Some_1 .t_attributes v4)) ↔ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_object_get_own_prop_2" [v2.val,v3.val,(@F.Some_1 .t_attributes v4).val] h.2))), (first (inputs "Some" [v4.val] (first (rest (rest (inputs "spec_object_get_own_prop_2" [v2.val,v3.val,(@F.Some_1 .t_attributes v4).val] h.2))))))⟩
  · rintro ⟨av3, av4⟩
    exact safe (@F.spec_object_get_own_prop_2_3 v2 v3 (@F.Some_1 .t_attributes v4)) (@total_spec_object_get_own_prop_2_3 v2 v3 (@F.Some_1 .t_attributes v4) (Witness.total v2 rfl) av3 (@total_Some_1 .t_attributes v4 av4).2).2

theorem domain_0938 (v2 : E .t_object_loc) (v3 : E .t_string) : Safe (@F.spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_args_obj_0) v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "spec_object_get_own_prop_1" [(@F.builtin_get_own_prop_args_obj_0).val,v2.val,v3.val] h.2))))
  · rintro av3
    exact safe (@F.spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_args_obj_0) v2 v3) (@total_spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_args_obj_0) v2 v3 (@total_builtin_get_own_prop_args_obj_0).2 (Witness.total v2 rfl) av3).2

theorem domain_0939 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) : Safe (@F.spec_args_obj_get_own_prop_1_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,(@F.full_descriptor_undef_0).val] (first (rest (rest (inputs "spec_args_obj_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] h.2)))))), (first (rest (inputs "spec_args_obj_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] h.2)))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_args_obj_get_own_prop_1_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))) (@total_spec_args_obj_get_own_prop_1_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)) (Witness.total v3 rfl) av4 (@total_ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0) av1 (@total_full_descriptor_undef_0).2).2).2

theorem domain_0940 (v2 : E .t_state) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_attributes) : Safe (@F.spec_args_obj_get_own_prop_1_3 v4 v5 (@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6))) ↔ v2.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v2.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (inputs "spec_args_obj_get_own_prop_1" [v4.val,v5.val,(@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6)).val] h.2)))))), (first (rest (inputs "spec_args_obj_get_own_prop_1" [v4.val,v5.val,(@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6)).val] h.2))), (first (inputs "full_descriptor_some" [v6.val] (first (rest (inputs "ret" [v2.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (inputs "spec_args_obj_get_own_prop_1" [v4.val,v5.val,(@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6)).val] h.2)))))))))⟩
  · rintro ⟨av2, av5, av6⟩
    exact safe (@F.spec_args_obj_get_own_prop_1_3 v4 v5 (@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6))) (@total_spec_args_obj_get_own_prop_1_3 v4 v5 (@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6)) (Witness.total v4 rfl) av5 (@total_ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6) av2 (@total_full_descriptor_some_1 v6 av6).2).2).2

theorem domain_0941 (v1 : E .t_state) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_object_loc) (v7 : E .t_attributes) (v8 : E .t_attributes) : Safe (@F.spec_args_obj_get_own_prop_2_5 v4 v5 v6 (@F.full_descriptor_some_1 v7) (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8))) ↔ v1.val.ok = true ∧ v5.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,(@F.full_descriptor_some_1 v8).val] (first (rest (rest (rest (rest (inputs "spec_args_obj_get_own_prop_2" [v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] h.2)))))))), (first (rest (inputs "spec_args_obj_get_own_prop_2" [v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] h.2))), (first (inputs "full_descriptor_some" [v7.val] (first (rest (rest (rest (inputs "spec_args_obj_get_own_prop_2" [v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] h.2))))))), (first (inputs "full_descriptor_some" [v8.val] (first (rest (inputs "ret" [v1.val,(@F.full_descriptor_some_1 v8).val] (first (rest (rest (rest (rest (inputs "spec_args_obj_get_own_prop_2" [v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] h.2)))))))))))⟩
  · rintro ⟨av1, av5, av7, av8⟩
    exact safe (@F.spec_args_obj_get_own_prop_2_5 v4 v5 v6 (@F.full_descriptor_some_1 v7) (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8))) (@total_spec_args_obj_get_own_prop_2_5 v4 v5 v6 (@F.full_descriptor_some_1 v7) (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)) (Witness.total v4 rfl) av5 (Witness.total v6 rfl) (@total_full_descriptor_some_1 v7 av7).2 (@total_ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8) av1 (@total_full_descriptor_some_1 v8 av8).2).2).2

theorem domain_0942 (v2 : E .t_attributes_data) (v3 : E .t_state) (v4 : E .t_value) : Safe (@F.spec_args_obj_get_own_prop_3_2 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)) (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4)))) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "attributes_data_of" [v2.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v2).val] (first (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2)))))), (first (inputs "out_ter" [v3.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2))))), (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v3.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2))))))))))⟩
  · rintro ⟨av2, av3, av4⟩
    exact safe (@F.spec_args_obj_get_own_prop_3_2 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)) (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4)))) (@total_spec_args_obj_get_own_prop_3_2 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)) (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))) (@total_full_descriptor_some_1 (@F.attributes_data_of_1 v2) (@total_attributes_data_of_1 v2 av2).2).2 (@total_out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4)) av3 (@total_res_normal_1 (@F.resvalue_value_1 v4) (@total_resvalue_value_1 v4 av4).2).2).2).2

theorem domain_0943 (v0 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_object_loc) (v6 : E .t_attributes) : Safe (@F.spec_args_obj_get_own_prop_2_5 v3 v4 v5 (@F.full_descriptor_some_1 v6) (@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0))) ↔ v0.val.ok = true ∧ v4.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v0.val,(@F.full_descriptor_undef_0).val] (first (rest (rest (rest (rest (inputs "spec_args_obj_get_own_prop_2" [v3.val,v4.val,v5.val,(@F.full_descriptor_some_1 v6).val,(@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0)).val] h.2)))))))), (first (rest (inputs "spec_args_obj_get_own_prop_2" [v3.val,v4.val,v5.val,(@F.full_descriptor_some_1 v6).val,(@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0)).val] h.2))), (first (inputs "full_descriptor_some" [v6.val] (first (rest (rest (rest (inputs "spec_args_obj_get_own_prop_2" [v3.val,v4.val,v5.val,(@F.full_descriptor_some_1 v6).val,(@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0)).val] h.2)))))))⟩
  · rintro ⟨av0, av4, av6⟩
    exact safe (@F.spec_args_obj_get_own_prop_2_5 v3 v4 v5 (@F.full_descriptor_some_1 v6) (@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0))) (@total_spec_args_obj_get_own_prop_2_5 v3 v4 v5 (@F.full_descriptor_some_1 v6) (@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0)) (Witness.total v3 rfl) av4 (Witness.total v5 rfl) (@total_full_descriptor_some_1 v6 av6).2 (@total_ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0) av0 (@total_full_descriptor_undef_0).2).2).2

theorem domain_0944 (v2 : E .t_attributes) : Safe (@F.spec_args_obj_get_own_prop_4_1 (@F.full_descriptor_some_1 v2)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "full_descriptor_some" [v2.val] (first (inputs "spec_args_obj_get_own_prop_4" [(@F.full_descriptor_some_1 v2).val] h.2))))
  · rintro av2
    exact safe (@F.spec_args_obj_get_own_prop_4_1 (@F.full_descriptor_some_1 v2)) (@total_spec_args_obj_get_own_prop_4_1 (@F.full_descriptor_some_1 v2) (@total_full_descriptor_some_1 v2 av2).2).2

theorem domain_0945 (v2 : E .t_object_loc) (v3 : E .t_string) : Safe (@F.spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_string_0) v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "spec_object_get_own_prop_1" [(@F.builtin_get_own_prop_string_0).val,v2.val,v3.val] h.2))))
  · rintro av3
    exact safe (@F.spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_string_0) v2 v3) (@total_spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_string_0) v2 v3 (@total_builtin_get_own_prop_string_0).2 (Witness.total v2 rfl) av3).2

theorem domain_0946 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_attributes) : Safe (@F.spec_string_get_own_prop_1_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5))) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,(@F.full_descriptor_some_1 v5).val] (first (rest (rest (inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val] h.2)))))), (first (rest (inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val] h.2))), (first (inputs "full_descriptor_some" [v5.val] (first (rest (inputs "ret" [v1.val,(@F.full_descriptor_some_1 v5).val] (first (rest (rest (inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val] h.2)))))))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.spec_string_get_own_prop_1_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5))) (@total_spec_string_get_own_prop_1_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)) (Witness.total v3 rfl) av4 (@total_ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5) av1 (@total_full_descriptor_some_1 v5 av5).2).2).2

theorem domain_0947 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) : Safe (@F.spec_string_get_own_prop_1_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,(@F.full_descriptor_undef_0).val] (first (rest (rest (inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] h.2)))))), (first (rest (inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] h.2)))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_string_get_own_prop_1_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))) (@total_spec_string_get_own_prop_1_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)) (Witness.total v3 rfl) av4 (@total_ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0) av1 (@total_full_descriptor_undef_0).2).2).2

theorem domain_0948 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_int) : Safe (@F.spec_string_get_own_prop_2_3 v3 v4 (@F.ret_2 .t_int v1 v5)) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_string_get_own_prop_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] h.2)))))), (first (rest (inputs "spec_string_get_own_prop_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] h.2))), (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_string_get_own_prop_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] h.2)))))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.spec_string_get_own_prop_2_3 v3 v4 (@F.ret_2 .t_int v1 v5)) (@total_spec_string_get_own_prop_2_3 v3 v4 (@F.ret_2 .t_int v1 v5) (Witness.total v3 rfl) av4 (@total_ret_2 .t_int v1 v5 av1 av5).2).2

theorem domain_0949 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_string) : Safe (@F.spec_string_get_own_prop_3_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_string_get_own_prop_3" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] h.2)))))), (first (rest (inputs "spec_string_get_own_prop_3" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] h.2))), (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_string_get_own_prop_3" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] h.2)))))))))))))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.spec_string_get_own_prop_3_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))) (@total_spec_string_get_own_prop_3_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))) (Witness.total v3 rfl) av4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)) (@total_value_prim_1 (@F.prim_string_1 v5) (@total_prim_string_1 v5 av5).2).2).2).2).2).2

theorem domain_0950 (v1 : E .t_state) (v3 : E .t_object_loc) (v5 : E .t_string) : Safe (@F.spec_string_get_own_prop_3_3 v3 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))) ↔ v1.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_string_get_own_prop_3" [v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] h.2)))))), (first (rest (inputs "spec_string_get_own_prop_3" [v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] h.2)))⟩
  · rintro ⟨av1, av5⟩
    exact safe (@F.spec_string_get_own_prop_3_3 v3 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))) (@total_spec_string_get_own_prop_3_3 v3 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))) (Witness.total v3 rfl) av5 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)) (@total_value_prim_1 (@F.prim_string_1 v5) (@total_prim_string_1 v5 av5).2).2).2).2).2).2

theorem domain_0951 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_string) (i3 : (@F.spec_string_get_own_prop_3_3 v3 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))).val.ok = true) : Safe (@F.object_prim_value_3 v1 v3 (@F.value_prim_1 (@F.prim_string_1 v4))) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (rest (rest (inputs "object_prim_value" [v1.val,v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val] h.2))))))))
  · rintro av4
    exact safe (@F.object_prim_value_3 v1 v3 (@F.value_prim_1 (@F.prim_string_1 v4))) (@total_object_prim_value_3 v1 v3 (@F.value_prim_1 (@F.prim_string_1 v4)) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_string_get_own_prop_3" [v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))) (Witness.total v3 rfl) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 av4).2).2).2

theorem domain_0952 (v4 : E .t_string) : Safe (@F.prim_string_1 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prim_string" [v4.val] h.2))
  · rintro av4
    exact safe (@F.prim_string_1 v4) (@total_prim_string_1 v4 av4).2

theorem domain_0953 (v4 : E .t_string) : Safe (@F.value_prim_1 (@F.prim_string_1 v4)) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] h.2))))
  · rintro av4
    exact safe (@F.value_prim_1 (@F.prim_string_1 v4)) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 av4).2).2

theorem domain_0954 (v2 : E .t_string) (v3 : E .t_string) : Safe (@F.spec_string_get_own_prop_4_2 v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "spec_string_get_own_prop_4" [v2.val,v3.val] h.2)), (first (rest (inputs "spec_string_get_own_prop_4" [v2.val,v3.val] h.2)))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_string_get_own_prop_4_2 v2 v3) (@total_spec_string_get_own_prop_4_2 v2 v3 av2 av3).2

theorem domain_0955 (v1 : E .t_state) (v3 : E .t_string) (v4 : E .t_int) : Safe (@F.spec_string_get_own_prop_5_2 v3 (@F.ret_2 .t_int v1 v4)) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_string_get_own_prop_5" [v3.val,(@F.ret_2 .t_int v1 v4).val] h.2))))), (first (inputs "spec_string_get_own_prop_5" [v3.val,(@F.ret_2 .t_int v1 v4).val] h.2)), (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_string_get_own_prop_5" [v3.val,(@F.ret_2 .t_int v1 v4).val] h.2))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.spec_string_get_own_prop_5_2 v3 (@F.ret_2 .t_int v1 v4)) (@total_spec_string_get_own_prop_5_2 v3 (@F.ret_2 .t_int v1 v4) av3 (@total_ret_2 .t_int v1 v4 av1 av4).2).2

theorem domain_0956 (v2 : E .t_string) (v3 : E .t_int) (v4 : E .t_int) : Safe (@F.spec_string_get_own_prop_6_3 v2 v3 v4) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "spec_string_get_own_prop_6" [v2.val,v3.val,v4.val] h.2)), (first (rest (inputs "spec_string_get_own_prop_6" [v2.val,v3.val,v4.val] h.2))), (first (rest (rest (inputs "spec_string_get_own_prop_6" [v2.val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av2, av3, av4⟩
    exact safe (@F.spec_string_get_own_prop_6_3 v2 v3 v4) (@total_spec_string_get_own_prop_6_3 v2 v3 v4 av2 av3 av4).2

theorem domain_0957 (v2 : E .t_value) : Safe (@F.spec_get_value_1 (@F.resvalue_value_1 v2)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "resvalue_value" [v2.val] (first (inputs "spec_get_value" [(@F.resvalue_value_1 v2).val] h.2))))
  · rintro av2
    exact safe (@F.spec_get_value_1 (@F.resvalue_value_1 v2)) (@total_spec_get_value_1 (@F.resvalue_value_1 v2) (@total_resvalue_value_1 v2 av2).2).2

theorem domain_0958 (v2 : E .t_ref) : Safe (@F.spec_get_value_1 (@F.resvalue_ref_1 v2)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "resvalue_ref" [v2.val] (first (inputs "spec_get_value" [(@F.resvalue_ref_1 v2).val] h.2))))
  · rintro av2
    exact safe (@F.spec_get_value_1 (@F.resvalue_ref_1 v2)) (@total_spec_get_value_1 (@F.resvalue_ref_1 v2) (@total_resvalue_ref_1 v2 av2).2).2

theorem domain_0959 (v3 : E .t_ref) : Safe (@F.spec_get_value_1 (@F.resvalue_ref_1 v3)) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "resvalue_ref" [v3.val] (first (inputs "spec_get_value" [(@F.resvalue_ref_1 v3).val] h.2))))
  · rintro av3
    exact safe (@F.spec_get_value_1 (@F.resvalue_ref_1 v3)) (@total_spec_get_value_1 (@F.resvalue_ref_1 v3) (@total_resvalue_ref_1 v3 av3).2).2

theorem domain_0960 (v1 : E .t_state) (v3 : E .t_value) : Safe (@F.spec_get_value_ref_b_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_get_value_ref_b_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] h.2)))), (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_get_value_ref_b_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] h.2)))))))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.spec_get_value_ref_b_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))) (@total_spec_get_value_ref_b_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 av3).2).2).2).2

theorem domain_0961 (v1 : E .t_state) (v3 : E .t_value) : Safe (@F.spec_get_value_ref_c_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_get_value_ref_c_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] h.2)))), (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_get_value_ref_c_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] h.2)))))))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.spec_get_value_ref_c_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))) (@total_spec_get_value_ref_c_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 av3).2).2).2).2

theorem domain_0962 (v2 : E .t_expr) : Safe (@F.spec_expr_get_value_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_expr_get_value" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_expr_get_value_1 v2) (@total_spec_expr_get_value_1 v2 av2).2

theorem domain_0963 (v1 : E .t_state) (v3 : E .t_resvalue) : Safe (@F.spec_expr_get_value_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 v3))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "spec_expr_get_value_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] h.2)))), (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "spec_expr_get_value_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] h.2)))))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.spec_expr_get_value_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 v3))) (@total_spec_expr_get_value_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@total_out_ter_2 v1 (@F.res_normal_1 v3) av1 (@total_res_normal_1 v3 av3).2).2).2

theorem domain_0964 (v2 : E .t_string) (v3 : E .t_bool) : Safe (@F.spec_lexical_env_get_identifier_ref_3 (@F.nil_0 .t_env_loc) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_lexical_env_get_identifier_ref" [(@F.nil_0 .t_env_loc).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "spec_lexical_env_get_identifier_ref" [(@F.nil_0 .t_env_loc).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_lexical_env_get_identifier_ref_3 (@F.nil_0 .t_env_loc) v2 v3) (@total_spec_lexical_env_get_identifier_ref_3 (@F.nil_0 .t_env_loc) v2 v3 (@total_nil_0 .t_env_loc).2 av2 av3).2

theorem domain_0965 (v2 : E .t_env_loc) (v3 : E (.seq .t_env_loc)) (v4 : E .t_string) (v5 : E .t_bool) : Safe (@F.spec_lexical_env_get_identifier_ref_3 (@F.sym47 .t_env_loc v2 v3) v4 v5) ↔ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "::" [v2.val,v3.val] (first (inputs "spec_lexical_env_get_identifier_ref" [(@F.sym47 .t_env_loc v2 v3).val,v4.val,v5.val] h.2))))), (first (rest (inputs "spec_lexical_env_get_identifier_ref" [(@F.sym47 .t_env_loc v2 v3).val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "spec_lexical_env_get_identifier_ref" [(@F.sym47 .t_env_loc v2 v3).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av3, av4, av5⟩
    exact safe (@F.spec_lexical_env_get_identifier_ref_3 (@F.sym47 .t_env_loc v2 v3) v4 v5) (@total_spec_lexical_env_get_identifier_ref_3 (@F.sym47 .t_env_loc v2 v3) v4 v5 (@total_sym47 .t_env_loc v2 v3 (Witness.total v2 rfl) av3).2 av4 av5).2

theorem domain_0966 (v3 : E .t_env_loc) (v4 : E (.seq .t_env_loc)) (v5 : E .t_string) (v6 : E .t_bool) : Safe (@F.spec_lexical_env_get_identifier_ref_1_4 v3 v4 v5 v6) ↔ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_lexical_env_get_identifier_ref_1" [v3.val,v4.val,v5.val,v6.val] h.2))), (first (rest (rest (inputs "spec_lexical_env_get_identifier_ref_1" [v3.val,v4.val,v5.val,v6.val] h.2)))), (first (rest (rest (rest (inputs "spec_lexical_env_get_identifier_ref_1" [v3.val,v4.val,v5.val,v6.val] h.2)))))⟩
  · rintro ⟨av4, av5, av6⟩
    exact safe (@F.spec_lexical_env_get_identifier_ref_1_4 v3 v4 v5 v6) (@total_spec_lexical_env_get_identifier_ref_1_4 v3 v4 v5 v6 (Witness.total v3 rfl) av4 av5 av6).2

theorem domain_0967 (v2 : E .t_env_loc) (v3 : E (.seq .t_env_loc)) (v4 : E .t_string) (v5 : E .t_bool) (v6 : E .t_state) : Safe (@F.spec_lexical_env_get_identifier_ref_2_5 v2 v3 v4 v5 (@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))) ↔ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] h.2))), (first (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] h.2)))), (first (rest (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] h.2))))), (first (inputs "out_ter" [v6.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (rest (rest (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] h.2))))))))⟩
  · rintro ⟨av3, av4, av5, av6⟩
    exact safe (@F.spec_lexical_env_get_identifier_ref_2_5 v2 v3 v4 v5 (@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))) (@total_spec_lexical_env_get_identifier_ref_2_5 v2 v3 v4 v5 (@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) (Witness.total v2 rfl) av3 av4 av5 (@total_out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) av6 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2).2

theorem domain_0968 (v2 : E .t_env_loc) (v3 : E (.seq .t_env_loc)) (v4 : E .t_string) (v5 : E .t_bool) (v6 : E .t_state) : Safe (@F.spec_lexical_env_get_identifier_ref_2_5 v2 v3 v4 v5 (@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))) ↔ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] h.2))), (first (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] h.2)))), (first (rest (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] h.2))))), (first (inputs "out_ter" [v6.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (rest (rest (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] h.2))))))))⟩
  · rintro ⟨av3, av4, av5, av6⟩
    exact safe (@F.spec_lexical_env_get_identifier_ref_2_5 v2 v3 v4 v5 (@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))) (@total_spec_lexical_env_get_identifier_ref_2_5 v2 v3 v4 v5 (@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) (Witness.total v2 rfl) av3 av4 av5 (@total_out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) av6 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2).2

theorem domain_0969 (v2 : E .t_object_loc) (v3 : E .t_string) : Safe (@F.spec_object_get_prop_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_object_get_prop" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_object_get_prop_2 v2 v3) (@total_spec_object_get_prop_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0970 (v2 : E .t_object_loc) (v3 : E .t_string) : Safe (@F.spec_object_get_prop_1_3 (@F.builtin_get_prop_default_0) v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "spec_object_get_prop_1" [(@F.builtin_get_prop_default_0).val,v2.val,v3.val] h.2))))
  · rintro av3
    exact safe (@F.spec_object_get_prop_1_3 (@F.builtin_get_prop_default_0) v2 v3) (@total_spec_object_get_prop_1_3 (@F.builtin_get_prop_default_0) v2 v3 (@total_builtin_get_prop_default_0).2 (Witness.total v2 rfl) av3).2

theorem domain_0971 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_attributes) : Safe (@F.spec_object_get_prop_2_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5))) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,(@F.full_descriptor_some_1 v5).val] (first (rest (rest (inputs "spec_object_get_prop_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val] h.2)))))), (first (rest (inputs "spec_object_get_prop_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val] h.2))), (first (inputs "full_descriptor_some" [v5.val] (first (rest (inputs "ret" [v1.val,(@F.full_descriptor_some_1 v5).val] (first (rest (rest (inputs "spec_object_get_prop_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val] h.2)))))))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.spec_object_get_prop_2_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5))) (@total_spec_object_get_prop_2_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)) (Witness.total v3 rfl) av4 (@total_ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5) av1 (@total_full_descriptor_some_1 v5 av5).2).2).2

theorem domain_0972 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) : Safe (@F.spec_object_get_prop_2_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,(@F.full_descriptor_undef_0).val] (first (rest (rest (inputs "spec_object_get_prop_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] h.2)))))), (first (rest (inputs "spec_object_get_prop_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] h.2)))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_object_get_prop_2_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))) (@total_spec_object_get_prop_2_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)) (Witness.total v3 rfl) av4 (@total_ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0) av1 (@total_full_descriptor_undef_0).2).2).2

theorem domain_0973 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_value) (i3 : (@F.spec_object_get_prop_2_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true) : Safe (@F.object_proto_3 v1 v3 v5) ↔ v5.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "object_proto" [v1.val,v3.val,v5.val] h.2))))
  · rintro av5
    exact safe (@F.object_proto_3 v1 v3 v5) (@total_object_proto_3 v1 v3 v5 (first (inputs "ret" [v1.val,(@F.full_descriptor_undef_0).val] (first (rest (rest (inputs "spec_object_get_prop_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))))) (Witness.total v3 rfl) av5).2

theorem domain_0974 (v2 : E .t_object_loc) (v3 : E .t_string) : Safe (@F.spec_object_get_prop_3_3 v2 v3 (@F.value_prim_1 (@F.null_0))) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_object_get_prop_3" [v2.val,v3.val,(@F.value_prim_1 (@F.null_0)).val] h.2)))
  · rintro av3
    exact safe (@F.spec_object_get_prop_3_3 v2 v3 (@F.value_prim_1 (@F.null_0))) (@total_spec_object_get_prop_3_3 v2 v3 (@F.value_prim_1 (@F.null_0)) (Witness.total v2 rfl) av3 (@total_value_prim_1 (@F.null_0) (@total_null_0).2).2).2

theorem domain_0975 (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_object_loc) : Safe (@F.spec_object_get_prop_3_3 v2 v3 (@F.value_object_1 v4)) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_object_get_prop_3" [v2.val,v3.val,(@F.value_object_1 v4).val] h.2)))
  · rintro av3
    exact safe (@F.spec_object_get_prop_3_3 v2 v3 (@F.value_object_1 v4)) (@total_spec_object_get_prop_3_3 v2 v3 (@F.value_object_1 v4) (Witness.total v2 rfl) av3 (@total_value_object_1 v4 (Witness.total v4 rfl)).2).2

theorem domain_0976 (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_int) : Safe (@F.spec_function_proto_apply_get_args_3 v2 v3 v4) ↔ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_function_proto_apply_get_args" [v2.val,v3.val,v4.val] h.2))), (first (rest (rest (inputs "spec_function_proto_apply_get_args" [v2.val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av3, av4⟩
    exact safe (@F.spec_function_proto_apply_get_args_3 v2 v3 v4) (@total_spec_function_proto_apply_get_args_3 v2 v3 v4 (Witness.total v2 rfl) av3 av4).2

theorem domain_0977 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_int) (v6 : E .t_string) : Safe (@F.spec_function_proto_apply_get_args_1_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))))) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] h.2))))))), (first (rest (inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] h.2))), (first (rest (rest (inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] h.2)))), (first (inputs "prim_string" [v6.val] (first (inputs "value_prim" [(@F.prim_string_1 v6).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v6)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] h.2))))))))))))))))⟩
  · rintro ⟨av1, av4, av5, av6⟩
    exact safe (@F.spec_function_proto_apply_get_args_1_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))))) (@total_spec_function_proto_apply_get_args_1_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))) (Witness.total v3 rfl) av4 av5 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)) (@total_value_prim_1 (@F.prim_string_1 v6) (@total_prim_string_1 v6 av6).2).2).2).2).2).2

theorem domain_0978 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_int) (v6 : E .t_value) : Safe (@F.spec_function_proto_apply_get_args_2_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)))) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] h.2))))))), (first (rest (inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] h.2))), (first (rest (rest (inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] h.2)))), (first (inputs "resvalue_value" [v6.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v6).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] h.2))))))))))))⟩
  · rintro ⟨av1, av4, av5, av6⟩
    exact safe (@F.spec_function_proto_apply_get_args_2_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)))) (@total_spec_function_proto_apply_get_args_2_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))) (Witness.total v3 rfl) av4 av5 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v6) (@total_resvalue_value_1 v6 av6).2).2).2).2

theorem domain_0979 (v1 : E .t_state) (v3 : E .t_value) (v4 : E (.seq .t_value)) : Safe (@F.spec_function_proto_apply_get_args_3_2 v3 (@F.ret_2 (.seq .t_value) v1 v4)) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_function_proto_apply_get_args_3" [v3.val,(@F.ret_2 (.seq .t_value) v1 v4).val] h.2))))), (first (inputs "spec_function_proto_apply_get_args_3" [v3.val,(@F.ret_2 (.seq .t_value) v1 v4).val] h.2)), (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_function_proto_apply_get_args_3" [v3.val,(@F.ret_2 (.seq .t_value) v1 v4).val] h.2))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.spec_function_proto_apply_get_args_3_2 v3 (@F.ret_2 (.seq .t_value) v1 v4)) (@total_spec_function_proto_apply_get_args_3_2 v3 (@F.ret_2 (.seq .t_value) v1 v4) av3 (@total_ret_2 (.seq .t_value) v1 v4 av1 av4).2).2

theorem domain_0980 (v2 : E .t_object_loc) (v3 : E (.seq .t_value)) : Safe (@F.spec_function_proto_bind_length_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_function_proto_bind_length" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_function_proto_bind_length_2 v2 v3) (@total_spec_function_proto_bind_length_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0981 (v0 : E .t_state) (v2 : E .t_object_loc) (v4 : E .t_string) (i1 : v0.val.ok = true) : Safe (@F.object_method_4 .t_string (@F.object_class__0) v0 v2 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (rest (inputs "object_method" [(@F.object_class__0).val,v0.val,v2.val,v4.val] h.2)))))
  · rintro av4
    exact safe (@F.object_method_4 .t_string (@F.object_class__0) v0 v2 v4) (@total_object_method_4 .t_string (@F.object_class__0) v0 v2 v4 (@total_object_class__0).2 i1 (Witness.total v2 rfl) av4).2

theorem domain_0982 (v2 : E .t_object_loc) (v3 : E (.seq .t_value)) : Safe (@F.spec_function_proto_bind_length_1_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_function_proto_bind_length_1" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_function_proto_bind_length_1_2 v2 v3) (@total_spec_function_proto_bind_length_1_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0983 (v1 : E .t_state) (v3 : E (.seq .t_value)) (v6 : E .t_number) : Safe (@F.spec_function_proto_bind_length_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (rest (inputs "spec_function_proto_bind_length_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] h.2))))), (first (inputs "spec_function_proto_bind_length_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] h.2)), (first (inputs "prim_number" [v6.val] (first (inputs "value_prim" [(@F.prim_number_1 v6).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v6)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (rest (inputs "spec_function_proto_bind_length_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] h.2))))))))))))))⟩
  · rintro ⟨av1, av3, av6⟩
    exact safe (@F.spec_function_proto_bind_length_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))))) (@total_spec_function_proto_bind_length_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))) av3 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)) (@total_value_prim_1 (@F.prim_number_1 v6) (@total_prim_number_1 v6 av6).2).2).2).2).2).2

theorem domain_0984 (v1 : E .t_state) (v3 : E .t_int) (v4 : E (.seq .t_value)) : Safe (@F.spec_function_proto_bind_length_3_2 (@F.ret_2 .t_int v1 v3) v4) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v3.val] (first (inputs "spec_function_proto_bind_length_3" [(@F.ret_2 .t_int v1 v3).val,v4.val] h.2)))), (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "spec_function_proto_bind_length_3" [(@F.ret_2 .t_int v1 v3).val,v4.val] h.2))))), (first (rest (inputs "spec_function_proto_bind_length_3" [(@F.ret_2 .t_int v1 v3).val,v4.val] h.2)))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.spec_function_proto_bind_length_3_2 (@F.ret_2 .t_int v1 v3) v4) (@total_spec_function_proto_bind_length_3_2 (@F.ret_2 .t_int v1 v3) v4 (@total_ret_2 .t_int v1 v3 av1 av3).2 av4).2

theorem domain_0985 (v2 : E .t_object_loc) (v3 : E .t_int) : Safe (@F.spec_call_array_proto_join_vtsfj_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_call_array_proto_join_vtsfj" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_call_array_proto_join_vtsfj_2 v2 v3) (@total_spec_call_array_proto_join_vtsfj_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0986 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) : Safe (@F.spec_call_array_proto_join_vtsfj_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2))))), (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2))))))))))))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_call_array_proto_join_vtsfj_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))) (@total_spec_call_array_proto_join_vtsfj_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) (Witness.total v3 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 av4).2).2).2).2).2).2

theorem domain_0987 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) : Safe (@F.spec_call_array_proto_join_vtsfj_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2))))), (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2))))))))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_call_array_proto_join_vtsfj_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))) (@total_spec_call_array_proto_join_vtsfj_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) (Witness.total v3 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v4) (@total_resvalue_value_1 v4 av4).2).2).2).2

theorem domain_0988 (v1 : E .t_state) (v4 : E .t_string) : Safe (@F.spec_call_array_proto_join_vtsfj_3_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_array_proto_join_vtsfj_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2)))), (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_array_proto_join_vtsfj_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2)))))))))))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_call_array_proto_join_vtsfj_3_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))) (@total_spec_call_array_proto_join_vtsfj_3_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 av4).2).2).2).2).2).2

end JsProof.JSCert.Typed.Total.Site.Arguments
