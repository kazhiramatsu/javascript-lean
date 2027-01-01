import JSiteArgDomain

namespace JsProof.JSCert.Typed.Total.Site.Arguments
open Concrete Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem domain_0151 (v2 : E .t_funcbody) (v3 : E .t_object_loc) (v4 : E .t_string) (v7 : E (.seq (.pair .t_propname .t_propbody))) : Safe (@F.expr_object_2_4 v3 v4 (@F.propbody_get_1 v2) v7) ↔ v2.val.ok = true ∧ v4.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "propbody_get" [v2.val] (first (rest (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_get_1 v2).val,v7.val] h.2)))))), (first (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_get_1 v2).val,v7.val] h.2))), (first (rest (rest (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_get_1 v2).val,v7.val] h.2)))))⟩
  · rintro ⟨av2, av4, av7⟩
    exact safe (@F.expr_object_2_4 v3 v4 (@F.propbody_get_1 v2) v7) (@total_expr_object_2_4 v3 v4 (@F.propbody_get_1 v2) v7 (Witness.total v3 rfl) av4 (@total_propbody_get_1 v2 av2).2 av7).2

theorem domain_0152 (v0 : E .t_state) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_value) (v7 : E (.seq (.pair .t_propname .t_propbody))) : Safe (@F.expr_object_3_get_4 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))) v7) ↔ v0.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (inputs "expr_object_3_get" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] h.2)))))), (first (rest (inputs "expr_object_3_get" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] h.2))), (first (inputs "resvalue_value" [v6.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v6).val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (inputs "expr_object_3_get" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] h.2))))))))))), (first (rest (rest (rest (inputs "expr_object_3_get" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] h.2)))))⟩
  · rintro ⟨av0, av5, av6, av7⟩
    exact safe (@F.expr_object_3_get_4 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))) v7) (@total_expr_object_3_get_4 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))) v7 (Witness.total v4 rfl) av5 (@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6)) av0 (@total_res_normal_1 (@F.resvalue_value_1 v6) (@total_resvalue_value_1 v6 av6).2).2).2 av7).2

theorem domain_0153 (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E (.seq (.pair .t_propname .t_propbody))) (v7 : E .t_funcbody) (v8 : E (.seq .t_string)) : Safe (@F.expr_object_2_4 v2 v3 (@F.propbody_set_2 v8 v7) v4) ↔ v3.val.ok = true ∧ v4.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "expr_object_2" [v2.val,v3.val,(@F.propbody_set_2 v8 v7).val,v4.val] h.2))), (first (rest (rest (rest (inputs "expr_object_2" [v2.val,v3.val,(@F.propbody_set_2 v8 v7).val,v4.val] h.2))))), (first (rest (inputs "propbody_set" [v8.val,v7.val] (first (rest (rest (inputs "expr_object_2" [v2.val,v3.val,(@F.propbody_set_2 v8 v7).val,v4.val] h.2))))))), (first (inputs "propbody_set" [v8.val,v7.val] (first (rest (rest (inputs "expr_object_2" [v2.val,v3.val,(@F.propbody_set_2 v8 v7).val,v4.val] h.2))))))⟩
  · rintro ⟨av3, av4, av7, av8⟩
    exact safe (@F.expr_object_2_4 v2 v3 (@F.propbody_set_2 v8 v7) v4) (@total_expr_object_2_4 v2 v3 (@F.propbody_set_2 v8 v7) v4 (Witness.total v2 rfl) av3 (@total_propbody_set_2 v8 v7 av8 av7).2 av4).2

theorem domain_0154 (v0 : E .t_state) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_value) (v7 : E (.seq (.pair .t_propname .t_propbody))) : Safe (@F.expr_object_3_set_4 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))) v7) ↔ v0.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (inputs "expr_object_3_set" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] h.2)))))), (first (rest (inputs "expr_object_3_set" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] h.2))), (first (inputs "resvalue_value" [v6.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v6).val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (inputs "expr_object_3_set" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] h.2))))))))))), (first (rest (rest (rest (inputs "expr_object_3_set" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] h.2)))))⟩
  · rintro ⟨av0, av5, av6, av7⟩
    exact safe (@F.expr_object_3_set_4 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))) v7) (@total_expr_object_3_set_4 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))) v7 (Witness.total v4 rfl) av5 (@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6)) av0 (@total_res_normal_1 (@F.resvalue_value_1 v6) (@total_resvalue_value_1 v6 av6).2).2).2 av7).2

theorem domain_0155 (v2 : E .t_descriptor) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E (.seq (.pair .t_propname .t_propbody))) : Safe (@F.expr_object_4_4 v3 v4 v2 v5) ↔ v2.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (rest (inputs "expr_object_4" [v3.val,v4.val,v2.val,v5.val] h.2)))), (first (rest (inputs "expr_object_4" [v3.val,v4.val,v2.val,v5.val] h.2))), (first (rest (rest (rest (inputs "expr_object_4" [v3.val,v4.val,v2.val,v5.val] h.2)))))⟩
  · rintro ⟨av2, av4, av5⟩
    exact safe (@F.expr_object_4_4 v3 v4 v2 v5) (@total_expr_object_4_4 v3 v4 v2 v5 (Witness.total v3 rfl) av4 av2 av5).2

theorem domain_0156 (v0 : E .t_state) (v3 : E .t_resvalue) (v4 : E .t_object_loc) (v5 : E (.seq (.pair .t_propname .t_propbody))) : Safe (@F.expr_object_5_3 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 v3))) ↔ v0.val.ok = true ∧ v3.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 v3).val] (first (rest (rest (inputs "expr_object_5" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val] h.2)))))), (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 v3).val] (first (rest (rest (inputs "expr_object_5" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val] h.2))))))))), (first (rest (inputs "expr_object_5" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val] h.2)))⟩
  · rintro ⟨av0, av3, av5⟩
    exact safe (@F.expr_object_5_3 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 v3))) (@total_expr_object_5_3 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 v3)) (Witness.total v4 rfl) av5 (@total_out_ter_2 v0 (@F.res_normal_1 v3) av0 (@total_res_normal_1 v3 av3).2).2).2

theorem domain_0157 (v0 : E .t_string) (v3 : E .t_expr) : Safe (@F.expr_member_2 v3 v0) ↔ v0.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "expr_member" [v3.val,v0.val] h.2))), (first (inputs "expr_member" [v3.val,v0.val] h.2))⟩
  · rintro ⟨av0, av3⟩
    exact safe (@F.expr_member_2 v3 v0) (@total_expr_member_2 v3 v0 av3 av0).2

theorem domain_0158 (v2 : E .t_expr) (v3 : E .t_expr) : Safe (@F.expr_access_2 v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "expr_access" [v2.val,v3.val] h.2)), (first (rest (inputs "expr_access" [v2.val,v3.val] h.2)))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.expr_access_2 v2 v3) (@total_expr_access_2 v2 v3 av2 av3).2

theorem domain_0159 (v1 : E .t_state) (v3 : E .t_value) (v4 : E .t_expr) : Safe (@F.expr_access_1_2 (@F.ret_2 .t_value v1 v3) v4) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v3.val] (first (inputs "expr_access_1" [(@F.ret_2 .t_value v1 v3).val,v4.val] h.2)))), (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "expr_access_1" [(@F.ret_2 .t_value v1 v3).val,v4.val] h.2))))), (first (rest (inputs "expr_access_1" [(@F.ret_2 .t_value v1 v3).val,v4.val] h.2)))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.expr_access_1_2 (@F.ret_2 .t_value v1 v3) v4) (@total_expr_access_1_2 (@F.ret_2 .t_value v1 v3) v4 (@total_ret_2 .t_value v1 v3 av1 av3).2 av4).2

theorem domain_0160 (v1 : E .t_state) (v3 : E .t_value) (v4 : E .t_value) : Safe (@F.expr_access_2_2 v3 (@F.ret_2 .t_value v1 v4)) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_access_2" [v3.val,(@F.ret_2 .t_value v1 v4).val] h.2))))), (first (inputs "expr_access_2" [v3.val,(@F.ret_2 .t_value v1 v4).val] h.2)), (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_access_2" [v3.val,(@F.ret_2 .t_value v1 v4).val] h.2))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.expr_access_2_2 v3 (@F.ret_2 .t_value v1 v4)) (@total_expr_access_2_2 v3 (@F.ret_2 .t_value v1 v4) av3 (@total_ret_2 .t_value v1 v4 av1 av4).2).2

theorem domain_0161 (v1 : E .t_state) (v3 : E .t_value) (v4 : E .t_value) : Safe (@F.expr_access_3_3 v3 (@F.out_void_1 v1) v4) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_void" [v1.val] (first (rest (inputs "expr_access_3" [v3.val,(@F.out_void_1 v1).val,v4.val] h.2))))), (first (inputs "expr_access_3" [v3.val,(@F.out_void_1 v1).val,v4.val] h.2)), (first (rest (rest (inputs "expr_access_3" [v3.val,(@F.out_void_1 v1).val,v4.val] h.2))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.expr_access_3_3 v3 (@F.out_void_1 v1) v4) (@total_expr_access_3_3 v3 (@F.out_void_1 v1) v4 av3 (@total_out_void_1 v1 av1).2 av4).2

theorem domain_0162 (v1 : E .t_state) (v3 : E .t_value) (v4 : E .t_string) : Safe (@F.expr_access_4_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "expr_access_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2))))), (first (inputs "expr_access_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2)), (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "expr_access_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2))))))))))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.expr_access_4_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))) (@total_expr_access_4_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) av3 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 av4).2).2).2).2).2).2

theorem domain_0163 (v2 : E .t_expr) (v3 : E (.seq .t_expr)) : Safe (@F.expr_new_2 v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "expr_new" [v2.val,v3.val] h.2)), (first (rest (inputs "expr_new" [v2.val,v3.val] h.2)))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.expr_new_2 v2 v3) (@total_expr_new_2 v2 v3 av2 av3).2

theorem domain_0164 (v1 : E .t_state) (v3 : E (.seq .t_expr)) (v4 : E .t_value) : Safe (@F.expr_new_1_2 (@F.ret_2 .t_value v1 v4) v3) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v4.val] (first (inputs "expr_new_1" [(@F.ret_2 .t_value v1 v4).val,v3.val] h.2)))), (first (rest (inputs "expr_new_1" [(@F.ret_2 .t_value v1 v4).val,v3.val] h.2))), (first (rest (inputs "ret" [v1.val,v4.val] (first (inputs "expr_new_1" [(@F.ret_2 .t_value v1 v4).val,v3.val] h.2)))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.expr_new_1_2 (@F.ret_2 .t_value v1 v4) v3) (@total_expr_new_1_2 (@F.ret_2 .t_value v1 v4) v3 (@total_ret_2 .t_value v1 v4 av1 av4).2 av3).2

theorem domain_0165 (v0 : E .t_state) (v4 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.expr_new_2_2 v4 (@F.ret_2 (.seq .t_value) v0 v5)) ↔ v0.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v0.val,v5.val] (first (rest (inputs "expr_new_2" [v4.val,(@F.ret_2 (.seq .t_value) v0 v5).val] h.2))))), (first (inputs "expr_new_2" [v4.val,(@F.ret_2 (.seq .t_value) v0 v5).val] h.2)), (first (rest (inputs "ret" [v0.val,v5.val] (first (rest (inputs "expr_new_2" [v4.val,(@F.ret_2 (.seq .t_value) v0 v5).val] h.2))))))⟩
  · rintro ⟨av0, av4, av5⟩
    exact safe (@F.expr_new_2_2 v4 (@F.ret_2 (.seq .t_value) v0 v5)) (@total_expr_new_2_2 v4 (@F.ret_2 (.seq .t_value) v0 v5) av4 (@total_ret_2 (.seq .t_value) v0 v5 av0 av5).2).2

theorem domain_0166 (v0 : E .t_state) (v4 : E .t_object_loc) (v5 : E (.seq .t_value)) : Safe (@F.expr_new_2_2 (@F.value_object_1 v4) (@F.ret_2 (.seq .t_value) v0 v5)) ↔ v0.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v0.val,v5.val] (first (rest (inputs "expr_new_2" [(@F.value_object_1 v4).val,(@F.ret_2 (.seq .t_value) v0 v5).val] h.2))))), (first (rest (inputs "ret" [v0.val,v5.val] (first (rest (inputs "expr_new_2" [(@F.value_object_1 v4).val,(@F.ret_2 (.seq .t_value) v0 v5).val] h.2))))))⟩
  · rintro ⟨av0, av5⟩
    exact safe (@F.expr_new_2_2 (@F.value_object_1 v4) (@F.ret_2 (.seq .t_value) v0 v5)) (@total_expr_new_2_2 (@F.value_object_1 v4) (@F.ret_2 (.seq .t_value) v0 v5) (@total_value_object_1 v4 (Witness.total v4 rfl)).2 (@total_ret_2 (.seq .t_value) v0 v5 av0 av5).2).2

theorem domain_0167 (v0 : E .t_state) (v3 : E .t_object_loc) (v4 : E (.seq .t_value)) : Safe (@F.expr_new_2_2 (@F.value_object_1 v3) (@F.ret_2 (.seq .t_value) v0 v4)) ↔ v0.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v0.val,v4.val] (first (rest (inputs "expr_new_2" [(@F.value_object_1 v3).val,(@F.ret_2 (.seq .t_value) v0 v4).val] h.2))))), (first (rest (inputs "ret" [v0.val,v4.val] (first (rest (inputs "expr_new_2" [(@F.value_object_1 v3).val,(@F.ret_2 (.seq .t_value) v0 v4).val] h.2))))))⟩
  · rintro ⟨av0, av4⟩
    exact safe (@F.expr_new_2_2 (@F.value_object_1 v3) (@F.ret_2 (.seq .t_value) v0 v4)) (@total_expr_new_2_2 (@F.value_object_1 v3) (@F.ret_2 (.seq .t_value) v0 v4) (@total_value_object_1 v3 (Witness.total v3 rfl)).2 (@total_ret_2 (.seq .t_value) v0 v4 av0 av4).2).2

theorem domain_0168 (v2 : E .t_expr) (v3 : E (.seq .t_expr)) : Safe (@F.expr_call_2 v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "expr_call" [v2.val,v3.val] h.2)), (first (rest (inputs "expr_call" [v2.val,v3.val] h.2)))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.expr_call_2 v2 v3) (@total_expr_call_2 v2 v3 av2 av3).2

theorem domain_0169 (v1 : E .t_state) (v3 : E .t_resvalue) (v4 : E .t_bool) (v5 : E (.seq .t_expr)) : Safe (@F.expr_call_1_3 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) v4 v5) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] h.2)))), (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] h.2))))))), (first (rest (inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av1, av3, av4, av5⟩
    exact safe (@F.expr_call_1_3 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) v4 v5) (@total_expr_call_1_3 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) v4 v5 (@total_out_ter_2 v1 (@F.res_normal_1 v3) av1 (@total_res_normal_1 v3 av3).2).2 av4 av5).2

theorem domain_0170 (v1 : E .t_state) (v3 : E .t_resvalue) (v4 : E .t_value) (v5 : E (.seq .t_expr)) (v6 : E .t_bool) : Safe (@F.expr_call_2_4 (@F.res_normal_1 v3) v6 v5 (@F.ret_2 .t_value v1 v4)) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (rest (rest (inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] h.2))))))), (first (inputs "res_normal" [v3.val] (first (inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] h.2)))), (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (rest (rest (inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] h.2)))))))), (first (rest (rest (inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] h.2)))), (first (rest (inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] h.2)))⟩
  · rintro ⟨av1, av3, av4, av5, av6⟩
    exact safe (@F.expr_call_2_4 (@F.res_normal_1 v3) v6 v5 (@F.ret_2 .t_value v1 v4)) (@total_expr_call_2_4 (@F.res_normal_1 v3) v6 v5 (@F.ret_2 .t_value v1 v4) (@total_res_normal_1 v3 av3).2 av6 av5 (@total_ret_2 .t_value v1 v4 av1 av4).2).2

theorem domain_0171 (v1 : E .t_state) (v4 : E .t_resvalue) (v5 : E .t_value) (v6 : E .t_bool) (v7 : E (.seq .t_value)) : Safe (@F.expr_call_3_4 (@F.res_normal_1 v4) v5 v6 (@F.ret_2 (.seq .t_value) v1 v7)) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v7.val] (first (rest (rest (rest (inputs "expr_call_3" [(@F.res_normal_1 v4).val,v5.val,v6.val,(@F.ret_2 (.seq .t_value) v1 v7).val] h.2))))))), (first (inputs "res_normal" [v4.val] (first (inputs "expr_call_3" [(@F.res_normal_1 v4).val,v5.val,v6.val,(@F.ret_2 (.seq .t_value) v1 v7).val] h.2)))), (first (rest (inputs "expr_call_3" [(@F.res_normal_1 v4).val,v5.val,v6.val,(@F.ret_2 (.seq .t_value) v1 v7).val] h.2))), (first (rest (rest (inputs "expr_call_3" [(@F.res_normal_1 v4).val,v5.val,v6.val,(@F.ret_2 (.seq .t_value) v1 v7).val] h.2)))), (first (rest (inputs "ret" [v1.val,v7.val] (first (rest (rest (rest (inputs "expr_call_3" [(@F.res_normal_1 v4).val,v5.val,v6.val,(@F.ret_2 (.seq .t_value) v1 v7).val] h.2))))))))⟩
  · rintro ⟨av1, av4, av5, av6, av7⟩
    exact safe (@F.expr_call_3_4 (@F.res_normal_1 v4) v5 v6 (@F.ret_2 (.seq .t_value) v1 v7)) (@total_expr_call_3_4 (@F.res_normal_1 v4) v5 v6 (@F.ret_2 (.seq .t_value) v1 v7) (@total_res_normal_1 v4 av4).2 av5 av6 (@total_ret_2 (.seq .t_value) v1 v7 av1 av7).2).2

theorem domain_0172 (v0 : E .t_object_loc) (v2 : E .t_state) (v5 : E .t_resvalue) (v6 : E .t_bool) (v7 : E (.seq .t_value)) : Safe (@F.expr_call_3_4 (@F.res_normal_1 v5) (@F.value_object_1 v0) v6 (@F.ret_2 (.seq .t_value) v2 v7)) ↔ v2.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v2.val,v7.val] (first (rest (rest (rest (inputs "expr_call_3" [(@F.res_normal_1 v5).val,(@F.value_object_1 v0).val,v6.val,(@F.ret_2 (.seq .t_value) v2 v7).val] h.2))))))), (first (inputs "res_normal" [v5.val] (first (inputs "expr_call_3" [(@F.res_normal_1 v5).val,(@F.value_object_1 v0).val,v6.val,(@F.ret_2 (.seq .t_value) v2 v7).val] h.2)))), (first (rest (rest (inputs "expr_call_3" [(@F.res_normal_1 v5).val,(@F.value_object_1 v0).val,v6.val,(@F.ret_2 (.seq .t_value) v2 v7).val] h.2)))), (first (rest (inputs "ret" [v2.val,v7.val] (first (rest (rest (rest (inputs "expr_call_3" [(@F.res_normal_1 v5).val,(@F.value_object_1 v0).val,v6.val,(@F.ret_2 (.seq .t_value) v2 v7).val] h.2))))))))⟩
  · rintro ⟨av2, av5, av6, av7⟩
    exact safe (@F.expr_call_3_4 (@F.res_normal_1 v5) (@F.value_object_1 v0) v6 (@F.ret_2 (.seq .t_value) v2 v7)) (@total_expr_call_3_4 (@F.res_normal_1 v5) (@F.value_object_1 v0) v6 (@F.ret_2 (.seq .t_value) v2 v7) (@total_res_normal_1 v5 av5).2 (@total_value_object_1 v0 (Witness.total v0 rfl)).2 av6 (@total_ret_2 (.seq .t_value) v2 v7 av2 av7).2).2

theorem domain_0173 (v4 : E .t_ref) (v5 : E .t_object_loc) (v6 : E .t_bool) (v7 : E (.seq .t_value)) : Safe (@F.expr_call_4_4 (@F.res_normal_1 (@F.resvalue_ref_1 v4)) v5 v6 v7) ↔ v4.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "resvalue_ref" [v4.val] (first (inputs "res_normal" [(@F.resvalue_ref_1 v4).val] (first (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_ref_1 v4)).val,v5.val,v6.val,v7.val] h.2)))))), (first (rest (rest (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_ref_1 v4)).val,v5.val,v6.val,v7.val] h.2)))), (first (rest (rest (rest (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_ref_1 v4)).val,v5.val,v6.val,v7.val] h.2)))))⟩
  · rintro ⟨av4, av6, av7⟩
    exact safe (@F.expr_call_4_4 (@F.res_normal_1 (@F.resvalue_ref_1 v4)) v5 v6 v7) (@total_expr_call_4_4 (@F.res_normal_1 (@F.resvalue_ref_1 v4)) v5 v6 v7 (@total_res_normal_1 (@F.resvalue_ref_1 v4) (@total_resvalue_ref_1 v4 av4).2).2 (Witness.total v5 rfl) av6 av7).2

theorem domain_0174 (v0 : E .t_value) (v4 : E .t_ref) (g1 : (holds (F.ref_is_property_1 v4))) : Safe (@F.ref_is_value_2 v4 v0) ↔ v0.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "ref_is_value" [v4.val,v0.val] h.2)))
  · rintro av0
    exact safe (@F.ref_is_value_2 v4 v0) (@total_ref_is_value_2 v4 v0 (first (inputs "ref_is_property" [v4.val] (positive g1))) av0).2

theorem domain_0175 (v5 : E .t_ref) (v6 : E .t_object_loc) (v7 : E .t_bool) (v8 : E (.seq .t_value)) : Safe (@F.expr_call_4_4 (@F.res_normal_1 (@F.resvalue_ref_1 v5)) v6 v7 v8) ↔ v5.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "resvalue_ref" [v5.val] (first (inputs "res_normal" [(@F.resvalue_ref_1 v5).val] (first (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_ref_1 v5)).val,v6.val,v7.val,v8.val] h.2)))))), (first (rest (rest (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_ref_1 v5)).val,v6.val,v7.val,v8.val] h.2)))), (first (rest (rest (rest (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_ref_1 v5)).val,v6.val,v7.val,v8.val] h.2)))))⟩
  · rintro ⟨av5, av7, av8⟩
    exact safe (@F.expr_call_4_4 (@F.res_normal_1 (@F.resvalue_ref_1 v5)) v6 v7 v8) (@total_expr_call_4_4 (@F.res_normal_1 (@F.resvalue_ref_1 v5)) v6 v7 v8 (@total_res_normal_1 (@F.resvalue_ref_1 v5) (@total_resvalue_ref_1 v5 av5).2).2 (Witness.total v6 rfl) av7 av8).2

theorem domain_0176 (v2 : E .t_value) (v3 : E .t_object_loc) (v4 : E .t_bool) (v5 : E (.seq .t_value)) : Safe (@F.expr_call_4_4 (@F.res_normal_1 (@F.resvalue_value_1 v2)) v3 v4 v5) ↔ v2.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "resvalue_value" [v2.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v2).val] (first (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_value_1 v2)).val,v3.val,v4.val,v5.val] h.2)))))), (first (rest (rest (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_value_1 v2)).val,v3.val,v4.val,v5.val] h.2)))), (first (rest (rest (rest (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_value_1 v2)).val,v3.val,v4.val,v5.val] h.2)))))⟩
  · rintro ⟨av2, av4, av5⟩
    exact safe (@F.expr_call_4_4 (@F.res_normal_1 (@F.resvalue_value_1 v2)) v3 v4 v5) (@total_expr_call_4_4 (@F.res_normal_1 (@F.resvalue_value_1 v2)) v3 v4 v5 (@total_res_normal_1 (@F.resvalue_value_1 v2) (@total_resvalue_value_1 v2 av2).2).2 (Witness.total v3 rfl) av4 av5).2

theorem domain_0177 (v1 : E .t_state) (v3 : E .t_bool) (v4 : E (.seq .t_value)) (v5 : E .t_value) : Safe (@F.expr_call_5_4 (show E .t_object_loc from (@F.prealloc_global_eval_0)) v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (rest (inputs "expr_call_5" [(show E .t_object_loc from (@F.prealloc_global_eval_0)).val,v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2))))))), (first (rest (inputs "expr_call_5" [(show E .t_object_loc from (@F.prealloc_global_eval_0)).val,v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2))), (first (rest (rest (inputs "expr_call_5" [(show E .t_object_loc from (@F.prealloc_global_eval_0)).val,v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2)))), (first (inputs "resvalue_value" [v5.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v5).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (rest (inputs "expr_call_5" [(show E .t_object_loc from (@F.prealloc_global_eval_0)).val,v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2))))))))))))⟩
  · rintro ⟨av1, av3, av4, av5⟩
    exact safe (@F.expr_call_5_4 (show E .t_object_loc from (@F.prealloc_global_eval_0)) v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))) (@total_expr_call_5_4 (show E .t_object_loc from (@F.prealloc_global_eval_0)) v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))) (@total_prealloc_global_eval_0).2 av3 av4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v5) (@total_resvalue_value_1 v5 av5).2).2).2).2

theorem domain_0178 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_bool) (v5 : E (.seq .t_value)) (v6 : E .t_value) : Safe (@F.expr_call_5_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)))) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "expr_call_5" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] h.2))))))), (first (rest (inputs "expr_call_5" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] h.2))), (first (rest (rest (inputs "expr_call_5" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] h.2)))), (first (inputs "resvalue_value" [v6.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v6).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "expr_call_5" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] h.2))))))))))))⟩
  · rintro ⟨av1, av4, av5, av6⟩
    exact safe (@F.expr_call_5_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)))) (@total_expr_call_5_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))) (Witness.total v3 rfl) av4 av5 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v6) (@total_resvalue_value_1 v6 av6).2).2).2).2

theorem domain_0179 (v2 : E (.seq .t_string)) (v3 : E .t_funcbody) : Safe (@F.expr_function_3 (@F.None_0 .t_string) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "expr_function" [(@F.None_0 .t_string).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "expr_function" [(@F.None_0 .t_string).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.expr_function_3 (@F.None_0 .t_string) v2 v3) (@total_expr_function_3 (@F.None_0 .t_string) v2 v3 (@total_None_0 .t_string).2 av2 av3).2

theorem domain_0180 (v8 : E .t_string) (v9 : E (.seq .t_string)) (v10 : E .t_funcbody) : Safe (@F.expr_function_3 (@F.Some_1 .t_string v8) v9 v10) ↔ v10.val.ok = true ∧ v8.val.ok = true ∧ v9.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (rest (inputs "expr_function" [(@F.Some_1 .t_string v8).val,v9.val,v10.val] h.2)))), (first (inputs "Some" [v8.val] (first (inputs "expr_function" [(@F.Some_1 .t_string v8).val,v9.val,v10.val] h.2)))), (first (rest (inputs "expr_function" [(@F.Some_1 .t_string v8).val,v9.val,v10.val] h.2)))⟩
  · rintro ⟨av10, av8, av9⟩
    exact safe (@F.expr_function_3 (@F.Some_1 .t_string v8) v9 v10) (@total_expr_function_3 (@F.Some_1 .t_string v8) v9 v10 (@total_Some_1 .t_string v8 av8).2 av9 av10).2

theorem domain_0181 (v0 : E (.seq .t_env_loc)) (v1 : E .t_state) : Safe (@F.sym42 (.seq .t_env_loc) .t_state v0 v1) ↔ v0.val.ok = true ∧ v1.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "," [v0.val,v1.val] h.2)), (first (rest (inputs "," [v0.val,v1.val] h.2)))⟩
  · rintro ⟨av0, av1⟩
    exact safe (@F.sym42 (.seq .t_env_loc) .t_state v0 v1) (@total_sym42 (.seq .t_env_loc) .t_state v0 v1 av0 av1).2

theorem domain_0182 (v2 : E .t_env_loc) (v3 : E (.seq .t_env_loc)) : Safe (@F.sym47 .t_env_loc v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "::" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.sym47 .t_env_loc v2 v3) (@total_sym47 .t_env_loc v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0183 (v0 : E (.seq .t_env_loc)) (v1 : E .t_state) (v2 : E .t_env_loc) (v4 : E .t_env_record) (v6 : E .t_state) (v7 : E .t_execution_ctx) (g1 : ((F.sym42 v0 v1) = (F.lexical_env_alloc_decl_2 v6 (F.execution_ctx_lexical_env_1 v7)))) (i1 : v6.val.ok = true) (i2 : v7.val.ok = true) : Safe (@F.env_record_binds_3 v1 v2 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "env_record_binds" [v1.val,v2.val,v4.val] h.2))))
  · rintro av4
    exact safe (@F.env_record_binds_3 v1 v2 v4) (@total_env_record_binds_3 v1 v2 v4 (first (rest (inputs "," [v0.val,v1.val] (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v6 (Stored.stateFits v6 i1); exact (@total_lexical_env_alloc_decl_2 v6 (@F.execution_ctx_lexical_env_1 v7) i1 (by exact (@total_execution_ctx_lexical_env_1 v7 i2 (by rw [widthContext v7 (Stored.contextFits v7 i2)]; decide)).2) (by rw [widthState v6 (Stored.stateFits v6 i1)]; decide) w_0_0 w_0_1).2))))) (Witness.total v2 rfl) av4).2

theorem domain_0184 (v2 : E .t_state) (v4 : E .t_string) (v5 : E (.seq .t_string)) (v6 : E .t_funcbody) (v7 : E .t_env_loc) (v8 : E (.seq .t_env_loc)) : Safe (@F.expr_function_1_6 v4 v5 v6 v7 v8 (@F.out_void_1 v2)) ↔ v2.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_void" [v2.val] (first (rest (rest (rest (rest (rest (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] h.2))))))))), (first (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] h.2)), (first (rest (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] h.2))), (first (rest (rest (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] h.2)))), (first (rest (rest (rest (rest (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] h.2))))))⟩
  · rintro ⟨av2, av4, av5, av6, av8⟩
    exact safe (@F.expr_function_1_6 v4 v5 v6 v7 v8 (@F.out_void_1 v2)) (@total_expr_function_1_6 v4 v5 v6 v7 v8 (@F.out_void_1 v2) av4 av5 av6 (Witness.total v7 rfl) av8 (@total_out_void_1 v2 av2).2).2

theorem domain_0185 (v2 : E .t_state) (v4 : E .t_string) (v5 : E .t_env_loc) (v6 : E .t_object_loc) : Safe (@F.expr_function_2_3 v4 v5 (@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6))))) ↔ v2.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v2.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6))).val] (first (rest (rest (inputs "expr_function_2" [v4.val,v5.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6)))).val] h.2)))))), (first (inputs "expr_function_2" [v4.val,v5.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6)))).val] h.2))⟩
  · rintro ⟨av2, av4⟩
    exact safe (@F.expr_function_2_3 v4 v5 (@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6))))) (@total_expr_function_2_3 v4 v5 (@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6)))) av4 (Witness.total v5 rfl) (@total_out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6))) av2 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6)) (@total_resvalue_value_1 (@F.value_object_1 v6) (@total_value_object_1 v6 (Witness.total v6 rfl)).2).2).2).2).2

theorem domain_0186 (v1 : E .t_state) (v3 : E .t_object_loc) : Safe (@F.expr_function_3_2 v3 (@F.out_void_1 v1)) ↔ v1.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "out_void" [v1.val] (first (rest (inputs "expr_function_3" [v3.val,(@F.out_void_1 v1).val] h.2)))))
  · rintro av1
    exact safe (@F.expr_function_3_2 v3 (@F.out_void_1 v1)) (@total_expr_function_3_2 v3 (@F.out_void_1 v1) (Witness.total v3 rfl) (@total_out_void_1 v1 av1).2).2

theorem domain_0187 (v2 : E .t_unary_op) (v3 : E .t_expr) : Safe (@F.expr_unary_op_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "expr_unary_op" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.expr_unary_op_2 v2 v3) (@total_expr_unary_op_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0188 (v1 : E .t_state) (v3 : E .t_resvalue) (v4 : E .t_unary_op) : Safe (@F.expr_prepost_1_2 v4 (@F.out_ter_2 v1 (@F.res_normal_1 v3))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (rest (inputs "expr_prepost_1" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] h.2))))), (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (rest (inputs "expr_prepost_1" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] h.2))))))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.expr_prepost_1_2 v4 (@F.out_ter_2 v1 (@F.res_normal_1 v3))) (@total_expr_prepost_1_2 v4 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (Witness.total v4 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 v3) av1 (@total_res_normal_1 v3 av3).2).2).2

theorem domain_0189 (v1 : E .t_state) (v3 : E .t_resvalue) (v4 : E .t_unary_op) (v5 : E .t_value) : Safe (@F.expr_prepost_2_3 v4 (@F.res_normal_1 v3) (@F.ret_2 .t_value v1 v5)) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "expr_prepost_2" [v4.val,(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val] h.2)))))), (first (inputs "res_normal" [v3.val] (first (rest (inputs "expr_prepost_2" [v4.val,(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val] h.2))))), (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "expr_prepost_2" [v4.val,(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val] h.2)))))))⟩
  · rintro ⟨av1, av3, av5⟩
    exact safe (@F.expr_prepost_2_3 v4 (@F.res_normal_1 v3) (@F.ret_2 .t_value v1 v5)) (@total_expr_prepost_2_3 v4 (@F.res_normal_1 v3) (@F.ret_2 .t_value v1 v5) (Witness.total v4 rfl) (@total_res_normal_1 v3 av3).2 (@total_ret_2 .t_value v1 v5 av1 av5).2).2

theorem domain_0190 (v1 : E .t_state) (v3 : E .t_resvalue) (v4 : E .t_unary_op) (v8 : E .t_number) : Safe (@F.expr_prepost_3_3 v4 (@F.res_normal_1 v3) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8)))))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8)))).val] (first (rest (rest (inputs "expr_prepost_3" [v4.val,(@F.res_normal_1 v3).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8))))).val] h.2)))))), (first (inputs "res_normal" [v3.val] (first (rest (inputs "expr_prepost_3" [v4.val,(@F.res_normal_1 v3).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8))))).val] h.2))))), (first (inputs "prim_number" [v8.val] (first (inputs "value_prim" [(@F.prim_number_1 v8).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v8)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8)))).val] (first (rest (rest (inputs "expr_prepost_3" [v4.val,(@F.res_normal_1 v3).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8))))).val] h.2)))))))))))))))⟩
  · rintro ⟨av1, av3, av8⟩
    exact safe (@F.expr_prepost_3_3 v4 (@F.res_normal_1 v3) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8)))))) (@total_expr_prepost_3_3 v4 (@F.res_normal_1 v3) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8))))) (Witness.total v4 rfl) (@total_res_normal_1 v3 av3).2 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8)) (@total_value_prim_1 (@F.prim_number_1 v8) (@total_prim_number_1 v8 av8).2).2).2).2).2).2

theorem domain_0191 (v4 : E .t_unary_op) (v5 : E .t_unary) (v6 : E .t_bool) : Safe (@F.prepost_op_3 v4 v5 v6) ↔ v6.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "prepost_op" [v4.val,v5.val,v6.val] h.2))))
  · rintro av6
    exact safe (@F.prepost_op_3 v4 v5 v6) (@total_prepost_op_3 v4 v5 v6 (Witness.total v4 rfl) (Witness.total v5 rfl) av6).2

theorem domain_0192 (v1 : E .t_state) (v3 : E .t_value) : Safe (@F.expr_prepost_4_2 v3 (@F.out_void_1 v1)) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_void" [v1.val] (first (rest (inputs "expr_prepost_4" [v3.val,(@F.out_void_1 v1).val] h.2))))), (first (inputs "expr_prepost_4" [v3.val,(@F.out_void_1 v1).val] h.2))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.expr_prepost_4_2 v3 (@F.out_void_1 v1)) (@total_expr_prepost_4_2 v3 (@F.out_void_1 v1) av3 (@total_out_void_1 v1 av1).2).2

theorem domain_0193 (v1 : E .t_state) (v3 : E .t_unary_op) (v4 : E .t_value) : Safe (@F.expr_unary_op_1_2 v3 (@F.ret_2 .t_value v1 v4)) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_unary_op_1" [v3.val,(@F.ret_2 .t_value v1 v4).val] h.2))))), (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_unary_op_1" [v3.val,(@F.ret_2 .t_value v1 v4).val] h.2))))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.expr_unary_op_1_2 v3 (@F.ret_2 .t_value v1 v4)) (@total_expr_unary_op_1_2 v3 (@F.ret_2 .t_value v1 v4) (Witness.total v3 rfl) (@total_ret_2 .t_value v1 v4 av1 av4).2).2

theorem domain_0194 (v2 : E .t_expr) : Safe (@F.expr_unary_op_2 (@F.unary_op_delete_0) v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "expr_unary_op" [(@F.unary_op_delete_0).val,v2.val] h.2)))
  · rintro av2
    exact safe (@F.expr_unary_op_2 (@F.unary_op_delete_0) v2) (@total_expr_unary_op_2 (@F.unary_op_delete_0) v2 (@total_unary_op_delete_0).2 av2).2

theorem domain_0195 (v1 : E .t_state) (v3 : E .t_resvalue) : Safe (@F.expr_delete_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 v3))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_delete_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] h.2)))), (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_delete_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] h.2)))))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.expr_delete_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 v3))) (@total_expr_delete_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@total_out_ter_2 v1 (@F.res_normal_1 v3) av1 (@total_res_normal_1 v3 av3).2).2).2

theorem domain_0196 (v1 : E .t_state) (v3 : E .t_ref) : Safe (@F.expr_delete_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_ref_1 v3)).val] (first (inputs "expr_delete_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val] h.2)))), (first (inputs "resvalue_ref" [v3.val] (first (inputs "res_normal" [(@F.resvalue_ref_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_ref_1 v3)).val] (first (inputs "expr_delete_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val] h.2)))))))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.expr_delete_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)))) (@total_expr_delete_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)) av1 (@total_res_normal_1 (@F.resvalue_ref_1 v3) (@total_resvalue_ref_1 v3 av3).2).2).2).2

theorem domain_0197 (v2 : E .t_ref) : Safe (@F.expr_delete_2_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "expr_delete_2" [v2.val] h.2))
  · rintro av2
    exact safe (@F.expr_delete_2_1 v2) (@total_expr_delete_2_1 v2 av2).2

theorem domain_0198 (v4 : E .t_value) : Safe (@F.ref_base_type_value_1 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "ref_base_type_value" [v4.val] h.2))
  · rintro av4
    exact safe (@F.ref_base_type_value_1 v4) (@total_ref_base_type_value_1 v4 av4).2

theorem domain_0199 (v1 : E .t_state) (v3 : E .t_ref) (v4 : E .t_object_loc) : Safe (@F.expr_delete_3_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))).val] (first (rest (inputs "expr_delete_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] h.2))))), (first (inputs "expr_delete_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] h.2))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.expr_delete_3_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))))) (@total_expr_delete_3_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))) av3 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)) (@total_resvalue_value_1 (@F.value_object_1 v4) (@total_value_object_1 v4 (Witness.total v4 rfl)).2).2).2).2).2

theorem domain_0200 (v2 : E .t_ref) (v3 : E .t_env_loc) : Safe (@F.expr_delete_4_2 v2 v3) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "expr_delete_4" [v2.val,v3.val] h.2))
  · rintro av2
    exact safe (@F.expr_delete_4_2 v2 v3) (@total_expr_delete_4_2 v2 v3 av2 (Witness.total v3 rfl)).2

theorem domain_0201 (v2 : E .t_value) : Safe (@F.expr_unary_op_2_2 (@F.unary_op_void_0) v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "expr_unary_op_2" [(@F.unary_op_void_0).val,v2.val] h.2)))
  · rintro av2
    exact safe (@F.expr_unary_op_2_2 (@F.unary_op_void_0) v2) (@total_expr_unary_op_2_2 (@F.unary_op_void_0) v2 (@total_unary_op_void_0).2 av2).2

theorem domain_0202 (v2 : E .t_expr) : Safe (@F.expr_unary_op_2 (@F.unary_op_typeof_0) v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "expr_unary_op" [(@F.unary_op_typeof_0).val,v2.val] h.2)))
  · rintro av2
    exact safe (@F.expr_unary_op_2 (@F.unary_op_typeof_0) v2) (@total_expr_unary_op_2 (@F.unary_op_typeof_0) v2 (@total_unary_op_typeof_0).2 av2).2

theorem domain_0203 (v1 : E .t_state) (v3 : E .t_value) : Safe (@F.expr_typeof_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "expr_typeof_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] h.2)))), (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "expr_typeof_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] h.2)))))))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.expr_typeof_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))) (@total_expr_typeof_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 av3).2).2).2).2

theorem domain_0204 (v1 : E .t_state) (v2 : E .t_ref) : Safe (@F.expr_typeof_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v2)))) ↔ v1.val.ok = true ∧ v2.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_ref_1 v2)).val] (first (inputs "expr_typeof_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v2))).val] h.2)))), (first (inputs "resvalue_ref" [v2.val] (first (inputs "res_normal" [(@F.resvalue_ref_1 v2).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_ref_1 v2)).val] (first (inputs "expr_typeof_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v2))).val] h.2)))))))))⟩
  · rintro ⟨av1, av2⟩
    exact safe (@F.expr_typeof_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v2)))) (@total_expr_typeof_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v2))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v2)) av1 (@total_res_normal_1 (@F.resvalue_ref_1 v2) (@total_resvalue_ref_1 v2 av2).2).2).2).2

theorem domain_0205 (v1 : E .t_state) (v3 : E .t_ref) : Safe (@F.expr_typeof_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_ref_1 v3)).val] (first (inputs "expr_typeof_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val] h.2)))), (first (inputs "resvalue_ref" [v3.val] (first (inputs "res_normal" [(@F.resvalue_ref_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_ref_1 v3)).val] (first (inputs "expr_typeof_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val] h.2)))))))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.expr_typeof_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)))) (@total_expr_typeof_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)) av1 (@total_res_normal_1 (@F.resvalue_ref_1 v3) (@total_resvalue_ref_1 v3 av3).2).2).2).2

theorem domain_0206 (v1 : E .t_state) (v4 : E .t_value) : Safe (@F.expr_typeof_2_1 (@F.ret_2 .t_value v1 v4)) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v4.val] (first (inputs "expr_typeof_2" [(@F.ret_2 .t_value v1 v4).val] h.2)))), (first (rest (inputs "ret" [v1.val,v4.val] (first (inputs "expr_typeof_2" [(@F.ret_2 .t_value v1 v4).val] h.2)))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.expr_typeof_2_1 (@F.ret_2 .t_value v1 v4)) (@total_expr_typeof_2_1 (@F.ret_2 .t_value v1 v4) (@total_ret_2 .t_value v1 v4 av1 av4).2).2

theorem domain_0207 (v2 : E .t_value) : Safe (@F.expr_unary_op_2_2 (@F.unary_op_add_0) v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "expr_unary_op_2" [(@F.unary_op_add_0).val,v2.val] h.2)))
  · rintro av2
    exact safe (@F.expr_unary_op_2_2 (@F.unary_op_add_0) v2) (@total_expr_unary_op_2_2 (@F.unary_op_add_0) v2 (@total_unary_op_add_0).2 av2).2

theorem domain_0208 (v2 : E .t_value) : Safe (@F.expr_unary_op_2_2 (@F.unary_op_neg_0) v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "expr_unary_op_2" [(@F.unary_op_neg_0).val,v2.val] h.2)))
  · rintro av2
    exact safe (@F.expr_unary_op_2_2 (@F.unary_op_neg_0) v2) (@total_expr_unary_op_2_2 (@F.unary_op_neg_0) v2 (@total_unary_op_neg_0).2 av2).2

theorem domain_0209 (v1 : E .t_state) (v3 : E .t_number) : Safe (@F.expr_unary_op_neg_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "expr_unary_op_neg_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] h.2)))), (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "expr_unary_op_neg_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] h.2)))))))))))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.expr_unary_op_neg_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))))) (@total_expr_unary_op_neg_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)) (@total_value_prim_1 (@F.prim_number_1 v3) (@total_prim_number_1 v3 av3).2).2).2).2).2).2

theorem domain_0210 (v2 : E .t_value) : Safe (@F.expr_unary_op_2_2 (@F.unary_op_bitwise_not_0) v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "expr_unary_op_2" [(@F.unary_op_bitwise_not_0).val,v2.val] h.2)))
  · rintro av2
    exact safe (@F.expr_unary_op_2_2 (@F.unary_op_bitwise_not_0) v2) (@total_expr_unary_op_2_2 (@F.unary_op_bitwise_not_0) v2 (@total_unary_op_bitwise_not_0).2 av2).2

theorem domain_0211 (v1 : E .t_state) (v3 : E .t_int) : Safe (@F.expr_unary_op_bitwise_not_1_1 (@F.ret_2 .t_int v1 v3)) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v3.val] (first (inputs "expr_unary_op_bitwise_not_1" [(@F.ret_2 .t_int v1 v3).val] h.2)))), (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "expr_unary_op_bitwise_not_1" [(@F.ret_2 .t_int v1 v3).val] h.2)))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.expr_unary_op_bitwise_not_1_1 (@F.ret_2 .t_int v1 v3)) (@total_expr_unary_op_bitwise_not_1_1 (@F.ret_2 .t_int v1 v3) (@total_ret_2 .t_int v1 v3 av1 av3).2).2

theorem domain_0212 (v2 : E .t_value) : Safe (@F.expr_unary_op_2_2 (@F.unary_op_not_0) v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "expr_unary_op_2" [(@F.unary_op_not_0).val,v2.val] h.2)))
  · rintro av2
    exact safe (@F.expr_unary_op_2_2 (@F.unary_op_not_0) v2) (@total_expr_unary_op_2_2 (@F.unary_op_not_0) v2 (@total_unary_op_not_0).2 av2).2

theorem domain_0213 (v1 : E .t_state) (v3 : E .t_bool) : Safe (@F.expr_unary_op_not_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))).val] (first (inputs "expr_unary_op_not_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] h.2)))), (first (inputs "prim_bool" [v3.val] (first (inputs "value_prim" [(@F.prim_bool_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))).val] (first (inputs "expr_unary_op_not_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] h.2)))))))))))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.expr_unary_op_not_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))))) (@total_expr_unary_op_not_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)) (@total_value_prim_1 (@F.prim_bool_1 v3) (@total_prim_bool_1 v3 av3).2).2).2).2).2).2

theorem domain_0214 (v2 : E .t_binary_op) (v3 : E .t_expr) (v4 : E .t_expr) : Safe (@F.expr_binary_op_3 v3 v2 v4) ↔ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "expr_binary_op" [v3.val,v2.val,v4.val] h.2)), (first (rest (rest (inputs "expr_binary_op" [v3.val,v2.val,v4.val] h.2))))⟩
  · rintro ⟨av3, av4⟩
    exact safe (@F.expr_binary_op_3 v3 v2 v4) (@total_expr_binary_op_3 v3 v2 v4 av3 (Witness.total v2 rfl) av4).2

theorem domain_0215 (v1 : E .t_state) (v3 : E .t_binary_op) (v4 : E .t_value) (v5 : E .t_expr) : Safe (@F.expr_binary_op_1_3 v3 (@F.ret_2 .t_value v1 v4) v5) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_binary_op_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val] h.2))))), (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_binary_op_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val] h.2)))))), (first (rest (rest (inputs "expr_binary_op_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val] h.2))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.expr_binary_op_1_3 v3 (@F.ret_2 .t_value v1 v4) v5) (@total_expr_binary_op_1_3 v3 (@F.ret_2 .t_value v1 v4) v5 (Witness.total v3 rfl) (@total_ret_2 .t_value v1 v4 av1 av4).2 av5).2

theorem domain_0216 (v1 : E .t_state) (v3 : E .t_binary_op) (v4 : E .t_value) (v5 : E .t_value) : Safe (@F.expr_binary_op_2_3 v3 v4 (@F.ret_2 .t_value v1 v5)) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "expr_binary_op_2" [v3.val,v4.val,(@F.ret_2 .t_value v1 v5).val] h.2)))))), (first (rest (inputs "expr_binary_op_2" [v3.val,v4.val,(@F.ret_2 .t_value v1 v5).val] h.2))), (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "expr_binary_op_2" [v3.val,v4.val,(@F.ret_2 .t_value v1 v5).val] h.2)))))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.expr_binary_op_2_3 v3 v4 (@F.ret_2 .t_value v1 v5)) (@total_expr_binary_op_2_3 v3 v4 (@F.ret_2 .t_value v1 v5) (Witness.total v3 rfl) av4 (@total_ret_2 .t_value v1 v5 av1 av5).2).2

theorem domain_0217 (v2 : E .t_value) (v3 : E .t_value) : Safe (@F.expr_binary_op_3_3 (@F.binary_op_add_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "expr_binary_op_3" [(@F.binary_op_add_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_add_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.expr_binary_op_3_3 (@F.binary_op_add_0) v2 v3) (@total_expr_binary_op_3_3 (@F.binary_op_add_0) v2 v3 (@total_binary_op_add_0).2 av2 av3).2

theorem domain_0218 (v1 : E .t_state) (v3 : E .t_value) (v4 : E .t_value) : Safe (@F.expr_binary_op_add_1_1 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value v3 v4).val] (first (inputs "expr_binary_op_add_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4)).val] h.2)))), (first (inputs "," [v3.val,v4.val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value v3 v4).val] (first (inputs "expr_binary_op_add_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4)).val] h.2))))))), (first (rest (inputs "," [v3.val,v4.val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value v3 v4).val] (first (inputs "expr_binary_op_add_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4)).val] h.2))))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.expr_binary_op_add_1_1 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4))) (@total_expr_binary_op_add_1_1 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4)) (@total_ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4) av1 (@total_sym42 .t_value .t_value v3 v4 av3 av4).2).2).2

theorem domain_0219 (v1 : E .t_state) (v3 : E .t_string) (v4 : E .t_string) : Safe (@F.expr_binary_op_add_string_1_1 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4))))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (inputs "expr_binary_op_add_string_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4)))).val] h.2)))), (first (inputs "prim_string" [v3.val] (first (inputs "value_prim" [(@F.prim_string_1 v3).val] (first (inputs "," [(@F.value_prim_1 (@F.prim_string_1 v3)).val,(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (inputs "expr_binary_op_add_string_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4)))).val] h.2))))))))))), (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (rest (inputs "," [(@F.value_prim_1 (@F.prim_string_1 v3)).val,(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (inputs "expr_binary_op_add_string_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4)))).val] h.2))))))))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.expr_binary_op_add_string_1_1 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4))))) (@total_expr_binary_op_add_string_1_1 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4)))) (@total_ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4))) av1 (@total_sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4)) (@total_value_prim_1 (@F.prim_string_1 v3) (@total_prim_string_1 v3 av3).2).2 (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 av4).2).2).2).2).2

theorem domain_0220 (v2 : E .t_binary_op) (v4 : E .t_value) (v5 : E .t_value) : Safe (@F.expr_binary_op_3_3 v2 v4 v5) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "expr_binary_op_3" [v2.val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "expr_binary_op_3" [v2.val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.expr_binary_op_3_3 v2 v4 v5) (@total_expr_binary_op_3_3 v2 v4 v5 (Witness.total v2 rfl) av4 av5).2

theorem domain_0221 (v1 : E .t_state) (v3 : E .t_math) (v5 : E .t_number) (v6 : E .t_number) : Safe (@F.expr_puremath_op_1_2 v3 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6))))) ↔ v1.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6))).val] (first (rest (inputs "expr_puremath_op_1" [v3.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6)))).val] h.2))))), (first (inputs "prim_number" [v5.val] (first (inputs "value_prim" [(@F.prim_number_1 v5).val] (first (inputs "," [(@F.value_prim_1 (@F.prim_number_1 v5)).val,(@F.value_prim_1 (@F.prim_number_1 v6)).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6))).val] (first (rest (inputs "expr_puremath_op_1" [v3.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6)))).val] h.2)))))))))))), (first (inputs "prim_number" [v6.val] (first (inputs "value_prim" [(@F.prim_number_1 v6).val] (first (rest (inputs "," [(@F.value_prim_1 (@F.prim_number_1 v5)).val,(@F.value_prim_1 (@F.prim_number_1 v6)).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6))).val] (first (rest (inputs "expr_puremath_op_1" [v3.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6)))).val] h.2)))))))))))))⟩
  · rintro ⟨av1, av5, av6⟩
    exact safe (@F.expr_puremath_op_1_2 v3 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6))))) (@total_expr_puremath_op_1_2 v3 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6)))) (Witness.total v3 rfl) (@total_ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6))) av1 (@total_sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6)) (@total_value_prim_1 (@F.prim_number_1 v5) (@total_prim_number_1 v5 av5).2).2 (@total_value_prim_1 (@F.prim_number_1 v6) (@total_prim_number_1 v6 av6).2).2).2).2).2

theorem domain_0222 (v3 : E .t_binary_op) (v6 : E .t_value) (v7 : E .t_value) : Safe (@F.expr_binary_op_3_3 v3 v6 v7) ↔ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "expr_binary_op_3" [v3.val,v6.val,v7.val] h.2))), (first (rest (rest (inputs "expr_binary_op_3" [v3.val,v6.val,v7.val] h.2))))⟩
  · rintro ⟨av6, av7⟩
    exact safe (@F.expr_binary_op_3_3 v3 v6 v7) (@total_expr_binary_op_3_3 v3 v6 v7 (Witness.total v3 rfl) av6 av7).2

theorem domain_0223 (v0 : E .t_bool) (v3 : E .t_binary_op) (v4 : E .t_bits) : Safe (@F.shift_op_3 v3 v0 v4) ↔ v0.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "shift_op" [v3.val,v0.val,v4.val] h.2)))
  · rintro av0
    exact safe (@F.shift_op_3 v3 v0 v4) (@total_shift_op_3 v3 v0 v4 (Witness.total v3 rfl) av0 (Witness.total v4 rfl)).2

theorem domain_0224 (v1 : E .t_state) (v3 : E .t_bits) (v4 : E .t_int) (v5 : E .t_value) : Safe (@F.expr_shift_op_1_3 v3 (@F.ret_2 .t_int v1 v4) v5) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_shift_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] h.2))))), (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_shift_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] h.2)))))), (first (rest (rest (inputs "expr_shift_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] h.2))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.expr_shift_op_1_3 v3 (@F.ret_2 .t_int v1 v4) v5) (@total_expr_shift_op_1_3 v3 (@F.ret_2 .t_int v1 v4) v5 (Witness.total v3 rfl) (@total_ret_2 .t_int v1 v4 av1 av4).2 av5).2

theorem domain_0225 (v1 : E .t_state) (v3 : E .t_int) (v4 : E .t_int) (v5 : E .t_bits) : Safe (@F.expr_shift_op_2_3 v5 v3 (@F.ret_2 .t_int v1 v4)) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (rest (inputs "expr_shift_op_2" [v5.val,v3.val,(@F.ret_2 .t_int v1 v4).val] h.2)))))), (first (rest (inputs "expr_shift_op_2" [v5.val,v3.val,(@F.ret_2 .t_int v1 v4).val] h.2))), (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (rest (inputs "expr_shift_op_2" [v5.val,v3.val,(@F.ret_2 .t_int v1 v4).val] h.2)))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.expr_shift_op_2_3 v5 v3 (@F.ret_2 .t_int v1 v4)) (@total_expr_shift_op_2_3 v5 v3 (@F.ret_2 .t_int v1 v4) (Witness.total v5 rfl) av3 (@total_ret_2 .t_int v1 v4 av1 av4).2).2

theorem domain_0226 (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_binary_op) : Safe (@F.expr_binary_op_3_3 v4 v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "expr_binary_op_3" [v4.val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "expr_binary_op_3" [v4.val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.expr_binary_op_3_3 v4 v2 v3) (@total_expr_binary_op_3_3 v4 v2 v3 (Witness.total v4 rfl) av2 av3).2

theorem domain_0227 (v4 : E .t_binary_op) (v5 : E .t_bool) (v6 : E .t_bool) : Safe (@F.inequality_op_3 v4 v5 v6) ↔ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "inequality_op" [v4.val,v5.val,v6.val] h.2))), (first (rest (rest (inputs "inequality_op" [v4.val,v5.val,v6.val] h.2))))⟩
  · rintro ⟨av5, av6⟩
    exact safe (@F.inequality_op_3 v4 v5 v6) (@total_inequality_op_3 v4 v5 v6 (Witness.total v4 rfl) av5 av6).2

theorem domain_0228 (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_bool) (v5 : E .t_bool) : Safe (@F.expr_inequality_op_1_4 v4 v5 v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (rest (inputs "expr_inequality_op_1" [v4.val,v5.val,v2.val,v3.val] h.2)))), (first (rest (rest (rest (inputs "expr_inequality_op_1" [v4.val,v5.val,v2.val,v3.val] h.2))))), (first (inputs "expr_inequality_op_1" [v4.val,v5.val,v2.val,v3.val] h.2)), (first (rest (inputs "expr_inequality_op_1" [v4.val,v5.val,v2.val,v3.val] h.2)))⟩
  · rintro ⟨av2, av3, av4, av5⟩
    exact safe (@F.expr_inequality_op_1_4 v4 v5 v2 v3) (@total_expr_inequality_op_1_4 v4 v5 v2 v3 av4 av5 av2 av3).2

theorem domain_0229 (v1 : E .t_state) (v3 : E .t_prim) (v4 : E .t_prim) (v9 : E .t_bool) (v10 : E .t_bool) : Safe (@F.expr_inequality_op_2_3 v9 v10 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)))) ↔ v1.val.ok = true ∧ v10.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v9.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] h.2)))))), (first (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] h.2))), (first (inputs "value_prim" [v3.val] (first (inputs "," [(@F.value_prim_1 v3).val,(@F.value_prim_1 v4).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] h.2))))))))))), (first (inputs "value_prim" [v4.val] (first (rest (inputs "," [(@F.value_prim_1 v3).val,(@F.value_prim_1 v4).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] h.2)))))))))))), (first (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] h.2))⟩
  · rintro ⟨av1, av10, av3, av4, av9⟩
    exact safe (@F.expr_inequality_op_2_3 v9 v10 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)))) (@total_expr_inequality_op_2_3 v9 v10 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))) av9 av10 (@total_ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)) av1 (@total_sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4) (@total_value_prim_1 v3 av3).2 (@total_value_prim_1 v4 av4).2).2).2).2

theorem domain_0230 (v5 : E .t_prim) (v6 : E .t_prim) : Safe (@F.sym42 .t_prim .t_prim v5 v6) ↔ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "," [v5.val,v6.val] h.2)), (first (rest (inputs "," [v5.val,v6.val] h.2)))⟩
  · rintro ⟨av5, av6⟩
    exact safe (@F.sym42 .t_prim .t_prim v5 v6) (@total_sym42 .t_prim .t_prim v5 v6 av5 av6).2

theorem domain_0231 (v2 : E .t_value) (v3 : E .t_value) : Safe (@F.expr_binary_op_3_3 (@F.binary_op_instanceof_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "expr_binary_op_3" [(@F.binary_op_instanceof_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_instanceof_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.expr_binary_op_3_3 (@F.binary_op_instanceof_0) v2 v3) (@total_expr_binary_op_3_3 (@F.binary_op_instanceof_0) v2 v3 (@total_binary_op_instanceof_0).2 av2 av3).2

theorem domain_0232 (v2 : E .t_value) (v3 : E .t_object_loc) : Safe (@F.expr_binary_op_3_3 (@F.binary_op_instanceof_0) v2 (@F.value_object_1 v3)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "expr_binary_op_3" [(@F.binary_op_instanceof_0).val,v2.val,(@F.value_object_1 v3).val] h.2)))
  · rintro av2
    exact safe (@F.expr_binary_op_3_3 (@F.binary_op_instanceof_0) v2 (@F.value_object_1 v3)) (@total_expr_binary_op_3_3 (@F.binary_op_instanceof_0) v2 (@F.value_object_1 v3) (@total_binary_op_instanceof_0).2 av2 (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2

theorem domain_0233 (v2 : E .t_value) (v3 : E .t_value) : Safe (@F.expr_binary_op_3_3 (@F.binary_op_in_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "expr_binary_op_3" [(@F.binary_op_in_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_in_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.expr_binary_op_3_3 (@F.binary_op_in_0) v2 v3) (@total_expr_binary_op_3_3 (@F.binary_op_in_0) v2 v3 (@total_binary_op_in_0).2 av2 av3).2

theorem domain_0234 (v2 : E .t_value) (v3 : E .t_object_loc) : Safe (@F.expr_binary_op_3_3 (@F.binary_op_in_0) v2 (@F.value_object_1 v3)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "expr_binary_op_3" [(@F.binary_op_in_0).val,v2.val,(@F.value_object_1 v3).val] h.2)))
  · rintro av2
    exact safe (@F.expr_binary_op_3_3 (@F.binary_op_in_0) v2 (@F.value_object_1 v3)) (@total_expr_binary_op_3_3 (@F.binary_op_in_0) v2 (@F.value_object_1 v3) (@total_binary_op_in_0).2 av2 (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2

theorem domain_0235 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) : Safe (@F.expr_binary_op_in_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "expr_binary_op_in_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2))))), (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "expr_binary_op_in_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2))))))))))))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.expr_binary_op_in_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))) (@total_expr_binary_op_in_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) (Witness.total v3 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 av4).2).2).2).2).2).2

theorem domain_0236 (v2 : E .t_value) (v3 : E .t_value) : Safe (@F.expr_binary_op_3_3 (@F.binary_op_equal_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "expr_binary_op_3" [(@F.binary_op_equal_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_equal_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.expr_binary_op_3_3 (@F.binary_op_equal_0) v2 v3) (@total_expr_binary_op_3_3 (@F.binary_op_equal_0) v2 v3 (@total_binary_op_equal_0).2 av2 av3).2

theorem domain_0237 (v2 : E .t_value) (v3 : E .t_value) : Safe (@F.expr_binary_op_3_3 (@F.binary_op_disequal_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "expr_binary_op_3" [(@F.binary_op_disequal_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_disequal_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.expr_binary_op_3_3 (@F.binary_op_disequal_0) v2 v3) (@total_expr_binary_op_3_3 (@F.binary_op_disequal_0) v2 v3 (@total_binary_op_disequal_0).2 av2 av3).2

theorem domain_0238 (v1 : E .t_state) (v3 : E .t_bool) : Safe (@F.expr_binary_op_disequal_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))).val] (first (inputs "expr_binary_op_disequal_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] h.2)))), (first (inputs "prim_bool" [v3.val] (first (inputs "value_prim" [(@F.prim_bool_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))).val] (first (inputs "expr_binary_op_disequal_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] h.2)))))))))))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.expr_binary_op_disequal_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))))) (@total_expr_binary_op_disequal_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)) (@total_value_prim_1 (@F.prim_bool_1 v3) (@total_prim_bool_1 v3 av3).2).2).2).2).2).2

theorem domain_0239 (v2 : E .t_value) (v3 : E .t_value) : Safe (@F.spec_equal_2 v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "spec_equal" [v2.val,v3.val] h.2)), (first (rest (inputs "spec_equal" [v2.val,v3.val] h.2)))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_equal_2 v2 v3) (@total_spec_equal_2 v2 v3 av2 av3).2

theorem domain_0240 (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_type) : Safe (@F.spec_equal_1_4 v4 v4 v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (rest (inputs "spec_equal_1" [v4.val,v4.val,v2.val,v3.val] h.2)))), (first (rest (rest (rest (inputs "spec_equal_1" [v4.val,v4.val,v2.val,v3.val] h.2))))), (first (inputs "spec_equal_1" [v4.val,v4.val,v2.val,v3.val] h.2))⟩
  · rintro ⟨av2, av3, av4⟩
    exact safe (@F.spec_equal_1_4 v4 v4 v2 v3) (@total_spec_equal_1_4 v4 v4 v2 v3 av4 av4 av2 av3).2

theorem domain_0241 (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_type) (v5 : E .t_type) : Safe (@F.spec_equal_1_4 v4 v5 v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] h.2)))), (first (rest (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] h.2))))), (first (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] h.2)), (first (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] h.2)))⟩
  · rintro ⟨av2, av3, av4, av5⟩
    exact safe (@F.spec_equal_1_4 v4 v5 v2 v3) (@total_spec_equal_1_4 v4 v5 v2 v3 av4 av5 av2 av3).2

theorem domain_0242 (v2 : E .t_bool) : Safe (@F.spec_equal_2_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_equal_2" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_equal_2_1 v2) (@total_spec_equal_2_1 v2 av2).2

theorem domain_0243 (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_conv) : Safe (@F.spec_equal_3_3 v2 v4 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "spec_equal_3" [v2.val,v4.val,v3.val] h.2)), (first (rest (rest (inputs "spec_equal_3" [v2.val,v4.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_equal_3_3 v2 v4 v3) (@total_spec_equal_3_3 v2 v4 v3 av2 (Witness.total v4 rfl) av3).2

theorem domain_0244 (v1 : E .t_state) (v3 : E .t_value) (v4 : E .t_value) : Safe (@F.spec_equal_4_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_equal_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2))))), (first (inputs "spec_equal_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2)), (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_equal_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2))))))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.spec_equal_4_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))) (@total_spec_equal_4_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) av3 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v4) (@total_resvalue_value_1 v4 av4).2).2).2).2

theorem domain_0245 (v2 : E .t_value) (v3 : E .t_value) : Safe (@F.expr_binary_op_3_3 (@F.binary_op_strict_equal_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "expr_binary_op_3" [(@F.binary_op_strict_equal_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_strict_equal_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.expr_binary_op_3_3 (@F.binary_op_strict_equal_0) v2 v3) (@total_expr_binary_op_3_3 (@F.binary_op_strict_equal_0) v2 v3 (@total_binary_op_strict_equal_0).2 av2 av3).2

theorem domain_0246 (v2 : E .t_value) (v3 : E .t_value) : Safe (@F.expr_binary_op_3_3 (@F.binary_op_strict_disequal_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "expr_binary_op_3" [(@F.binary_op_strict_disequal_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_strict_disequal_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.expr_binary_op_3_3 (@F.binary_op_strict_disequal_0) v2 v3) (@total_expr_binary_op_3_3 (@F.binary_op_strict_disequal_0) v2 v3 (@total_binary_op_strict_disequal_0).2 av2 av3).2

theorem domain_0247 (v1 : E .t_state) (v3 : E .t_bits) (v4 : E .t_int) (v5 : E .t_value) : Safe (@F.expr_bitwise_op_1_3 v3 (@F.ret_2 .t_int v1 v4) v5) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_bitwise_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] h.2))))), (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_bitwise_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] h.2)))))), (first (rest (rest (inputs "expr_bitwise_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] h.2))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.expr_bitwise_op_1_3 v3 (@F.ret_2 .t_int v1 v4) v5) (@total_expr_bitwise_op_1_3 v3 (@F.ret_2 .t_int v1 v4) v5 (Witness.total v3 rfl) (@total_ret_2 .t_int v1 v4 av1 av4).2 av5).2

theorem domain_0248 (v1 : E .t_state) (v3 : E .t_bits) (v4 : E .t_int) (v5 : E .t_int) : Safe (@F.expr_bitwise_op_2_3 v3 v4 (@F.ret_2 .t_int v1 v5)) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "expr_bitwise_op_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] h.2)))))), (first (rest (inputs "expr_bitwise_op_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] h.2))), (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "expr_bitwise_op_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] h.2)))))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.expr_bitwise_op_2_3 v3 v4 (@F.ret_2 .t_int v1 v5)) (@total_expr_bitwise_op_2_3 v3 v4 (@F.ret_2 .t_int v1 v5) (Witness.total v3 rfl) av4 (@total_ret_2 .t_int v1 v5 av1 av5).2).2

theorem domain_0249 (v2 : E .t_binary_op) (v4 : E .t_expr) (v5 : E .t_expr) : Safe (@F.expr_binary_op_3 v4 v2 v5) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "expr_binary_op" [v4.val,v2.val,v5.val] h.2)), (first (rest (rest (inputs "expr_binary_op" [v4.val,v2.val,v5.val] h.2))))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.expr_binary_op_3 v4 v2 v5) (@total_expr_binary_op_3 v4 v2 v5 av4 (Witness.total v2 rfl) av5).2

theorem domain_0250 (v2 : E .t_binary_op) (v3 : E .t_bool) : Safe (@F.lazy_op_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "lazy_op" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.lazy_op_2 v2 v3) (@total_lazy_op_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0251 (v1 : E .t_state) (v3 : E .t_bool) (v4 : E .t_expr) (v5 : E .t_value) : Safe (@F.expr_lazy_op_1_3 v3 (@F.ret_2 .t_value v1 v5) v4) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_lazy_op_1" [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] h.2))))), (first (inputs "expr_lazy_op_1" [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] h.2)), (first (rest (rest (inputs "expr_lazy_op_1" [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] h.2)))), (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_lazy_op_1" [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] h.2))))))⟩
  · rintro ⟨av1, av3, av4, av5⟩
    exact safe (@F.expr_lazy_op_1_3 v3 (@F.ret_2 .t_value v1 v5) v4) (@total_expr_lazy_op_1_3 v3 (@F.ret_2 .t_value v1 v5) v4 av3 (@total_ret_2 .t_value v1 v5 av1 av5).2 av4).2

theorem domain_0252 (v1 : E .t_state) (v3 : E .t_bool) (v4 : E .t_bool) (v5 : E .t_expr) (v6 : E .t_value) : Safe (@F.expr_lazy_op_2_4 v3 v6 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))) v5) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val] (first (rest (rest (inputs "expr_lazy_op_2" [v3.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val,v5.val] h.2)))))), (first (inputs "expr_lazy_op_2" [v3.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val,v5.val] h.2)), (first (inputs "prim_bool" [v4.val] (first (inputs "value_prim" [(@F.prim_bool_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val] (first (rest (rest (inputs "expr_lazy_op_2" [v3.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val,v5.val] h.2))))))))))))))), (first (rest (rest (rest (inputs "expr_lazy_op_2" [v3.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val,v5.val] h.2))))), (first (rest (inputs "expr_lazy_op_2" [v3.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val,v5.val] h.2)))⟩
  · rintro ⟨av1, av3, av4, av5, av6⟩
    exact safe (@F.expr_lazy_op_2_4 v3 v6 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))) v5) (@total_expr_lazy_op_2_4 v3 v6 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))) v5 av3 av6 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) (@total_value_prim_1 (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 av4).2).2).2).2).2 av5).2

theorem domain_0253 (v1 : E .t_state) (v3 : E .t_value) (v4 : E .t_bool) (v5 : E .t_bool) (v6 : E .t_expr) : Safe (@F.expr_lazy_op_2_4 v4 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))) v6) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] (first (rest (rest (inputs "expr_lazy_op_2" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v6.val] h.2)))))), (first (rest (inputs "expr_lazy_op_2" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v6.val] h.2))), (first (inputs "expr_lazy_op_2" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v6.val] h.2)), (first (inputs "prim_bool" [v5.val] (first (inputs "value_prim" [(@F.prim_bool_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] (first (rest (rest (inputs "expr_lazy_op_2" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v6.val] h.2))))))))))))))), (first (rest (rest (rest (inputs "expr_lazy_op_2" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v6.val] h.2)))))⟩
  · rintro ⟨av1, av3, av4, av5, av6⟩
    exact safe (@F.expr_lazy_op_2_4 v4 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))) v6) (@total_expr_lazy_op_2_4 v4 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))) v6 av4 av3 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)) (@total_value_prim_1 (@F.prim_bool_1 v5) (@total_prim_bool_1 v5 av5).2).2).2).2).2 av6).2

theorem domain_0254 (v1 : E .t_state) (v3 : E .t_value) : Safe (@F.expr_lazy_op_2_1_1 (@F.ret_2 .t_value v1 v3)) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v3.val] (first (inputs "expr_lazy_op_2_1" [(@F.ret_2 .t_value v1 v3).val] h.2)))), (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "expr_lazy_op_2_1" [(@F.ret_2 .t_value v1 v3).val] h.2)))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.expr_lazy_op_2_1_1 (@F.ret_2 .t_value v1 v3)) (@total_expr_lazy_op_2_1_1 (@F.ret_2 .t_value v1 v3) (@total_ret_2 .t_value v1 v3 av1 av3).2).2

theorem domain_0255 (v2 : E .t_expr) (v3 : E .t_expr) (v4 : E .t_expr) : Safe (@F.expr_conditional_3 v2 v3 v4) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "expr_conditional" [v2.val,v3.val,v4.val] h.2)), (first (rest (inputs "expr_conditional" [v2.val,v3.val,v4.val] h.2))), (first (rest (rest (inputs "expr_conditional" [v2.val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av2, av3, av4⟩
    exact safe (@F.expr_conditional_3 v2 v3 v4) (@total_expr_conditional_3 v2 v3 v4 av2 av3 av4).2

theorem domain_0256 (v1 : E .t_state) (v4 : E .t_bool) (v5 : E .t_expr) (v6 : E .t_expr) : Safe (@F.expr_conditional_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))) v5 v6) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 v4)).val] (first (inputs "expr_conditional_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val,v5.val,v6.val] h.2)))), (first (inputs "prim_bool" [v4.val] (first (inputs "value_prim" [(@F.prim_bool_1 v4).val] (first (rest (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 v4)).val] (first (inputs "expr_conditional_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val,v5.val,v6.val] h.2))))))))), (first (rest (inputs "expr_conditional_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val,v5.val,v6.val] h.2))), (first (rest (rest (inputs "expr_conditional_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val,v5.val,v6.val] h.2))))⟩
  · rintro ⟨av1, av4, av5, av6⟩
    exact safe (@F.expr_conditional_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))) v5 v6) (@total_expr_conditional_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))) v5 v6 (@total_vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4)) av1 (@total_value_prim_1 (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 av4).2).2).2 av5 av6).2

theorem domain_0257 (v1 : E .t_state) (v3 : E .t_value) : Safe (@F.expr_conditional_2_1 (@F.ret_2 .t_value v1 v3)) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v3.val] (first (inputs "expr_conditional_2" [(@F.ret_2 .t_value v1 v3).val] h.2)))), (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "expr_conditional_2" [(@F.ret_2 .t_value v1 v3).val] h.2)))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.expr_conditional_2_1 (@F.ret_2 .t_value v1 v3)) (@total_expr_conditional_2_1 (@F.ret_2 .t_value v1 v3) (@total_ret_2 .t_value v1 v3 av1 av3).2).2

theorem domain_0258 (v2 : E (.opt .t_binary_op)) (v3 : E .t_expr) (v4 : E .t_expr) : Safe (@F.expr_assign_3 v3 v2 v4) ↔ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "expr_assign" [v3.val,v2.val,v4.val] h.2)), (first (rest (rest (inputs "expr_assign" [v3.val,v2.val,v4.val] h.2))))⟩
  · rintro ⟨av3, av4⟩
    exact safe (@F.expr_assign_3 v3 v2 v4) (@total_expr_assign_3 v3 v2 v4 av3 (Witness.total v2 rfl) av4).2

theorem domain_0259 (v1 : E .t_state) (v3 : E .t_resvalue) (v4 : E .t_expr) : Safe (@F.expr_assign_1_3 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@F.None_0 .t_binary_op) v4) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.None_0 .t_binary_op).val,v4.val] h.2)))), (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.None_0 .t_binary_op).val,v4.val] h.2))))))), (first (rest (rest (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.None_0 .t_binary_op).val,v4.val] h.2))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.expr_assign_1_3 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@F.None_0 .t_binary_op) v4) (@total_expr_assign_1_3 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@F.None_0 .t_binary_op) v4 (@total_out_ter_2 v1 (@F.res_normal_1 v3) av1 (@total_res_normal_1 v3 av3).2).2 (@total_None_0 .t_binary_op).2 av4).2

theorem domain_0260 (v1 : E .t_state) (v3 : E .t_resvalue) (v4 : E .t_binary_op) (v5 : E .t_expr) : Safe (@F.expr_assign_1_3 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@F.Some_1 .t_binary_op v4) v5) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val] h.2)))), (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val] h.2))))))), (first (rest (rest (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val] h.2))))⟩
  · rintro ⟨av1, av3, av5⟩
    exact safe (@F.expr_assign_1_3 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@F.Some_1 .t_binary_op v4) v5) (@total_expr_assign_1_3 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@F.Some_1 .t_binary_op v4) v5 (@total_out_ter_2 v1 (@F.res_normal_1 v3) av1 (@total_res_normal_1 v3 av3).2).2 (@total_Some_1 .t_binary_op v4 (Witness.total v4 rfl)).2 av5).2

theorem domain_0261 (v1 : E .t_state) (v3 : E .t_resvalue) (v4 : E .t_binary_op) (v5 : E .t_value) (v6 : E .t_expr) : Safe (@F.expr_assign_2_4 (@F.res_normal_1 v3) (@F.ret_2 .t_value v1 v5) v4 v6) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_assign_2" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val] h.2))))), (first (inputs "res_normal" [v3.val] (first (inputs "expr_assign_2" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val] h.2)))), (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_assign_2" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val] h.2)))))), (first (rest (rest (rest (inputs "expr_assign_2" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val] h.2)))))⟩
  · rintro ⟨av1, av3, av5, av6⟩
    exact safe (@F.expr_assign_2_4 (@F.res_normal_1 v3) (@F.ret_2 .t_value v1 v5) v4 v6) (@total_expr_assign_2_4 (@F.res_normal_1 v3) (@F.ret_2 .t_value v1 v5) v4 v6 (@total_res_normal_1 v3 av3).2 (@total_ret_2 .t_value v1 v5 av1 av5).2 (Witness.total v4 rfl) av6).2

theorem domain_0262 (v1 : E .t_state) (v3 : E .t_resvalue) (v4 : E .t_binary_op) (v5 : E .t_value) (v6 : E .t_value) : Safe (@F.expr_assign_3_4 (@F.res_normal_1 v3) v5 v4 (@F.ret_2 .t_value v1 v6)) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "expr_assign_3" [(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val] h.2))))))), (first (inputs "res_normal" [v3.val] (first (inputs "expr_assign_3" [(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val] h.2)))), (first (rest (inputs "expr_assign_3" [(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val] h.2))), (first (rest (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "expr_assign_3" [(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val] h.2))))))))⟩
  · rintro ⟨av1, av3, av5, av6⟩
    exact safe (@F.expr_assign_3_4 (@F.res_normal_1 v3) v5 v4 (@F.ret_2 .t_value v1 v6)) (@total_expr_assign_3_4 (@F.res_normal_1 v3) v5 v4 (@F.ret_2 .t_value v1 v6) (@total_res_normal_1 v3 av3).2 av5 (Witness.total v4 rfl) (@total_ret_2 .t_value v1 v6 av1 av6).2).2

theorem domain_0263 (v1 : E .t_state) (v3 : E .t_value) (v4 : E .t_resvalue) : Safe (@F.expr_assign_3'_2 (@F.res_normal_1 v4) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (rest (inputs "expr_assign_3'" [(@F.res_normal_1 v4).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] h.2))))), (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (rest (inputs "expr_assign_3'" [(@F.res_normal_1 v4).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] h.2)))))))))), (first (inputs "res_normal" [v4.val] (first (inputs "expr_assign_3'" [(@F.res_normal_1 v4).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] h.2))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.expr_assign_3'_2 (@F.res_normal_1 v4) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))) (@total_expr_assign_3'_2 (@F.res_normal_1 v4) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))) (@total_res_normal_1 v4 av4).2 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 av3).2).2).2).2

theorem domain_0264 (v1 : E .t_state) (v3 : E .t_resvalue) (v4 : E .t_value) : Safe (@F.expr_assign_4_2 (@F.res_normal_1 v3) (@F.ret_2 .t_value v1 v4)) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_assign_4" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val] h.2))))), (first (inputs "res_normal" [v3.val] (first (inputs "expr_assign_4" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val] h.2)))), (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_assign_4" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val] h.2))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.expr_assign_4_2 (@F.res_normal_1 v3) (@F.ret_2 .t_value v1 v4)) (@total_expr_assign_4_2 (@F.res_normal_1 v3) (@F.ret_2 .t_value v1 v4) (@total_res_normal_1 v3 av3).2 (@total_ret_2 .t_value v1 v4 av1 av4).2).2

theorem domain_0265 (v1 : E .t_state) (v3 : E .t_resvalue) (v4 : E .t_value) : Safe (@F.expr_assign_5_2 v4 (@F.out_ter_2 v1 (@F.res_normal_1 v3))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (rest (inputs "expr_assign_5" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] h.2))))), (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (rest (inputs "expr_assign_5" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] h.2)))))))), (first (inputs "expr_assign_5" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] h.2))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.expr_assign_5_2 v4 (@F.out_ter_2 v1 (@F.res_normal_1 v3))) (@total_expr_assign_5_2 v4 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) av4 (@total_out_ter_2 v1 (@F.res_normal_1 v3) av1 (@total_res_normal_1 v3 av3).2).2).2

theorem domain_0266 (v2 : E .t_value) (v3 : E .t_value) : Safe (@F.expr_binary_op_3_3 (@F.binary_op_coma_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "expr_binary_op_3" [(@F.binary_op_coma_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_coma_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.expr_binary_op_3_3 (@F.binary_op_coma_0) v2 v3) (@total_expr_binary_op_3_3 (@F.binary_op_coma_0) v2 v3 (@total_binary_op_coma_0).2 av2 av3).2

theorem domain_0267 (v2 : E .t_out) : Safe (@F.spec_returns_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_returns" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_returns_1 v2) (@total_spec_returns_1 v2 av2).2

theorem domain_0268 (v2 : E .t_bool) : Safe (@F.spec_prim_new_object_1 (@F.prim_bool_1 v2)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prim_bool" [v2.val] (first (inputs "spec_prim_new_object" [(@F.prim_bool_1 v2).val] h.2))))
  · rintro av2
    exact safe (@F.spec_prim_new_object_1 (@F.prim_bool_1 v2)) (@total_spec_prim_new_object_1 (@F.prim_bool_1 v2) (@total_prim_bool_1 v2 av2).2).2

theorem domain_0269 (v3 : E .t_state) (v4 : E .t_object_loc) : Safe (@F.sym42 .t_object_loc .t_state v4 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "," [v4.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.sym42 .t_object_loc .t_state v4 v3) (@total_sym42 .t_object_loc .t_state v4 v3 (Witness.total v4 rfl) av3).2

theorem domain_0270 (v2 : E .t_number) : Safe (@F.spec_prim_new_object_1 (@F.prim_number_1 v2)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prim_number" [v2.val] (first (inputs "spec_prim_new_object" [(@F.prim_number_1 v2).val] h.2))))
  · rintro av2
    exact safe (@F.spec_prim_new_object_1 (@F.prim_number_1 v2)) (@total_spec_prim_new_object_1 (@F.prim_number_1 v2) (@total_prim_number_1 v2 av2).2).2

theorem domain_0271 (v2 : E .t_string) : Safe (@F.spec_prim_new_object_1 (@F.prim_string_1 v2)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prim_string" [v2.val] (first (inputs "spec_prim_new_object" [(@F.prim_string_1 v2).val] h.2))))
  · rintro av2
    exact safe (@F.spec_prim_new_object_1 (@F.prim_string_1 v2)) (@total_spec_prim_new_object_1 (@F.prim_string_1 v2) (@total_prim_string_1 v2 av2).2).2

theorem domain_0272 (v3 : E .t_state) (v5 : E .t_object_loc) : Safe (@F.sym42 .t_object_loc .t_state v5 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "," [v5.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.sym42 .t_object_loc .t_state v5 v3) (@total_sym42 .t_object_loc .t_state v5 v3 (Witness.total v5 rfl) av3).2

theorem domain_0273 (v0 : E .t_state) (v2 : E .t_string) (v3 : E .t_state) (v4 : E .t_state) (v5 : E .t_object_loc) (g1 : ((F.sym42 v5 v3) = (F.object_alloc_2 v0 (F.object_with_primitive_value_2 (F.object_with_get_own_property_2 (F.object_new_2 (F.prealloc_string_proto_0) (F.lit13)) (F.builtin_get_own_prop_string_0)) v2)))) (i1 : v0.val.ok = true) (i3 : (@F.spec_prim_new_object_1 (@F.prim_string_1 v2)).val.ok = true) : Safe (@F.object_set_property_5 v3 v5 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))))) v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (rest (rest (inputs "object_set_property" [v3.val,v5.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))))).val,v4.val] h.2))))))
  · rintro av4
    exact safe (@F.object_set_property_5 v3 v5 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))))) v4) (by obtain ⟨w_2_0, w_2_1⟩ := shapeString (@F.lit27) (literalRep r27 (@total_lit27).2); obtain ⟨w_3_0, w_3_1⟩ := shapeAttr (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))))) (dataField (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2))))) (dataConstant (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2))) (primNumber (@F.JsNumber_of_int_1 (@F.String_length_1 v2)) (numberOfInt (@F.String_length_1 v2) (sizeRep v2 (Stored.stringFits v2 (first (inputs "prim_string" [v2.val] (first (inputs "spec_prim_new_object" [(@F.prim_string_1 v2).val] i3))))))))))); exact (@total_object_set_property_5 v3 v5 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))))) v4 (first (rest (inputs "," [v5.val,v3.val] (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_with_get_own_property_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13)) (@F.builtin_get_own_prop_string_0)) (@F.value_prim_1 (@F.prim_string_1 v2))) i1 (@total_object_with_primitive_value_2 (@F.object_with_get_own_property_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13)) (@F.builtin_get_own_prop_string_0)) (@F.value_prim_1 (@F.prim_string_1 v2)) (SiteModel.Rep.clean (ownGetterRep (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13)) (@F.builtin_get_own_prop_string_0) (newRep (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0)) (@total_prealloc_string_proto_0).2).2 (@total_lit13).2) (@total_builtin_get_own_prop_string_0).2)) (@total_value_prim_1 (@F.prim_string_1 v2) (first (inputs "spec_prim_new_object" [(@F.prim_string_1 v2).val] i3))).2 (getterObject (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13)) (@F.builtin_get_own_prop_string_0) (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0)) (@total_prealloc_string_proto_0).2).2 (@total_lit13).2) (@total_builtin_get_own_prop_string_0).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2))))) (Witness.total v5 rfl) (@total_lit27).2 (SiteModel.Rep.clean (dataField (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2))))) (dataConstant (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2))) (primNumber (@F.JsNumber_of_int_1 (@F.String_length_1 v2)) (numberOfInt (@F.String_length_1 v2) (sizeRep v2 (Stored.stringFits v2 (first (inputs "prim_string" [v2.val] (first (inputs "spec_prim_new_object" [(@F.prim_string_1 v2).val] i3)))))))))))) av4 w_2_0 w_2_1 w_3_0 w_3_1).2)

theorem domain_0274 (v2 : E .t_prim) (v3 : E (.opt .t_preftype)) : Safe (@F.spec_to_primitive_2 (@F.value_prim_1 v2) v3) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "value_prim" [v2.val] (first (inputs "spec_to_primitive" [(@F.value_prim_1 v2).val,v3.val] h.2))))
  · rintro av2
    exact safe (@F.spec_to_primitive_2 (@F.value_prim_1 v2) v3) (@total_spec_to_primitive_2 (@F.value_prim_1 v2) v3 (@total_value_prim_1 v2 av2).2 (Witness.total v3 rfl)).2

theorem domain_0275 (v2 : E .t_value) : Safe (@F.spec_to_boolean_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_to_boolean" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_to_boolean_1 v2) (@total_spec_to_boolean_1 v2 av2).2

theorem domain_0276 (v2 : E .t_prim) : Safe (@F.spec_to_number_1 (@F.value_prim_1 v2)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "value_prim" [v2.val] (first (inputs "spec_to_number" [(@F.value_prim_1 v2).val] h.2))))
  · rintro av2
    exact safe (@F.spec_to_number_1 (@F.value_prim_1 v2)) (@total_spec_to_number_1 (@F.value_prim_1 v2) (@total_value_prim_1 v2 av2).2).2

theorem domain_0277 (v1 : E .t_state) (v3 : E .t_prim) : Safe (@F.spec_to_number_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] h.2)))), (first (inputs "value_prim" [v3.val] (first (inputs "resvalue_value" [(@F.value_prim_1 v3).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 v3)).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] h.2)))))))))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.spec_to_number_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))))) (@total_spec_to_number_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)) (@total_resvalue_value_1 (@F.value_prim_1 v3) (@total_value_prim_1 v3 av3).2).2).2).2).2

theorem domain_0278 (v2 : E .t_value) : Safe (@F.spec_to_integer_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_to_integer" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_to_integer_1 v2) (@total_spec_to_integer_1 v2 av2).2

theorem domain_0279 (v1 : E .t_state) (v3 : E .t_number) : Safe (@F.spec_to_integer_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_integer_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] h.2)))), (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_integer_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] h.2)))))))))))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.spec_to_integer_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))))) (@total_spec_to_integer_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)) (@total_value_prim_1 (@F.prim_number_1 v3) (@total_prim_number_1 v3 av3).2).2).2).2).2).2

theorem domain_0280 (v2 : E .t_prim) : Safe (@F.spec_to_string_1 (@F.value_prim_1 v2)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "value_prim" [v2.val] (first (inputs "spec_to_string" [(@F.value_prim_1 v2).val] h.2))))
  · rintro av2
    exact safe (@F.spec_to_string_1 (@F.value_prim_1 v2)) (@total_spec_to_string_1 (@F.value_prim_1 v2) (@total_value_prim_1 v2 av2).2).2

theorem domain_0281 (v1 : E .t_state) (v3 : E .t_prim) : Safe (@F.spec_to_string_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_string_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] h.2)))), (first (inputs "value_prim" [v3.val] (first (inputs "resvalue_value" [(@F.value_prim_1 v3).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 v3)).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_string_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] h.2)))))))))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.spec_to_string_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))))) (@total_spec_to_string_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)) (@total_resvalue_value_1 (@F.value_prim_1 v3) (@total_value_prim_1 v3 av3).2).2).2).2).2

theorem domain_0282 (v2 : E .t_value) : Safe (@F.spec_to_object_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_to_object" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_to_object_1 v2) (@total_spec_to_object_1 v2 av2).2

theorem domain_0283 (v2 : E .t_prim) : Safe (@F.spec_to_object_1 (@F.value_prim_1 v2)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "value_prim" [v2.val] (first (inputs "spec_to_object" [(@F.value_prim_1 v2).val] h.2))))
  · rintro av2
    exact safe (@F.spec_to_object_1 (@F.value_prim_1 v2)) (@total_spec_to_object_1 (@F.value_prim_1 v2) (@total_value_prim_1 v2 av2).2).2

theorem domain_0284 (v2 : E .t_value) : Safe (@F.spec_check_object_coercible_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_check_object_coercible" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_check_object_coercible_1 v2) (@total_spec_check_object_coercible_1 v2 av2).2

theorem domain_0285 (v2 : E .t_object_loc) (v3 : E .t_string) : Safe (@F.spec_object_get_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_object_get" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_object_get_2 v2 v3) (@total_spec_object_get_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0286 (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_value) (v5 : E .t_bool) : Safe (@F.spec_object_put_4 v2 v3 v4 v5) ↔ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_object_put" [v2.val,v3.val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "spec_object_put" [v2.val,v3.val,v4.val,v5.val] h.2)))), (first (rest (rest (rest (inputs "spec_object_put" [v2.val,v3.val,v4.val,v5.val] h.2)))))⟩
  · rintro ⟨av3, av4, av5⟩
    exact safe (@F.spec_object_put_4 v2 v3 v4 v5) (@total_spec_object_put_4 v2 v3 v4 v5 (Witness.total v2 rfl) av3 av4 av5).2

theorem domain_0287 (v2 : E .t_object_loc) (v3 : E .t_string) : Safe (@F.spec_object_can_put_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_object_can_put" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_object_can_put_2 v2 v3) (@total_spec_object_can_put_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0288 (v2 : E .t_object_loc) (v3 : E .t_string) : Safe (@F.spec_object_has_prop_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_object_has_prop" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_object_has_prop_2 v2 v3) (@total_spec_object_has_prop_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0289 (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_bool) : Safe (@F.spec_object_delete_3 v2 v3 v4) ↔ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_object_delete" [v2.val,v3.val,v4.val] h.2))), (first (rest (rest (inputs "spec_object_delete" [v2.val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av3, av4⟩
    exact safe (@F.spec_object_delete_3 v2 v3 v4) (@total_spec_object_delete_3 v2 v3 v4 (Witness.total v2 rfl) av3 av4).2

theorem domain_0290 (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_descriptor) (v5 : E .t_bool) : Safe (@F.spec_object_define_own_prop_4 v2 v3 v4 v5) ↔ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_object_define_own_prop" [v2.val,v3.val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "spec_object_define_own_prop" [v2.val,v3.val,v4.val,v5.val] h.2)))), (first (rest (rest (rest (inputs "spec_object_define_own_prop" [v2.val,v3.val,v4.val,v5.val] h.2)))))⟩
  · rintro ⟨av3, av4, av5⟩
    exact safe (@F.spec_object_define_own_prop_4 v2 v3 v4 v5) (@total_spec_object_define_own_prop_4 v2 v3 v4 v5 (Witness.total v2 rfl) av3 av4 av5).2

theorem domain_0291 (v2 : E .t_object_loc) (v3 : E .t_value) : Safe (@F.spec_object_has_instance_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_object_has_instance" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_object_has_instance_2 v2 v3) (@total_spec_object_has_instance_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0292 (v2 : E .t_object_loc) (v4 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.spec_call_3 v2 v4 v5) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call" [v2.val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "spec_call" [v2.val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.spec_call_3 v2 v4 v5) (@total_spec_call_3 v2 v4 v5 (Witness.total v2 rfl) av4 av5).2

theorem domain_0293 (v2 : E .t_object_loc) (v4 : E (.seq .t_value)) : Safe (@F.spec_construct_2 v2 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_construct" [v2.val,v4.val] h.2)))
  · rintro av4
    exact safe (@F.spec_construct_2 v2 v4) (@total_spec_construct_2 v2 v4 (Witness.total v2 rfl) av4).2

theorem domain_0294 (v2 : E .t_prealloc) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.spec_call_1_4 (@F.call_prealloc_1 v2) v3 v4 v5) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (rest (inputs "spec_call_1" [(@F.call_prealloc_1 v2).val,v3.val,v4.val,v5.val] h.2)))), (first (rest (rest (rest (inputs "spec_call_1" [(@F.call_prealloc_1 v2).val,v3.val,v4.val,v5.val] h.2)))))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.spec_call_1_4 (@F.call_prealloc_1 v2) v3 v4 v5) (@total_spec_call_1_4 (@F.call_prealloc_1 v2) v3 v4 v5 (@total_call_prealloc_1 v2 (Witness.total v2 rfl)).2 (Witness.total v3 rfl) av4 av5).2

theorem domain_0295 (v2 : E .t_prealloc) (v3 : E .t_object_loc) (v4 : E (.seq .t_value)) : Safe (@F.spec_construct_1_3 (@F.construct_prealloc_1 v2) v3 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "spec_construct_1" [(@F.construct_prealloc_1 v2).val,v3.val,v4.val] h.2))))
  · rintro av4
    exact safe (@F.spec_construct_1_3 (@F.construct_prealloc_1 v2) v3 v4) (@total_spec_construct_1_3 (@F.construct_prealloc_1 v2) v3 v4 (@total_construct_prealloc_1 v2 (Witness.total v2 rfl)).2 (Witness.total v3 rfl) av4).2

theorem domain_0296 (v2 : E .t_value) (v3 : E .t_object_loc) (v4 : E .t_string) : Safe (@F.spec_object_get_1_4 (@F.builtin_get_default_0) v2 v3 v4) ↔ v2.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_object_get_1" [(@F.builtin_get_default_0).val,v2.val,v3.val,v4.val] h.2))), (first (rest (rest (rest (inputs "spec_object_get_1" [(@F.builtin_get_default_0).val,v2.val,v3.val,v4.val] h.2)))))⟩
  · rintro ⟨av2, av4⟩
    exact safe (@F.spec_object_get_1_4 (@F.builtin_get_default_0) v2 v3 v4) (@total_spec_object_get_1_4 (@F.builtin_get_default_0) v2 v3 v4 (@total_builtin_get_default_0).2 av2 (Witness.total v3 rfl) av4).2

theorem domain_0297 (v1 : E .t_state) (v3 : E .t_value) : Safe (@F.spec_object_get_2_2 v3 (@F.dret_2 v1 (@F.full_descriptor_undef_0))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_undef_0).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_undef_0)).val] h.2))))), (first (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_undef_0)).val] h.2))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.spec_object_get_2_2 v3 (@F.dret_2 v1 (@F.full_descriptor_undef_0))) (@total_spec_object_get_2_2 v3 (@F.dret_2 v1 (@F.full_descriptor_undef_0)) av3 (@total_dret_2 v1 (@F.full_descriptor_undef_0) av1 (@total_full_descriptor_undef_0).2).2).2

theorem domain_0298 (v1 : E .t_state) (v3 : E .t_value) (v4 : E .t_attributes_data) : Safe (@F.spec_object_get_2_2 v3 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] h.2))))), (first (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] h.2)), (first (inputs "attributes_data_of" [v4.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v4).val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] h.2))))))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.spec_object_get_2_2 v3 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)))) (@total_spec_object_get_2_2 v3 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))) av3 (@total_dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)) av1 (@total_full_descriptor_some_1 (@F.attributes_data_of_1 v4) (@total_attributes_data_of_1 v4 av4).2).2).2).2

theorem domain_0299 (v1 : E .t_state) (v3 : E .t_value) (v4 : E .t_attributes_accessor) : Safe (@F.spec_object_get_2_2 v3 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] h.2))))), (first (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] h.2)), (first (inputs "attributes_accessor_of" [v4.val] (first (inputs "full_descriptor_some" [(@F.attributes_accessor_of_1 v4).val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] h.2))))))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.spec_object_get_2_2 v3 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)))) (@total_spec_object_get_2_2 v3 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))) av3 (@total_dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)) av1 (@total_full_descriptor_some_1 (@F.attributes_accessor_of_1 v4) (@total_attributes_accessor_of_1 v4 av4).2).2).2).2

theorem domain_0300 (v2 : E .t_value) : Safe (@F.spec_object_get_3_2 v2 (@F.value_prim_1 (@F.undef_0))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_object_get_3" [v2.val,(@F.value_prim_1 (@F.undef_0)).val] h.2))
  · rintro av2
    exact safe (@F.spec_object_get_3_2 v2 (@F.value_prim_1 (@F.undef_0))) (@total_spec_object_get_3_2 v2 (@F.value_prim_1 (@F.undef_0)) av2 (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2

end JsProof.JSCert.Typed.Total.Site.Arguments
