import JSiteVisible

namespace JsProof.JSCert.Typed.Total.Site.Visible
open Concrete Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily08 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family08 cfg g xs) : Transfer g xs :=
  Execution.Family08.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _g1 g2 g3 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_prepost_3_3 v4 (@F.res_normal_1 v3) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8)))))).val.ok = true := entry.2.2
    have h4 : Inputs (.expr v1 v2 (F.spec_put_value_2 v3 v9) v10) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8)))).val] (first (rest (rest (inputs "expr_prepost_3" [v4.val,(@F.res_normal_1 v3).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8))))).val] i3)))))), i2, (@total_spec_put_value_2 v3 (@F.value_prim_1 (@F.prim_number_1 v9)) (first (inputs "res_normal" [v3.val] (first (rest (inputs "expr_prepost_3" [v4.val,(@F.res_normal_1 v3).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8))))).val] i3))))) (@total_value_prim_1 (@F.prim_number_1 v9) (@total_prim_number_1 v9 (transfer g2 (numericUnary v5 v8 (Witness.total v5 rfl) (first (inputs "prim_number" [v8.val] (first (inputs "value_prim" [(@F.prim_number_1 v8).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v8)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8)))).val] (first (rest (rest (inputs "expr_prepost_3" [v4.val,(@F.res_normal_1 v3).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8))))).val] i3)))))))))))))))).2)).2).2).2⟩
    have d4 : v10.val.ok = true := head prior h4
    have h5 : Inputs (.expr v1 v2 (F.expr_prepost_4_2 v7 v10) v11) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8)))).val] (first (rest (rest (inputs "expr_prepost_3" [v4.val,(@F.res_normal_1 v3).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8))))).val] i3)))))), i2, (@total_expr_prepost_4_2 v7 v10 (transfer g3 (@total_value_prim_1 (@F.prim_number_1 (choose (holds v6) v9 v8)) (@total_prim_number_1 (choose (holds v6) v9 v8) (alternatives (holds v6) v9 v8 (transfer g2 (numericUnary v5 v8 (Witness.total v5 rfl) (first (inputs "prim_number" [v8.val] (first (inputs "value_prim" [(@F.prim_number_1 v8).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v8)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8)))).val] (first (rest (rest (inputs "expr_prepost_3" [v4.val,(@F.res_normal_1 v3).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8))))).val] i3)))))))))))))))).2) (first (inputs "prim_number" [v8.val] (first (inputs "value_prim" [(@F.prim_number_1 v8).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v8)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8)))).val] (first (rest (rest (inputs "expr_prepost_3" [v4.val,(@F.res_normal_1 v3).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8))))).val] i3))))))))))))))))).2).2) d4).2⟩
    have d5 : v11.val.ok = true := second prior h5
    exact ⟨d5, twoReady h4 h5⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.expr_prepost_4_2 v3 (@F.out_void_1 v1)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "out_void" [v1.val] (first (rest (inputs "expr_prepost_4" [v3.val,(@F.out_void_1 v1).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (inputs "expr_prepost_4" [v3.val,(@F.out_void_1 v1).val] i3))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_unary_op_2 v2 v3)).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v0 v1 (F.spec_expr_get_value_1 v3) v4) := ⟨i1, i2, (@total_spec_expr_get_value_1 v3 (first (rest (inputs "expr_unary_op" [v2.val,v3.val] i3)))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v1 (F.expr_unary_op_1_2 v2 v4) v5) := ⟨i1, i2, (@total_expr_unary_op_1_2 v2 v4 (Witness.total v2 rfl) d2).2⟩
    have d3 : v5.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_unary_op_1_2 v3 (@F.ret_2 .t_value v1 v4)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.expr_unary_op_2_2 v3 v4) v5) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_unary_op_1" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))))), i2, (@total_expr_unary_op_2_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_unary_op_1" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_unary_op_2 (@F.unary_op_delete_0) v2)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 v2 v3) := ⟨i1, i2, (first (rest (inputs "expr_unary_op" [(@F.unary_op_delete_0).val,v2.val] i3)))⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_delete_1_1 v3) v4) := ⟨i1, i2, (@total_expr_delete_1_1 v3 d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 _g1 _scope entry _prior => by
    have i3 : (@F.expr_delete_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_delete_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, noneReady⟩)
  (fun _v0 v1 v2 v3 v4 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_delete_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.expr_delete_2_1 v3) v4) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_ref_1 v3)).val] (first (inputs "expr_delete_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val] i3)))), i2, (@total_expr_delete_2_1 v3 (first (inputs "ref_is_unresolvable" [v3.val] (positive g1)))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 v3 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_syntax_0)) v3) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_syntax_0) (@total_native_error_syntax_0).2).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 _v2 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 g2 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_delete_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)))).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v1 v2 (F.spec_to_object_1 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_ref_1 v3)).val] (first (inputs "expr_delete_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val] i3)))), i2, (@total_spec_to_object_1 v4 (first (inputs "ref_base_type_value" [v4.val] (transfer g2.symm (by exact (@total_ref_base_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2))))).2⟩
    have d3 : v5.val.ok = true := head prior h3
    have h4 : Inputs (.expr v1 v2 (F.expr_delete_3_2 v3 v5) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_ref_1 v3)).val] (first (inputs "expr_delete_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val] i3)))), i2, (@total_expr_delete_3_2 v3 v5 (first (inputs "ref_is_property" [v3.val] (positive g1))) d3).2⟩
    have d4 : v6.val.ok = true := second prior h4
    exact ⟨d4, twoReady h3 h4⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_delete_3_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_delete_3 v4 (F.ref_name_1 v3) (F.ref_strict_1 v3)) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))).val] (first (rest (inputs "expr_delete_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] i3))))), i2, (@total_spec_object_delete_3 v4 (@F.ref_name_1 v3) (@F.ref_strict_1 v3) (Witness.total v4 rfl) (by exact (@total_ref_name_1 v3 (first (inputs "expr_delete_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] i3)) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "expr_delete_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] i3)))]; decide)).2) (by exact (@total_ref_strict_1 v3 (first (inputs "expr_delete_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] i3)) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "expr_delete_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] i3)))]; decide)).2)).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_delete_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.expr_delete_4_2 v3 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_ref_1 v3)).val] (first (inputs "expr_delete_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val] i3)))), i2, (@total_expr_delete_4_2 v3 v4 (first (inputs "ref_is_env_record" [v3.val,v4.val] (positive g1))) (Witness.total v4 rfl)).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_syntax_0)) v4) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_syntax_0) (@total_native_error_syntax_0).2).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_env_record_delete_binding_2 v3 (F.ref_name_1 v2)) v4) := ⟨i1, i2, (@total_spec_env_record_delete_binding_2 v3 (@F.ref_name_1 v2) (Witness.total v3 rfl) (by exact (@total_ref_name_1 v2 (first (inputs "ref_strict" [v2.val] (transfer g1 (@total_false_0).2))) (by rw [widthRef v2 (Stored.refFits v2 (first (inputs "ref_strict" [v2.val] (transfer g1 (@total_false_0).2))))]; decide)).2)).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 _v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_unary_op_2 (@F.unary_op_typeof_0) v2)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 v2 v3) := ⟨i1, i2, (first (rest (inputs "expr_unary_op" [(@F.unary_op_typeof_0).val,v2.val] i3)))⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_typeof_1_1 v3) v4) := ⟨i1, i2, (@total_expr_typeof_1_1 v3 d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_typeof_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.expr_typeof_2_1 (F.ret_2 v1 v3)) v4) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "expr_typeof_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))), i2, (@total_expr_typeof_2_1 (@F.ret_2 .t_value v1 v3) (@total_ret_2 .t_value v1 v3 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "expr_typeof_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))) (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "expr_typeof_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))))))))).2).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 _v3 _g1 _scope entry _prior => by
    have i3 : (@F.expr_typeof_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v2)))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit33))))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_ref_1 v2)).val] (first (inputs "expr_typeof_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v2))).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit33)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit33))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit33)) (@total_prim_string_1 (@F.lit33) (@total_lit33).2).2).2).2).2).2, noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_typeof_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)))).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v1 v2 (F.spec_get_value_1 v3) v4) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_ref_1 v3)).val] (first (inputs "expr_typeof_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val] i3)))), i2, (@total_spec_get_value_1 (@F.resvalue_ref_1 v3) (first (inputs "res_normal" [(@F.resvalue_ref_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_ref_1 v3)).val] (first (inputs "expr_typeof_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val] i3)))))))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    have h3 : Inputs (.expr v1 v2 (F.expr_typeof_2_1 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_ref_1 v3)).val] (first (inputs "expr_typeof_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val] i3)))), i2, (@total_expr_typeof_2_1 v4 d2).2⟩
    have d3 : v5.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 _v3 v4 g1 _scope entry _prior => by
    have i3 : (@F.expr_typeof_2_1 (@F.ret_2 .t_value v1 v4)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v2)))) (first (inputs "ret" [v1.val,v4.val] (first (inputs "expr_typeof_2" [(@F.ret_2 .t_value v1 v4).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v2))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v2)) (@total_value_prim_1 (@F.prim_string_1 v2) (@total_prim_string_1 v2 (transfer g1 (@total_typeof_value_2 v1 v4 (first (inputs "ret" [v1.val,v4.val] (first (inputs "expr_typeof_2" [(@F.ret_2 .t_value v1 v4).val] i3)))) (first (rest (inputs "ret" [v1.val,v4.val] (first (inputs "expr_typeof_2" [(@F.ret_2 .t_value v1 v4).val] i3)))))).2)).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_unary_op_2_2 (@F.unary_op_add_0) v2).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_number_1 v2) v3) := ⟨i1, i2, (@total_spec_to_number_1 v2 (first (rest (inputs "expr_unary_op_2" [(@F.unary_op_add_0).val,v2.val] i3)))).2⟩
    have d1 : v3.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_unary_op_2_2 (@F.unary_op_neg_0) v2).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_number_1 v2) v3) := ⟨i1, i2, (@total_spec_to_number_1 v2 (first (rest (inputs "expr_unary_op_2" [(@F.unary_op_neg_0).val,v2.val] i3)))).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_unary_op_neg_1_1 v3) v4) := ⟨i1, i2, (@total_expr_unary_op_neg_1_1 v3 d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.expr_unary_op_neg_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_neg_1 v3))))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "expr_unary_op_neg_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_neg_1 v3)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_neg_1 v3))) (@total_value_prim_1 (@F.prim_number_1 (@F.JsNumber_neg_1 v3)) (@total_prim_number_1 (@F.JsNumber_neg_1 v3) (by obtain ⟨w_0_0, w_0_1⟩ := shapeNumber v3 (Stored.numberFits v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "expr_unary_op_neg_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))))))))))))); exact (@total_JsNumber_neg_1 v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "expr_unary_op_neg_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3))))))))))))) w_0_0 w_0_1).2)).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_unary_op_2_2 (@F.unary_op_bitwise_not_0) v2).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_to_int32_1 v2) v3) := ⟨i1, i2, (@total_spec_to_int32_1 v2 (first (rest (inputs "expr_unary_op_2" [(@F.unary_op_bitwise_not_0).val,v2.val] i3)))).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_unary_op_bitwise_not_1_1 v3) v4) := ⟨i1, i2, (@total_expr_unary_op_bitwise_not_1_1 v3 d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  step

theorem transferFamily09 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family09 cfg g xs) : Transfer g xs :=
  Execution.Family09.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 _v2 v3 v4 g1 _scope entry _prior => by
    have i3 : (@F.expr_unary_op_bitwise_not_1_1 (@F.ret_2 .t_int v1 v3)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) (first (inputs "ret" [v1.val,v3.val] (first (inputs "expr_unary_op_bitwise_not_1" [(@F.ret_2 .t_int v1 v3).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)) (SiteModel.Rep.clean (primValue (@F.prim_number_1 v4) (primNumber v4 (transferRep g1 (numberOfInt (@F.JsNumber_int32_bitwise_not_1 v3) (complement v3 (Stored.integerFits v3 (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "expr_unary_op_bitwise_not_1" [(@F.ret_2 .t_int v1 v3).val] i3))))))))))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_unary_op_2_2 (@F.unary_op_not_0) v2).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_boolean_1 v2) v3) := ⟨i1, i2, (@total_spec_to_boolean_1 v2 (first (rest (inputs "expr_unary_op_2" [(@F.unary_op_not_0).val,v2.val] i3)))).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_unary_op_not_1_1 v3) v4) := ⟨i1, i2, (@total_expr_unary_op_not_1_1 v3 d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.expr_unary_op_not_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.neg_1 v3))))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))).val] (first (inputs "expr_unary_op_not_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.neg_1 v3)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.neg_1 v3))) (@total_value_prim_1 (@F.prim_bool_1 (@F.neg_1 v3)) (@total_prim_bool_1 (@F.neg_1 v3) (@total_neg_1 v3 (first (inputs "prim_bool" [v3.val] (first (inputs "value_prim" [(@F.prim_bool_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))).val] (first (inputs "expr_unary_op_not_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] i3)))))))))))))).2).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_binary_op_3 v3 v2 v4)).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v0 v1 (F.spec_expr_get_value_1 v3) v5) := ⟨i1, i2, (@total_spec_expr_get_value_1 v3 (first (inputs "expr_binary_op" [v3.val,v2.val,v4.val] i3))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v1 (F.expr_binary_op_1_3 v2 v5 v4) v6) := ⟨i1, i2, (@total_expr_binary_op_1_3 v2 v5 v4 (Witness.total v2 rfl) d2 (first (rest (rest (inputs "expr_binary_op" [v3.val,v2.val,v4.val] i3))))).2⟩
    have d3 : v6.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_binary_op_1_3 v3 (@F.ret_2 .t_value v1 v4) v5).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_expr_get_value_1 v5) v6) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_binary_op_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val] i3))))), i2, (@total_spec_expr_get_value_1 v5 (first (rest (rest (inputs "expr_binary_op_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val] i3))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_binary_op_2_3 v3 v4 v6) v7) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_binary_op_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val] i3))))), i2, (@total_expr_binary_op_2_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_binary_op_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val] i3)))))) d1).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_binary_op_2_3 v3 v4 (@F.ret_2 .t_value v1 v5)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.expr_binary_op_3_3 v3 v4 v5) v6) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "expr_binary_op_2" [v3.val,v4.val,(@F.ret_2 .t_value v1 v5).val] i3)))))), i2, (@total_expr_binary_op_3_3 v3 v4 v5 (Witness.total v3 rfl) (first (rest (inputs "expr_binary_op_2" [v3.val,v4.val,(@F.ret_2 .t_value v1 v5).val] i3))) (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "expr_binary_op_2" [v3.val,v4.val,(@F.ret_2 .t_value v1 v5).val] i3)))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_binary_op_3_3 (@F.binary_op_add_0) v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_convert_twice_2 (F.spec_to_primitive_auto_1 v2) (F.spec_to_primitive_auto_1 v3)) v4) := ⟨i1, i2, (@total_spec_convert_twice_2 (@F.spec_to_primitive_auto_1 v2) (@F.spec_to_primitive_auto_1 v3) (@total_spec_to_primitive_auto_1 v2 (first (rest (inputs "expr_binary_op_3" [(@F.binary_op_add_0).val,v2.val,v3.val] i3)))).2 (@total_spec_to_primitive_auto_1 v3 (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_add_0).val,v2.val,v3.val] i3))))).2).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_binary_op_add_1_1 v4) v5) := ⟨i1, i2, (@total_expr_binary_op_add_1_1 v4 d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_binary_op_add_1_1 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4))).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v1 v2 (F.spec_convert_twice_2 (F.spec_to_string_1 v3) (F.spec_to_string_1 v4)) v5) := ⟨(first (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value v3 v4).val] (first (inputs "expr_binary_op_add_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4)).val] i3)))), i2, (@total_spec_convert_twice_2 (@F.spec_to_string_1 v3) (@F.spec_to_string_1 v4) (@total_spec_to_string_1 v3 (first (inputs "," [v3.val,v4.val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value v3 v4).val] (first (inputs "expr_binary_op_add_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4)).val] i3)))))))).2 (@total_spec_to_string_1 v4 (first (rest (inputs "," [v3.val,v4.val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value v3 v4).val] (first (inputs "expr_binary_op_add_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4)).val] i3))))))))).2).2⟩
    have d2 : v5.val.ok = true := head prior h2
    have h3 : Inputs (.expr v1 v2 (F.expr_binary_op_add_string_1_1 v5) v6) := ⟨(first (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value v3 v4).val] (first (inputs "expr_binary_op_add_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4)).val] i3)))), i2, (@total_expr_binary_op_add_string_1_1 v5 d2).2⟩
    have d3 : v6.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 _v2 v3 v4 v5 g1 _scope entry _prior => by
    have i3 : (@F.expr_binary_op_add_string_1_1 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) (first (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (inputs "expr_binary_op_add_string_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4)))).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)) (@total_value_prim_1 (@F.prim_string_1 v5) (@total_prim_string_1 v5 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapeString v3 (Stored.stringFits v3 (first (inputs "prim_string" [v3.val] (first (inputs "value_prim" [(@F.prim_string_1 v3).val] (first (inputs "," [(@F.value_prim_1 (@F.prim_string_1 v3)).val,(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (inputs "expr_binary_op_add_string_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4)))).val] i3)))))))))))); obtain ⟨w_1_0, w_1_1⟩ := shapeString v4 (Stored.stringFits v4 (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (rest (inputs "," [(@F.value_prim_1 (@F.prim_string_1 v3)).val,(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (inputs "expr_binary_op_add_string_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4)))).val] i3))))))))))))); exact (@total_String_append_2 v3 v4 (first (inputs "prim_string" [v3.val] (first (inputs "value_prim" [(@F.prim_string_1 v3).val] (first (inputs "," [(@F.value_prim_1 (@F.prim_string_1 v3)).val,(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (inputs "expr_binary_op_add_string_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4)))).val] i3))))))))))) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (rest (inputs "," [(@F.value_prim_1 (@F.prim_string_1 v3)).val,(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (inputs "expr_binary_op_add_string_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4)))).val] i3)))))))))))) w_0_0 w_0_1 w_1_0 w_1_1).2))).2).2).2).2).2, noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_binary_op_add_1_1 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4))).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v1 v2 (F.spec_convert_twice_2 (F.spec_to_number_1 v3) (F.spec_to_number_1 v4)) v5) := ⟨(first (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value v3 v4).val] (first (inputs "expr_binary_op_add_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4)).val] i3)))), i2, (@total_spec_convert_twice_2 (@F.spec_to_number_1 v3) (@F.spec_to_number_1 v4) (@total_spec_to_number_1 v3 (first (inputs "," [v3.val,v4.val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value v3 v4).val] (first (inputs "expr_binary_op_add_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4)).val] i3)))))))).2 (@total_spec_to_number_1 v4 (first (rest (inputs "," [v3.val,v4.val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value v3 v4).val] (first (inputs "expr_binary_op_add_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4)).val] i3))))))))).2).2⟩
    have d2 : v5.val.ok = true := head prior h2
    have h3 : Inputs (.expr v1 v2 (F.expr_puremath_op_1_2 (F.JsNumber_add_0) v5) v6) := ⟨(first (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value v3 v4).val] (first (inputs "expr_binary_op_add_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4)).val] i3)))), i2, (@total_expr_puremath_op_1_2 (@F.JsNumber_add_0) v5 (@total_JsNumber_add_0).2 d2).2⟩
    have d3 : v6.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_binary_op_3_3 v2 v4 v5).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v0 v1 (F.spec_convert_twice_2 (F.spec_to_number_1 v4) (F.spec_to_number_1 v5)) v6) := ⟨i1, i2, (@total_spec_convert_twice_2 (@F.spec_to_number_1 v4) (@F.spec_to_number_1 v5) (@total_spec_to_number_1 v4 (first (rest (inputs "expr_binary_op_3" [v2.val,v4.val,v5.val] i3)))).2 (@total_spec_to_number_1 v5 (first (rest (rest (inputs "expr_binary_op_3" [v2.val,v4.val,v5.val] i3))))).2).2⟩
    have d2 : v6.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v1 (F.expr_puremath_op_1_2 v3 v6) v7) := ⟨i1, i2, (@total_expr_puremath_op_1_2 v3 v6 (Witness.total v3 rfl) d2).2⟩
    have d3 : v7.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 g1 _scope entry _prior => by
    have i3 : (@F.expr_puremath_op_1_2 v3 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) (first (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6))).val] (first (rest (inputs "expr_puremath_op_1" [v3.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6)))).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)) (@total_value_prim_1 (@F.prim_number_1 v4) (@total_prim_number_1 v4 (transfer g1 (numericBinary v3 v5 v6 (Witness.total v3 rfl) (first (inputs "prim_number" [v5.val] (first (inputs "value_prim" [(@F.prim_number_1 v5).val] (first (inputs "," [(@F.value_prim_1 (@F.prim_number_1 v5)).val,(@F.value_prim_1 (@F.prim_number_1 v6)).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6))).val] (first (rest (inputs "expr_puremath_op_1" [v3.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6)))).val] i3)))))))))))) (first (inputs "prim_number" [v6.val] (first (inputs "value_prim" [(@F.prim_number_1 v6).val] (first (rest (inputs "," [(@F.value_prim_1 (@F.prim_number_1 v5)).val,(@F.value_prim_1 (@F.prim_number_1 v6)).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6))).val] (first (rest (inputs "expr_puremath_op_1" [v3.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6)))).val] i3)))))))))))))).2)).2).2).2).2).2, noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 _g2 _scope entry prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_binary_op_3_3 v3 v6 v7).val.ok = true := entry.2.2
    have h3 : Inputs (.spec v1 v2 (F.alt1 v5 v6) v8) := ⟨i1, i2, (intRequest v5 v6 (Witness.total v5 rfl) (first (rest (inputs "expr_binary_op_3" [v3.val,v6.val,v7.val] i3)))).2⟩
    have d3 : v8.val.ok = true := head prior h3
    have h4 : Inputs (.expr v1 v2 (F.expr_shift_op_1_3 v4 v8 v7) v9) := ⟨i1, i2, (@total_expr_shift_op_1_3 v4 v8 v7 (Witness.total v4 rfl) d3 (first (rest (rest (inputs "expr_binary_op_3" [v3.val,v6.val,v7.val] i3))))).2⟩
    have d4 : v9.val.ok = true := second prior h4
    exact ⟨d4, twoReady h3 h4⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_shift_op_1_3 v3 (@F.ret_2 .t_int v1 v4) v5).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_to_uint32_1 v5) v6) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_shift_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] i3))))), i2, (@total_spec_to_uint32_1 v5 (first (rest (rest (inputs "expr_shift_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] i3))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_shift_op_2_3 v3 v4 v6) v7) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_shift_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] i3))))), i2, (@total_expr_shift_op_2_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_shift_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] i3)))))) d1).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 g1 _scope entry _prior => by
    have i3 : (@F.expr_shift_op_2_3 v5 v3 (@F.ret_2 .t_int v1 v4)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))) (first (inputs "ret" [v1.val,v4.val] (first (rest (rest (inputs "expr_shift_op_2" [v5.val,v3.val,(@F.ret_2 .t_int v1 v4).val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)) (SiteModel.Rep.clean (primValue (@F.prim_number_1 v6) (primNumber v6 (transferRep g1 (numberOfInt (@F.alt2 v5 v3 (@F.JsNumber_modulo_32_1 v4)) (Stored.integerFits (@F.alt2 v5 v3 (@F.JsNumber_modulo_32_1 v4)) (integerBinary v5 v3 (@F.JsNumber_modulo_32_1 v4) (Witness.total v5 rfl) (first (rest (inputs "expr_shift_op_2" [v5.val,v3.val,(@F.ret_2 .t_int v1 v4).val] i3))) (by obtain ⟨w_0_0, w_0_1⟩ := shapeInt v4 (Stored.integerFits v4 (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (rest (inputs "expr_shift_op_2" [v5.val,v3.val,(@F.ret_2 .t_int v1 v4).val] i3)))))))); exact (@total_JsNumber_modulo_32_1 v4 (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (rest (inputs "expr_shift_op_2" [v5.val,v3.val,(@F.ret_2 .t_int v1 v4).val] i3))))))) w_0_0 w_0_1).2)).2))))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_binary_op_3_3 v4 v2 v3).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.expr_inequality_op_1_4 v5 v6 v2 v3) v7) := ⟨i1, i2, (@total_expr_inequality_op_1_4 v5 v6 v2 v3 (first (rest (inputs "inequality_op" [v4.val,v5.val,v6.val] (positive g1)))) (first (rest (rest (inputs "inequality_op" [v4.val,v5.val,v6.val] (positive g1))))) (first (rest (inputs "expr_binary_op_3" [v4.val,v2.val,v3.val] i3))) (first (rest (rest (inputs "expr_binary_op_3" [v4.val,v2.val,v3.val] i3))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_inequality_op_1_4 v4 v5 v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_convert_twice_2 (F.spec_to_primitive_auto_1 v2) (F.spec_to_primitive_auto_1 v3)) v6) := ⟨i1, i2, (@total_spec_convert_twice_2 (@F.spec_to_primitive_auto_1 v2) (@F.spec_to_primitive_auto_1 v3) (@total_spec_to_primitive_auto_1 v2 (first (rest (rest (inputs "expr_inequality_op_1" [v4.val,v5.val,v2.val,v3.val] i3))))).2 (@total_spec_to_primitive_auto_1 v3 (first (rest (rest (rest (inputs "expr_inequality_op_1" [v4.val,v5.val,v2.val,v3.val] i3)))))).2).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_inequality_op_2_3 v4 v5 v6) v7) := ⟨i1, i2, (@total_expr_inequality_op_2_3 v4 v5 v6 (first (inputs "expr_inequality_op_1" [v4.val,v5.val,v2.val,v3.val] i3)) (first (rest (inputs "expr_inequality_op_1" [v4.val,v5.val,v2.val,v3.val] i3))) d1).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 v7 v8 v9 v10 g1 g2 g3 _scope entry _prior => by
    have i3 : (@F.expr_inequality_op_2_3 v9 v10 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v8))) (first (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v8)) (@total_resvalue_value_1 (@F.value_prim_1 v8) (@total_value_prim_1 v8 (transfer g3 (alternatives (v7 = (F.prim_undef_0)) (@F.prim_bool_1 (@F.false_0)) (choose (α := E .t_prim) ((v10 = (F.true_0)) ∧ (v7 = (F.true_0))) (F.false_0) (choose (α := E .t_prim) ((v10 = (F.true_0)) ∧ (v7 = (F.false_0))) (F.true_0) v7)) (SiteModel.Rep.clean (primBool (@F.false_0) (noRep))) (alternatives ((v10 = (F.true_0)) ∧ (v7 = (F.true_0))) (@F.prim_bool_1 (@F.false_0)) (choose (α := E .t_prim) ((v10 = (F.true_0)) ∧ (v7 = (F.false_0))) (F.true_0) v7) (SiteModel.Rep.clean (primBool (@F.false_0) (noRep))) (alternatives ((v10 = (F.true_0)) ∧ (v7 = (F.false_0))) (@F.prim_bool_1 (@F.true_0)) v7 (@total_prim_bool_1 (@F.true_0) (@total_true_0).2).2 (transfer g2 (by obtain ⟨w_0_0, w_0_1⟩ := shapePrim v5 (Stored.primitiveFits v5 (first (inputs "," [v5.val,v6.val] (transfer g1 (alternatives (holds v9) (@F.sym42 .t_prim .t_prim v4 v3) (@F.sym42 .t_prim .t_prim v3 v4) (@total_sym42 .t_prim .t_prim v4 v3 (first (inputs "value_prim" [v4.val] (first (rest (inputs "," [(@F.value_prim_1 v3).val,(@F.value_prim_1 v4).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] i3)))))))))))) (first (inputs "value_prim" [v3.val] (first (inputs "," [(@F.value_prim_1 v3).val,(@F.value_prim_1 v4).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] i3)))))))))))).2 (@total_sym42 .t_prim .t_prim v3 v4 (first (inputs "value_prim" [v3.val] (first (inputs "," [(@F.value_prim_1 v3).val,(@F.value_prim_1 v4).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] i3))))))))))) (first (inputs "value_prim" [v4.val] (first (rest (inputs "," [(@F.value_prim_1 v3).val,(@F.value_prim_1 v4).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] i3))))))))))))).2))))); obtain ⟨w_1_0, w_1_1⟩ := shapePrim v6 (Stored.primitiveFits v6 (first (rest (inputs "," [v5.val,v6.val] (transfer g1 (alternatives (holds v9) (@F.sym42 .t_prim .t_prim v4 v3) (@F.sym42 .t_prim .t_prim v3 v4) (@total_sym42 .t_prim .t_prim v4 v3 (first (inputs "value_prim" [v4.val] (first (rest (inputs "," [(@F.value_prim_1 v3).val,(@F.value_prim_1 v4).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] i3)))))))))))) (first (inputs "value_prim" [v3.val] (first (inputs "," [(@F.value_prim_1 v3).val,(@F.value_prim_1 v4).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] i3)))))))))))).2 (@total_sym42 .t_prim .t_prim v3 v4 (first (inputs "value_prim" [v3.val] (first (inputs "," [(@F.value_prim_1 v3).val,(@F.value_prim_1 v4).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] i3))))))))))) (first (inputs "value_prim" [v4.val] (first (rest (inputs "," [(@F.value_prim_1 v3).val,(@F.value_prim_1 v4).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] i3))))))))))))).2)))))); exact (@total_inequality_test_primitive_2 v5 v6 (first (inputs "," [v5.val,v6.val] (transfer g1 (alternatives (holds v9) (@F.sym42 .t_prim .t_prim v4 v3) (@F.sym42 .t_prim .t_prim v3 v4) (@total_sym42 .t_prim .t_prim v4 v3 (first (inputs "value_prim" [v4.val] (first (rest (inputs "," [(@F.value_prim_1 v3).val,(@F.value_prim_1 v4).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] i3)))))))))))) (first (inputs "value_prim" [v3.val] (first (inputs "," [(@F.value_prim_1 v3).val,(@F.value_prim_1 v4).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] i3)))))))))))).2 (@total_sym42 .t_prim .t_prim v3 v4 (first (inputs "value_prim" [v3.val] (first (inputs "," [(@F.value_prim_1 v3).val,(@F.value_prim_1 v4).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] i3))))))))))) (first (inputs "value_prim" [v4.val] (first (rest (inputs "," [(@F.value_prim_1 v3).val,(@F.value_prim_1 v4).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] i3))))))))))))).2)))) (first (rest (inputs "," [v5.val,v6.val] (transfer g1 (alternatives (holds v9) (@F.sym42 .t_prim .t_prim v4 v3) (@F.sym42 .t_prim .t_prim v3 v4) (@total_sym42 .t_prim .t_prim v4 v3 (first (inputs "value_prim" [v4.val] (first (rest (inputs "," [(@F.value_prim_1 v3).val,(@F.value_prim_1 v4).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] i3)))))))))))) (first (inputs "value_prim" [v3.val] (first (inputs "," [(@F.value_prim_1 v3).val,(@F.value_prim_1 v4).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] i3)))))))))))).2 (@total_sym42 .t_prim .t_prim v3 v4 (first (inputs "value_prim" [v3.val] (first (inputs "," [(@F.value_prim_1 v3).val,(@F.value_prim_1 v4).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] i3))))))))))) (first (inputs "value_prim" [v4.val] (first (rest (inputs "," [(@F.value_prim_1 v3).val,(@F.value_prim_1 v4).val] (first (rest (inputs "ret" [v1.val,(@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)).val] (first (rest (rest (inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] i3))))))))))))).2))))) w_0_0 w_0_1 w_1_0 w_1_1).2))))))).2).2).2).2, noneReady⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 v3 v4 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨(first (rest (inputs "object_method" [(@F.object_has_instance__0).val,v0.val,v3.val,(@F.None_0 .t_builtin_has_instance).val] (positive g1)))), i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_binary_op_3_3 (@F.binary_op_instanceof_0) v2 (@F.value_object_1 v3)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_has_instance_2 v3 v2) v4) := ⟨i1, i2, (@total_spec_object_has_instance_2 v3 v2 (Witness.total v3 rfl) (first (rest (inputs "expr_binary_op_3" [(@F.binary_op_instanceof_0).val,v2.val,(@F.value_object_1 v3).val] i3)))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_binary_op_3_3 (@F.binary_op_in_0) v2 (@F.value_object_1 v3)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_string_1 v2) v4) := ⟨i1, i2, (@total_spec_to_string_1 v2 (first (rest (inputs "expr_binary_op_3" [(@F.binary_op_in_0).val,v2.val,(@F.value_object_1 v3).val] i3)))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_binary_op_in_1_2 v3 v4) v5) := ⟨i1, i2, (@total_expr_binary_op_in_1_2 v3 v4 (Witness.total v3 rfl) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_binary_op_in_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_has_prop_2 v3 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "expr_binary_op_in_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_object_has_prop_2 v3 v4 (Witness.total v3 rfl) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "expr_binary_op_in_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  step

theorem transferFamily10 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family10 cfg g xs) : Transfer g xs :=
  Execution.Family10.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_binary_op_3_3 (@F.binary_op_equal_0) v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_equal_2 v2 v3) v4) := ⟨i1, i2, (@total_spec_equal_2 v2 v3 (first (rest (inputs "expr_binary_op_3" [(@F.binary_op_equal_0).val,v2.val,v3.val] i3))) (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_equal_0).val,v2.val,v3.val] i3))))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_binary_op_3_3 (@F.binary_op_disequal_0) v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_equal_2 v2 v3) v4) := ⟨i1, i2, (@total_spec_equal_2 v2 v3 (first (rest (inputs "expr_binary_op_3" [(@F.binary_op_disequal_0).val,v2.val,v3.val] i3))) (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_disequal_0).val,v2.val,v3.val] i3))))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_binary_op_disequal_1_1 v4) v5) := ⟨i1, i2, (@total_expr_binary_op_disequal_1_1 v4 d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.expr_binary_op_disequal_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))).val] (first (inputs "expr_binary_op_disequal_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))) (@total_value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)) (@total_prim_bool_1 (@F.negb_1 v3) (@total_negb_1 v3 (first (inputs "prim_bool" [v3.val] (first (inputs "value_prim" [(@F.prim_bool_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))).val] (first (inputs "expr_binary_op_disequal_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] i3)))))))))))))).2).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 g2 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_equal_2 v2 v3).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v0 v1 (F.spec_equal_1_4 v4 v5 v2 v3) v6) := ⟨i1, i2, (@total_spec_equal_1_4 v4 v5 v2 v3 (transfer g1 (@total_type_of_1 v2 (first (inputs "spec_equal" [v2.val,v3.val] i3))).2) (transfer g2 (@total_type_of_1 v3 (first (rest (inputs "spec_equal" [v2.val,v3.val] i3)))).2) (first (inputs "spec_equal" [v2.val,v3.val] i3)) (first (rest (inputs "spec_equal" [v2.val,v3.val] i3)))).2⟩
    have d3 : v6.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 _v1 v2 v3 v4 v5 g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_equal_1_4 v4 v4 v2 v3).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)) (@total_value_prim_1 (@F.prim_bool_1 v5) (@total_prim_bool_1 v5 (transfer g1 (@total_equality_test_for_same_type_3 v4 v2 v3 (first (inputs "spec_equal_1" [v4.val,v4.val,v2.val,v3.val] i3)) (first (rest (rest (inputs "spec_equal_1" [v4.val,v4.val,v2.val,v3.val] i3)))) (first (rest (rest (rest (inputs "spec_equal_1" [v4.val,v4.val,v2.val,v3.val] i3)))))).2)).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _gextra1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_equal_1_4 v4 v5 v2 v3).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 v6 v7) := ⟨i1, i2, (transfer g1 (alternatives ((v4 = (F.type_null_0)) ∧ (v5 = (F.type_undef_0))) (@F.spec_equal_2_1 (@F.true_0)) (choose ((v4 = (F.type_undef_0)) ∧ (v5 = (F.type_null_0))) (F.spec_equal_2_1 (F.true_0)) (choose ((v4 = (F.type_number_0)) ∧ (v5 = (F.type_string_0))) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))))))))) (@total_spec_equal_2_1 (@F.true_0) (@total_true_0).2).2 (alternatives ((v4 = (F.type_undef_0)) ∧ (v5 = (F.type_null_0))) (@F.spec_equal_2_1 (@F.true_0)) (choose ((v4 = (F.type_number_0)) ∧ (v5 = (F.type_string_0))) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0)))))))) (@total_spec_equal_2_1 (@F.true_0) (@total_true_0).2).2 (alternatives ((v4 = (F.type_number_0)) ∧ (v5 = (F.type_string_0))) (@F.spec_equal_3_3 v2 (@F.spec_to_number_0) v3) (choose ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))))))) (@total_spec_equal_3_3 v2 (@F.spec_to_number_0) v3 (first (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3)))) (@total_spec_to_number_0).2 (first (rest (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3)))))).2 (alternatives ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (@F.spec_equal_3_3 v3 (@F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0)))))) (@total_spec_equal_3_3 v3 (@F.spec_to_number_0) v2 (first (rest (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3))))) (@total_spec_to_number_0).2 (first (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3))))).2 (alternatives (v4 = (F.type_bool_0)) (@F.spec_equal_3_3 v3 (@F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))))) (@total_spec_equal_3_3 v3 (@F.spec_to_number_0) v2 (first (rest (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3))))) (@total_spec_to_number_0).2 (first (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3))))).2 (alternatives (v5 = (F.type_bool_0)) (@F.spec_equal_3_3 v2 (@F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0)))) (@total_spec_equal_3_3 v2 (@F.spec_to_number_0) v3 (first (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3)))) (@total_spec_to_number_0).2 (first (rest (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3)))))).2 (alternatives (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (@F.spec_equal_3_3 v2 (@F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))) (@total_spec_equal_3_3 v2 (@F.spec_to_primitive_auto_0) v3 (first (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3)))) (@total_spec_to_primitive_auto_0).2 (first (rest (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3)))))).2 (alternatives ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (@F.spec_equal_3_3 v3 (@F.spec_to_primitive_auto_0) v2) (@F.spec_equal_2_1 (@F.false_0)) (@total_spec_equal_3_3 v3 (@F.spec_to_primitive_auto_0) v2 (first (rest (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3))))) (@total_spec_to_primitive_auto_0).2 (first (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3))))).2 (@total_spec_equal_2_1 (@F.false_0) (@total_false_0).2).2)))))))))⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_equal_2_1 v2).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)) (@total_value_prim_1 (@F.prim_bool_1 v2) (@total_prim_bool_1 v2 (first (inputs "spec_equal_2" [v2.val] i3))).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_equal_3_3 v2 v4 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.alt0 v4 v3) v5) := ⟨i1, i2, (convertRequest v4 v3 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_equal_3" [v2.val,v4.val,v3.val] i3))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_equal_4_2 v2 v5) v6) := ⟨i1, i2, (@total_spec_equal_4_2 v2 v5 (first (inputs "spec_equal_3" [v2.val,v4.val,v3.val] i3)) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_equal_4_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_equal_2 v3 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_equal_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))), i2, (@total_spec_equal_2 v3 v4 (first (inputs "spec_equal_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)) (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_equal_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))))))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 v2 v3 v4 g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.expr_binary_op_3_3 (@F.binary_op_strict_equal_0) v2 v3).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) (@total_value_prim_1 (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 (transfer g1 (@total_strict_equality_test_2 v2 v3 (first (rest (inputs "expr_binary_op_3" [(@F.binary_op_strict_equal_0).val,v2.val,v3.val] i3))) (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_strict_equal_0).val,v2.val,v3.val] i3))))).2)).2).2).2).2).2, noneReady⟩)
  (fun v0 _v1 v2 v3 v4 g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.expr_binary_op_3_3 (@F.binary_op_strict_disequal_0) v2 v3).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) (@total_value_prim_1 (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 (transfer g1 (@total_negb_1 (@F.strict_equality_test_2 v2 v3) (@total_strict_equality_test_2 v2 v3 (first (rest (inputs "expr_binary_op_3" [(@F.binary_op_strict_disequal_0).val,v2.val,v3.val] i3))) (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_strict_disequal_0).val,v2.val,v3.val] i3))))).2).2)).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_binary_op_3_3 v2 v4 v5).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v0 v1 (F.spec_to_int32_1 v4) v6) := ⟨i1, i2, (@total_spec_to_int32_1 v4 (first (rest (inputs "expr_binary_op_3" [v2.val,v4.val,v5.val] i3)))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v1 (F.expr_bitwise_op_1_3 v3 v6 v5) v7) := ⟨i1, i2, (@total_expr_bitwise_op_1_3 v3 v6 v5 (Witness.total v3 rfl) d2 (first (rest (rest (inputs "expr_binary_op_3" [v2.val,v4.val,v5.val] i3))))).2⟩
    have d3 : v7.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_bitwise_op_1_3 v3 (@F.ret_2 .t_int v1 v4) v5).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_to_int32_1 v5) v6) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_bitwise_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] i3))))), i2, (@total_spec_to_int32_1 v5 (first (rest (rest (inputs "expr_bitwise_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] i3))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_bitwise_op_2_3 v3 v4 v6) v7) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_bitwise_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] i3))))), i2, (@total_expr_bitwise_op_2_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_bitwise_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] i3)))))) d1).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 g1 _scope entry _prior => by
    have i3 : (@F.expr_bitwise_op_2_3 v3 v4 (@F.ret_2 .t_int v1 v5)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))) (first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "expr_bitwise_op_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)) (SiteModel.Rep.clean (primValue (@F.prim_number_1 v6) (primNumber v6 (transferRep g1 (numberOfInt (@F.alt2 v3 v4 v5) (Stored.integerFits (@F.alt2 v3 v4 v5) (integerBinary v3 v4 v5 (Witness.total v3 rfl) (first (rest (inputs "expr_bitwise_op_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3))) (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "expr_bitwise_op_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))))).2))))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_binary_op_3 v4 v2 v5)).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v0 v1 (F.spec_expr_get_value_1 v4) v6) := ⟨i1, i2, (@total_spec_expr_get_value_1 v4 (first (inputs "expr_binary_op" [v4.val,v2.val,v5.val] i3))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v1 (F.expr_lazy_op_1_3 v3 v6 v5) v7) := ⟨i1, i2, (@total_expr_lazy_op_1_3 v3 v6 v5 (first (rest (inputs "lazy_op" [v2.val,v3.val] (positive g1)))) d2 (first (rest (rest (inputs "expr_binary_op" [v4.val,v2.val,v5.val] i3))))).2⟩
    have d3 : v7.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_lazy_op_1_3 v3 (@F.ret_2 .t_value v1 v5) v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_to_boolean_1 v5) v6) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_lazy_op_1" [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] i3))))), i2, (@total_spec_to_boolean_1 v5 (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_lazy_op_1" [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] i3))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_lazy_op_2_4 v3 v5 v6 v4) v7) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_lazy_op_1" [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] i3))))), i2, (@total_expr_lazy_op_2_4 v3 v5 v6 v4 (first (inputs "expr_lazy_op_1" [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] i3)) (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_lazy_op_1" [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] i3)))))) d1 (first (rest (rest (inputs "expr_lazy_op_1" [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] i3))))).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 _g1 _scope entry _prior => by
    have i3 : (@F.expr_lazy_op_2_4 v3 v6 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))) v5).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val] (first (rest (rest (inputs "expr_lazy_op_2" [v3.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val,v5.val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 v6) (@total_resvalue_value_1 v6 (first (rest (inputs "expr_lazy_op_2" [v3.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val,v5.val] i3)))).2).2).2, noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_lazy_op_2_4 v4 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))) v6).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v1 v2 (F.spec_expr_get_value_1 v6) v7) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] (first (rest (rest (inputs "expr_lazy_op_2" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v6.val] i3)))))), i2, (@total_spec_expr_get_value_1 v6 (first (rest (rest (rest (inputs "expr_lazy_op_2" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v6.val] i3)))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    have h3 : Inputs (.expr v1 v2 (F.expr_lazy_op_2_1_1 v7) v8) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] (first (rest (rest (inputs "expr_lazy_op_2" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v6.val] i3)))))), i2, (@total_expr_lazy_op_2_1_1 v7 d2).2⟩
    have d3 : v8.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.expr_lazy_op_2_1_1 (@F.ret_2 .t_value v1 v3)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "ret" [v1.val,v3.val] (first (inputs "expr_lazy_op_2_1" [(@F.ret_2 .t_value v1 v3).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "expr_lazy_op_2_1" [(@F.ret_2 .t_value v1 v3).val] i3)))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_conditional_3 v2 v3 v4)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v2) v5) := ⟨i1, i2, (@total_spec_expr_get_value_conv_2 (@F.spec_to_boolean_0) v2 (@total_spec_to_boolean_0).2 (first (inputs "expr_conditional" [v2.val,v3.val,v4.val] i3))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_conditional_1_3 v5 v3 v4) v6) := ⟨i1, i2, (@total_expr_conditional_1_3 v5 v3 v4 d1 (first (rest (inputs "expr_conditional" [v2.val,v3.val,v4.val] i3))) (first (rest (rest (inputs "expr_conditional" [v2.val,v3.val,v4.val] i3))))).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_conditional_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))) v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v1 v2 (F.spec_expr_get_value_1 v3) v7) := ⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 v4)).val] (first (inputs "expr_conditional_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val,v5.val,v6.val] i3)))), i2, (@total_spec_expr_get_value_1 v3 (transfer g1 (alternatives (v4 = (F.true_0)) v5 v6 (first (rest (inputs "expr_conditional_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val,v5.val,v6.val] i3))) (first (rest (rest (inputs "expr_conditional_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    have h3 : Inputs (.expr v1 v2 (F.expr_conditional_2_1 v7) v8) := ⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 v4)).val] (first (inputs "expr_conditional_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val,v5.val,v6.val] i3)))), i2, (@total_expr_conditional_2_1 v7 d2).2⟩
    have d3 : v8.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.expr_conditional_2_1 (@F.ret_2 .t_value v1 v3)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "ret" [v1.val,v3.val] (first (inputs "expr_conditional_2" [(@F.ret_2 .t_value v1 v3).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "expr_conditional_2" [(@F.ret_2 .t_value v1 v3).val] i3)))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_assign_3 v3 v2 v4)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 v3 v6) := ⟨i1, i2, (first (inputs "expr_assign" [v3.val,v2.val,v4.val] i3))⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_assign_1_3 v6 v2 v4) v5) := ⟨i1, i2, (@total_expr_assign_1_3 v6 v2 v4 d1 (Witness.total v2 rfl) (first (rest (rest (inputs "expr_assign" [v3.val,v2.val,v4.val] i3))))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_assign_1_3 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@F.None_0 .t_binary_op) v4).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_expr_get_value_1 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.None_0 .t_binary_op).val,v4.val] i3)))), i2, (@total_spec_expr_get_value_1 v4 (first (rest (rest (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.None_0 .t_binary_op).val,v4.val] i3))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_assign_4_2 v3 v5) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.None_0 .t_binary_op).val,v4.val] i3)))), i2, (@total_expr_assign_4_2 (@F.res_normal_1 v3) v5 (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.None_0 .t_binary_op).val,v4.val] i3))))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  step

theorem transferFamily11 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family11 cfg g xs) : Transfer g xs :=
  Execution.Family11.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_assign_1_3 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@F.Some_1 .t_binary_op v4) v5).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_get_value_1 v3) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val] i3)))), i2, (@total_spec_get_value_1 v3 (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val] i3)))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_assign_2_4 v3 v6 v4 v5) v7) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val] i3)))), i2, (@total_expr_assign_2_4 (@F.res_normal_1 v3) v6 v4 v5 (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val] i3))))) d1 (Witness.total v4 rfl) (first (rest (rest (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val] i3))))).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_assign_2_4 (@F.res_normal_1 v3) (@F.ret_2 .t_value v1 v5) v4 v6).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_expr_get_value_1 v6) v7) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_assign_2" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val] i3))))), i2, (@total_spec_expr_get_value_1 v6 (first (rest (rest (rest (inputs "expr_assign_2" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val] i3)))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_assign_3_4 v3 v5 v4 v7) v8) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_assign_2" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val] i3))))), i2, (@total_expr_assign_3_4 (@F.res_normal_1 v3) v5 v4 v7 (first (inputs "expr_assign_2" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val] i3)) (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_assign_2" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val] i3)))))) (Witness.total v4 rfl) d1).2⟩
    have d2 : v8.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_assign_3_4 (@F.res_normal_1 v3) v5 v4 (@F.ret_2 .t_value v1 v6)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.expr_binary_op_3_3 v4 v5 v6) v7) := ⟨(first (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "expr_assign_3" [(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val] i3))))))), i2, (@total_expr_binary_op_3_3 v4 v5 v6 (Witness.total v4 rfl) (first (rest (inputs "expr_assign_3" [(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val] i3))) (first (rest (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "expr_assign_3" [(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val] i3))))))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_assign_3'_2 v3 v7) v8) := ⟨(first (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "expr_assign_3" [(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val] i3))))))), i2, (@total_expr_assign_3'_2 (@F.res_normal_1 v3) v7 (first (inputs "expr_assign_3" [(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val] i3)) d1).2⟩
    have d2 : v8.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_assign_3'_2 (@F.res_normal_1 v4) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.expr_assign_4_2 v4 (F.ret_2 v1 v3)) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (rest (inputs "expr_assign_3'" [(@F.res_normal_1 v4).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3))))), i2, (@total_expr_assign_4_2 (@F.res_normal_1 v4) (@F.ret_2 .t_value v1 v3) (first (inputs "expr_assign_3'" [(@F.res_normal_1 v4).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)) (@total_ret_2 .t_value v1 v3 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (rest (inputs "expr_assign_3'" [(@F.res_normal_1 v4).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3))))) (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (rest (inputs "expr_assign_3'" [(@F.res_normal_1 v4).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3))))))))))).2).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_assign_4_2 (@F.res_normal_1 v3) (@F.ret_2 .t_value v1 v4)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_put_value_2 v3 v4) v5) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_assign_4" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val] i3))))), i2, (@total_spec_put_value_2 v3 v4 (first (inputs "res_normal" [v3.val] (first (inputs "expr_assign_4" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val] i3)))) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_assign_4" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val] i3))))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_assign_5_2 v4 v5) v6) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_assign_4" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val] i3))))), i2, (@total_expr_assign_5_2 v4 v5 (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_assign_4" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val] i3)))))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _scope entry _prior => by
    have i3 : (@F.expr_assign_5_2 v4 (@F.out_ter_2 v1 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (rest (inputs "expr_assign_5" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 v4) (@total_resvalue_value_1 v4 (first (inputs "expr_assign_5" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))).2).2).2, noneReady⟩)
  (fun v0 _v1 v2 v3 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.expr_binary_op_3_3 (@F.binary_op_coma_0) v2 v3).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) i1 (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_coma_0).val,v2.val,v3.val] i3))))).2).2).2, noneReady⟩)
  (fun _v0 _v1 v2 _scope entry _prior => by
    have i3 : (@F.spec_returns_1 v2).val.ok = true := entry.2.2
    exact ⟨(first (inputs "spec_returns" [v2.val] i3)), noneReady⟩)
  (fun v0 _v1 v2 v3 v4 g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_prim_new_object_1 (@F.prim_bool_1 v2)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) (first (rest (inputs "," [v4.val,v3.val] (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2))) i1 (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2).2 (@total_value_prim_1 (@F.prim_bool_1 v2) (first (inputs "spec_prim_new_object" [(@F.prim_bool_1 v2).val] i3))).2 (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)) (@total_resvalue_value_1 (@F.value_object_1 v4) (@total_value_object_1 v4 (Witness.total v4 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 _v1 v2 v3 v4 g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_prim_new_object_1 (@F.prim_number_1 v2)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) (first (rest (inputs "," [v4.val,v3.val] (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v2))) i1 (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v2)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2).2 (@total_value_prim_1 (@F.prim_number_1 v2) (first (inputs "spec_prim_new_object" [(@F.prim_number_1 v2).val] i3))).2 (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)) (@total_resvalue_value_1 (@F.value_object_1 v4) (@total_value_object_1 v4 (Witness.total v4 rfl)).2).2).2).2, noneReady⟩)
  (fun _v0 _v1 v2 v3 v4 v5 _g1 g2 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) (first (rest (rest (rest (rest (inputs "object_set_property" [v3.val,v5.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))))).val,v4.val] (positive g2))))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)) (@total_resvalue_value_1 (@F.value_object_1 v5) (@total_value_object_1 v5 (Witness.total v5 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 _v1 v2 v3 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_to_primitive_2 (@F.value_prim_1 v2) v3).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v2))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v2)) (@total_resvalue_value_1 (@F.value_prim_1 v2) (first (inputs "spec_to_primitive" [(@F.value_prim_1 v2).val,v3.val] i3))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h1 : Inputs (.expr v0 v1 (F.spec_object_default_value_2 v2 v3) v4) := ⟨i1, i2, (@total_spec_object_default_value_2 v2 v3 (Witness.total v2 rfl) (Witness.total v3 rfl)).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 v2 v3 g1 scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_to_boolean_1 v2).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 v3) (primBool v3 (transferRep g1 (convert v2 (first (inputs "spec_to_boolean" [v2.val] i3)) (scope i3 v2 rfl))))))).2).2).2, noneReady⟩)
  (fun v0 _v1 v2 v3 g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_to_number_1 (@F.value_prim_1 v2)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)) (@total_value_prim_1 (@F.prim_number_1 v3) (@total_prim_number_1 v3 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapePrim v2 (Stored.primitiveFits v2 (first (inputs "value_prim" [v2.val] (first (inputs "spec_to_number" [(@F.value_prim_1 v2).val] i3))))); exact (@total_convert_prim_to_number_1 v2 (first (inputs "value_prim" [v2.val] (first (inputs "spec_to_number" [(@F.value_prim_1 v2).val] i3)))) w_0_0 w_0_1).2))).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h1 : Inputs (.expr v0 v1 (F.spec_to_primitive_2 (F.value_object_1 v2) (F.Some_1 (F.preftype_number_0))) v3) := ⟨i1, i2, (@total_spec_to_primitive_2 (@F.value_object_1 v2) (@F.Some_1 .t_preftype (@F.preftype_number_0)) (@total_value_object_1 v2 (Witness.total v2 rfl)).2 (@total_Some_1 .t_preftype (@F.preftype_number_0) (@total_preftype_number_0).2).2).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_to_number_1_1 v3) v4) := ⟨i1, i2, (@total_spec_to_number_1_1 v3 d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 g1 _scope entry _prior => by
    have i3 : (@F.spec_to_number_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)) (@total_value_prim_1 (@F.prim_number_1 v4) (@total_prim_number_1 v4 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapePrim v3 (Stored.primitiveFits v3 (first (inputs "value_prim" [v3.val] (first (inputs "resvalue_value" [(@F.value_prim_1 v3).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 v3)).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3)))))))))))); exact (@total_convert_prim_to_number_1 v3 (first (inputs "value_prim" [v3.val] (first (inputs "resvalue_value" [(@F.value_prim_1 v3).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 v3)).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3))))))))))) w_0_0 w_0_1).2))).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_integer_1 v2).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_number_1 v2) v3) := ⟨i1, i2, (@total_spec_to_number_1 v2 (first (inputs "spec_to_integer" [v2.val] i3))).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_to_integer_1_1 v3) v4) := ⟨i1, i2, (@total_spec_to_integer_1_1 v3 d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 g1 _scope entry _prior => by
    have i3 : (@F.spec_to_integer_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_integer_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)) (@total_value_prim_1 (@F.prim_number_1 v4) (@total_prim_number_1 v4 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapeNumber v3 (Stored.numberFits v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_integer_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))))))))))))); exact (@total_convert_number_to_integer_1 v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_integer_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3))))))))))))) w_0_0 w_0_1).2))).2).2).2).2).2, noneReady⟩)
  (fun v0 _v1 v2 v3 g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_to_string_1 (@F.value_prim_1 v2)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)) (@total_value_prim_1 (@F.prim_string_1 v3) (@total_prim_string_1 v3 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapePrim v2 (Stored.primitiveFits v2 (first (inputs "value_prim" [v2.val] (first (inputs "spec_to_string" [(@F.value_prim_1 v2).val] i3))))); exact (@total_convert_prim_to_string_1 v2 (first (inputs "value_prim" [v2.val] (first (inputs "spec_to_string" [(@F.value_prim_1 v2).val] i3)))) w_0_0 w_0_1).2))).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h1 : Inputs (.expr v0 v1 (F.spec_to_primitive_2 (F.value_object_1 v2) (F.Some_1 (F.preftype_string_0))) v3) := ⟨i1, i2, (@total_spec_to_primitive_2 (@F.value_object_1 v2) (@F.Some_1 .t_preftype (@F.preftype_string_0)) (@total_value_object_1 v2 (Witness.total v2 rfl)).2 (@total_Some_1 .t_preftype (@F.preftype_string_0) (@total_preftype_string_0).2).2).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_to_string_1_1 v3) v4) := ⟨i1, i2, (@total_spec_to_string_1_1 v3 d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 g1 _scope entry _prior => by
    have i3 : (@F.spec_to_string_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_string_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapePrim v3 (Stored.primitiveFits v3 (first (inputs "value_prim" [v3.val] (first (inputs "resvalue_value" [(@F.value_prim_1 v3).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 v3)).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_string_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3)))))))))))); exact (@total_convert_prim_to_string_1 v3 (first (inputs "value_prim" [v3.val] (first (inputs "resvalue_value" [(@F.value_prim_1 v3).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 v3)).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_string_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3))))))))))) w_0_0 w_0_1).2))).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 _v2 v3 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_object_1 (@F.value_prim_1 v2)).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_prim_new_object_1 v2) v3) := ⟨i1, i2, (@total_spec_prim_new_object_1 v2 (first (inputs "value_prim" [v2.val] (first (inputs "spec_to_object" [(@F.value_prim_1 v2).val] i3))))).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  step

end JsProof.JSCert.Typed.Total.Site.Visible
