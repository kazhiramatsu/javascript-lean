import JSiteVisible

namespace JsProof.JSCert.Typed.Total.Site.Visible
open Concrete Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily16 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family16 cfg g xs) : Transfer g xs :=
  Execution.Family16.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 _gextra1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3d_e_7 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))) v4 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_error_1 (F.native_error_range_0)) v10) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5)))).val] (first (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))), i2, (@total_spec_error_1 (@F.native_error_range_0) (@total_native_error_range_0).2).2⟩
    have d2 : v10.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _gextra1 g2 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3d_e_7 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))) v4 v10 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_array_3f_g_6 v3 v4 v9 v6 v7 v8) v11) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5)))).val] (first (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))), i2, (@total_spec_object_define_own_prop_array_3f_g_6 v3 v4 v9 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) (Witness.total v3 rfl) (first (rest (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))) (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))))) (transfer g2 (updateValue v10 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) (primNumber (@F.JsNumber_of_int_1 v4) (numberOfInt v4 (Stored.integerFits v4 (first (rest (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))))))).2) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))))).2⟩
    have d3 : v11.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3f_g_6 v2 v4 v3 v5 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v5 v6) v8) := ⟨i1, i2, (@total_spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 (@F.lit27) v5 v6 (@total_builtin_define_own_prop_default_0).2 (Witness.total v2 rfl) (@total_lit27).2 (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3f_g" [v2.val,v4.val,v3.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3f_g" [v2.val,v4.val,v3.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3))))))).2⟩
    have d2 : v8.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _gextra1 _gextra2 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3f_g_6 v2 v3 v4 v5 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v8) := ⟨i1, i2, (@total_spec_object_define_own_prop_reject_1 v6 (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3f_g" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3))))))).2⟩
    have d2 : v8.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 gextra1 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3f_g_6 v2 v3 v4 v5 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_array_3h_i_6 v2 v3 v4 v5 v6 v7) v8) := ⟨i1, i2, (@total_spec_object_define_own_prop_array_3h_i_6 v2 v3 v4 v5 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) (Witness.total v2 rfl) (first (inputs "<" [v3.val,v4.val] (positive gextra1))) (first (rest (inputs "<" [v3.val,v4.val] (positive gextra1)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3f_g" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3f_g" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3f_g" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3)))))))).2⟩
    have d2 : v8.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3h_i_6 v2 v3 v4 v5 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_array_3j_7 v2 v3 v4 v5 (F.true_0) v6 v7) v8) := ⟨i1, i2, (@total_spec_object_define_own_prop_array_3j_7 v2 v3 v4 v5 (@F.true_0) v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3))))) (@total_true_0).2 (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3)))))))).2⟩
    have d2 : v8.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3h_i_6 v2 v3 v4 v5 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_array_3j_7 v2 v3 v4 (F.descriptor_with_writable_2 v5 (F.Some_1 (F.true_0))) (F.false_0) v6 v7) v8) := ⟨i1, i2, (@total_spec_object_define_own_prop_array_3j_7 v2 v3 v4 (@F.descriptor_with_writable_2 v5 (@F.Some_1 .t_bool (@F.true_0))) (@F.false_0) v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3)))) (updateWritable v5 (@F.true_0) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3))))) (yesRep)).2 (@total_false_0).2 (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3)))))))).2⟩
    have d2 : v8.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3j_7 v2 v3 v4 v5 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v5 v7) v9) := ⟨i1, i2, (@total_spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 (@F.lit27) v5 v7 (@total_builtin_define_own_prop_default_0).2 (Witness.total v2 rfl) (@total_lit27).2 (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3j" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val] i3))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3j" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val] i3)))))))).2⟩
    have d1 : v9.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_array_3k_l_8 v2 v9 v3 v4 v5 v6 v7 v8) v10) := ⟨i1, i2, (@total_spec_object_define_own_prop_array_3k_l_8 v2 v9 v3 v4 v5 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) (Witness.total v2 rfl) d1 (first (rest (inputs "spec_object_define_own_prop_array_3j" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3j" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3j" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3j" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3j" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val] i3))))))) (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3j" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val] i3))))))))).2⟩
    have d2 : v10.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 v7 v8 v9 _scope entry _prior => by
    have i3 : (@F.spec_object_define_own_prop_array_3k_l_8 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v4 v5 v6 v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9))).val.ok = true := entry.2.2
    exact ⟨(first (rest (inputs "spec_object_define_own_prop_array_3k_l" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] i3))), noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3k_l_8 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5 v6 v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_6 v3 v4 v5 v6 v7 v8) v10) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (rest (inputs "spec_object_define_own_prop_array_3k_l" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] i3))))), i2, (@total_spec_object_define_own_prop_array_3l_6 v3 v4 v5 v6 v7 v8 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_object_define_own_prop_array_3k_l" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3k_l" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3k_l" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3k_l" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] i3))))))) (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3k_l" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] i3))))))))).2⟩
    have d1 : v10.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_6 v2 v3 v4 v5 v6 v7).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_ii_6 v2 v3 (F.sym43 v4 (F.sym45)) v5 v6 v7) v8) := ⟨i1, i2, (@total_spec_object_define_own_prop_array_3l_ii_6 v2 v3 (@F.sym43 v4 (@F.sym45)) v5 v6 v7 (Witness.total v2 rfl) (first (inputs "<" [v3.val,v4.val] (positive g1))) (SiteModel.Rep.clean (minusRep v4 (@F.sym45) (Stored.integerFits v4 (first (rest (inputs "<" [v3.val,v4.val] (positive g1))))) (oneRep))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3)))))))).2⟩
    have d2 : v8.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_ii_6 v2 v3 v4 v5 v6 v7).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_string_1 (F.value_prim_1 (F.JsNumber_of_int_1 v4))) v8) := ⟨i1, i2, (@total_spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) (primNumber (@F.JsNumber_of_int_1 v4) (numberOfInt v4 (Stored.integerFits v4 (first (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3)))))))))).2⟩
    have d1 : v8.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_ii_1_7 v2 v3 v4 v5 v6 v7 v8) v9) := ⟨i1, i2, (@total_spec_object_define_own_prop_array_3l_ii_1_7 v2 v3 v4 v5 v6 v7 v8 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_array_3l_ii" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3))))))) d1).2⟩
    have d2 : v9.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_ii_1_7 v3 v5 v6 v7 v8 v9 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_delete_3 v3 v4 (F.false_0)) v10) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))), i2, (@total_spec_object_delete_3 v3 v4 (@F.false_0) (Witness.total v3 rfl) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))))))))))) (@total_false_0).2).2⟩
    have d1 : v10.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_ii_2_7 v3 v5 v6 v7 v8 v9 v10) v11) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))), i2, (@total_spec_object_define_own_prop_array_3l_ii_2_7 v3 v5 v6 v7 v8 v9 v10 (Witness.total v3 rfl) (first (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))) d1).2⟩
    have d2 : v11.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_ii_2_7 v3 v4 v5 v6 v7 v8 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_6 v3 v4 v5 v6 v7 v8) v9) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))))), i2, (@total_spec_object_define_own_prop_array_3l_6 v3 v4 v5 v6 v7 v8 (Witness.total v3 rfl) (first (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))).2⟩
    have d1 : v9.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_ii_2_7 v3 v4 v5 v6 v7 v8 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_iii_1_5 v3 v5 v6 v7 v8) v9) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))))), i2, (@total_spec_object_define_own_prop_array_3l_iii_1_5 v3 v5 v6 v7 v8 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))).2⟩
    have d1 : v9.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_iii_1_5 v2 v3 v4 v6 v7).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_2_4 v2 v5 v6 v7) v8) := ⟨i1, i2, (@total_spec_object_define_own_prop_array_3l_iii_2_4 v2 v5 v6 v7 (Witness.total v2 rfl) (transfer g1 (updateValue v4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v3 (@F.sym45))))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3l_iii_1" [v2.val,v3.val,v4.val,v6.val,v7.val] i3)))) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v3 (@F.sym45)))) (primNumber (@F.JsNumber_of_int_1 (@F.sym40 v3 (@F.sym45))) (numberOfInt (@F.sym40 v3 (@F.sym45)) (plusRep v3 (@F.sym45) (Stored.integerFits v3 (first (rest (inputs "spec_object_define_own_prop_array_3l_iii_1" [v2.val,v3.val,v4.val,v6.val,v7.val] i3)))) (oneRep)))))).2) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_iii_1" [v2.val,v3.val,v4.val,v6.val,v7.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_iii_1" [v2.val,v3.val,v4.val,v6.val,v7.val] i3))))))).2⟩
    have d2 : v8.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_iii_2_4 v2 v3 (@F.false_0) v5).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_3_3 v2 (F.descriptor_with_writable_2 v3 (F.Some_1 (F.false_0))) v5) v4) := ⟨i1, i2, (@total_spec_object_define_own_prop_array_3l_iii_3_3 v2 (@F.descriptor_with_writable_2 v3 (@F.Some_1 .t_bool (@F.false_0))) v5 (Witness.total v2 rfl) (updateWritable v3 (@F.false_0) (first (rest (inputs "spec_object_define_own_prop_array_3l_iii_2" [v2.val,v3.val,(@F.false_0).val,v5.val] i3))) (noRep)).2 (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_iii_2" [v2.val,v3.val,(@F.false_0).val,v5.val] i3)))))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_iii_2_4 v2 v3 (@F.true_0) v5).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_3_3 v2 v3 v5) v4) := ⟨i1, i2, (@total_spec_object_define_own_prop_array_3l_iii_3_3 v2 v3 v5 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_array_3l_iii_2" [v2.val,v3.val,(@F.true_0).val,v5.val] i3))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_iii_2" [v2.val,v3.val,(@F.true_0).val,v5.val] i3)))))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_iii_3_3 v2 v3 v6).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v3 (F.false_0)) v4) := ⟨i1, i2, (@total_spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 (@F.lit27) v3 (@F.false_0) (@total_builtin_define_own_prop_default_0).2 (Witness.total v2 rfl) (@total_lit27).2 (first (rest (inputs "spec_object_define_own_prop_array_3l_iii_3" [v2.val,v3.val,v6.val] i3))) (@total_false_0).2).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_4_3 v2 v6 v4) v5) := ⟨i1, i2, (@total_spec_object_define_own_prop_array_3l_iii_4_3 v2 v6 v4 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_define_own_prop_array_3l_iii_3" [v2.val,v3.val,v6.val] i3)))) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_iii_4_3 v3 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_reject_1 v5) v7) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val] (first (rest (rest (inputs "spec_object_define_own_prop_array_3l_iii_4" [v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3)))))), i2, (@total_spec_object_define_own_prop_reject_1 v5 (first (rest (inputs "spec_object_define_own_prop_array_3l_iii_4" [v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3)))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_6 v2 v3 v4 v5 v6 v7).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_array_3m_n_2 v2 v6) v8) := ⟨i1, i2, (@total_spec_object_define_own_prop_array_3m_n_2 v2 v6 (Witness.total v2 rfl) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3))))))).2⟩
    have d2 : v8.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h1 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) (F.descriptor_intro_6 (F.None_0) (F.Some_1 (F.false_0)) (F.None_0) (F.None_0) (F.None_0) (F.None_0)) (F.false_0)) v3) := ⟨i1, i2, (@total_spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 (@F.lit27) (@F.descriptor_intro_6 (@F.None_0 .t_value) (@F.Some_1 .t_bool (@F.false_0)) (@F.None_0 .t_value) (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.None_0 .t_bool)) (@F.false_0) (@total_builtin_define_own_prop_default_0).2 (Witness.total v2 rfl) (@total_lit27).2 (@total_descriptor_intro_6 (@F.None_0 .t_value) (@F.Some_1 .t_bool (@F.false_0)) (@F.None_0 .t_value) (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.None_0 .t_bool) (@total_None_0 .t_value).2 (@total_Some_1 .t_bool (@F.false_0) (@total_false_0).2).2 (@total_None_0 .t_value).2 (@total_None_0 .t_value).2 (@total_None_0 .t_bool).2 (@total_None_0 .t_bool).2 none (by rw [noneVal]; rfl) (some false) (by rw [someFalse]; rfl) none (by rw [noneVal]; rfl) none (by rw [noneVal]; rfl) none (by rw [noneVal]; rfl) none (by rw [noneVal]; rfl)).2 (@total_false_0).2).2⟩
    have d1 : v3.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 _v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_prim_value_get_2 v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨i1, i2, (@total_spec_to_object_1 v2 (first (inputs "spec_prim_value_get" [v2.val,v3.val] i3))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_prim_value_get_1_3 v2 v3 v4) v5) := ⟨i1, i2, (@total_spec_prim_value_get_1_3 v2 v3 v4 (first (inputs "spec_prim_value_get" [v2.val,v3.val] i3)) (first (rest (inputs "spec_prim_value_get" [v2.val,v3.val] i3))) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  step

theorem transferFamily17 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family17 cfg g xs) : Transfer g xs :=
  Execution.Family17.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_prim_value_get_1_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_get_1_4 (F.builtin_get_default_0) v3 v5 v4) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))).val] (first (rest (rest (inputs "spec_prim_value_get_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val] i3)))))), i2, (@total_spec_object_get_1_4 (@F.builtin_get_default_0) v3 v5 v4 (@total_builtin_get_default_0).2 (first (inputs "spec_prim_value_get_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val] i3)) (Witness.total v5 rfl) (first (rest (inputs "spec_prim_value_get_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val] i3)))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 _v2 _v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h1 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_ref_0)) v4) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_ref_0) (@total_native_error_ref_0).2).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _g2 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h3 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_ref_0)) v4) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_ref_0) (@total_native_error_ref_0).2).2⟩
    have d3 : v4.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 v2 v3 v4 g1 _g2 _scope entry prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_put_value_2 (@F.resvalue_ref_1 v3) v4).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v1 v2 (F.spec_object_put_4 (F.prealloc_global_0) (F.ref_name_1 v3) v4 (F.throw_false_0)) v0) := ⟨i1, i2, (@total_spec_object_put_4 (show E .t_object_loc from (@F.prealloc_global_0)) (@F.ref_name_1 v3) v4 (@F.throw_false_0) (@total_prealloc_global_0).2 (by exact (@total_ref_name_1 v3 (first (inputs "ref_is_unresolvable" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_unresolvable" [v3.val] (positive g1))))]; decide)).2) (first (rest (inputs "spec_put_value" [(@F.resvalue_ref_1 v3).val,v4.val] i3))) (@total_throw_false_0).2).2⟩
    have d3 : v0.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 g2 _g3 _scope entry prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_put_value_2 (@F.resvalue_ref_1 v3) v4).val.ok = true := entry.2.2
    have h4 : Inputs (.expr v1 v2 (F.spec_prim_value_put_4 v0 (F.ref_name_1 v3) v4 (F.ref_strict_1 v3)) v5) := ⟨i1, i2, (@total_spec_prim_value_put_4 v0 (@F.ref_name_1 v3) v4 (@F.ref_strict_1 v3) (first (inputs "ref_base_type_value" [v0.val] (transfer g2.symm (by exact (@total_ref_base_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)))) (by exact (@total_ref_name_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2) (first (rest (inputs "spec_put_value" [(@F.resvalue_ref_1 v3).val,v4.val] i3))) (by exact (@total_ref_strict_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)).2⟩
    have d4 : v5.val.ok = true := head prior h4
    exact ⟨d4, oneReady h4⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _g2 _g3 _scope entry prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_put_value_2 (@F.resvalue_ref_1 v3) v4).val.ok = true := entry.2.2
    have h4 : Inputs (.expr v1 v2 (F.spec_object_put_4 v0 (F.ref_name_1 v3) v4 (F.ref_strict_1 v3)) v5) := ⟨i1, i2, (@total_spec_object_put_4 v0 (@F.ref_name_1 v3) v4 (@F.ref_strict_1 v3) (Witness.total v0 rfl) (by exact (@total_ref_name_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2) (first (rest (inputs "spec_put_value" [(@F.resvalue_ref_1 v3).val,v4.val] i3))) (by exact (@total_ref_strict_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)).2⟩
    have d4 : v5.val.ok = true := head prior h4
    exact ⟨d4, oneReady h4⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _scope entry prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_put_value_2 (@F.resvalue_ref_1 v3) v4).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_env_record_set_mutable_binding_4 v0 (F.ref_name_1 v3) v4 (F.ref_strict_1 v3)) v5) := ⟨i1, i2, (@total_spec_env_record_set_mutable_binding_4 v0 (@F.ref_name_1 v3) v4 (@F.ref_strict_1 v3) (Witness.total v0 rfl) (by exact (@total_ref_name_1 v3 (first (inputs "resvalue_ref" [v3.val] (first (inputs "spec_put_value" [(@F.resvalue_ref_1 v3).val,v4.val] i3)))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "resvalue_ref" [v3.val] (first (inputs "spec_put_value" [(@F.resvalue_ref_1 v3).val,v4.val] i3)))))]; decide)).2) (first (rest (inputs "spec_put_value" [(@F.resvalue_ref_1 v3).val,v4.val] i3))) (by exact (@total_ref_strict_1 v3 (first (inputs "resvalue_ref" [v3.val] (first (inputs "spec_put_value" [(@F.resvalue_ref_1 v3).val,v4.val] i3)))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "resvalue_ref" [v3.val] (first (inputs "spec_put_value" [(@F.resvalue_ref_1 v3).val,v4.val] i3)))))]; decide)).2)).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_prim_value_put_4 (@F.value_prim_1 v2) v3 v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_object_1 v2) v6) := ⟨i1, i2, (@total_spec_to_object_1 (@F.value_prim_1 v2) (first (inputs "spec_prim_value_put" [(@F.value_prim_1 v2).val,v3.val,v4.val,v5.val] i3))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_prim_value_put_1_5 v2 v3 v4 v5 v6) v7) := ⟨i1, i2, (@total_spec_prim_value_put_1_5 v2 v3 v4 v5 v6 (first (inputs "value_prim" [v2.val] (first (inputs "spec_prim_value_put" [(@F.value_prim_1 v2).val,v3.val,v4.val,v5.val] i3)))) (first (rest (inputs "spec_prim_value_put" [(@F.value_prim_1 v2).val,v3.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "spec_prim_value_put" [(@F.value_prim_1 v2).val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "spec_prim_value_put" [(@F.value_prim_1 v2).val,v3.val,v4.val,v5.val] i3))))) d1).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_prim_value_put_1_5 v3 v4 v5 v6 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_put_1_6 (F.builtin_put_default_0) v3 v7 v4 v5 v6) v8) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7))).val] (first (rest (rest (rest (rest (inputs "spec_prim_value_put_1" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7)))).val] i3)))))))), i2, (@total_spec_object_put_1_6 (@F.builtin_put_default_0) (@F.value_prim_1 v3) v7 v4 v5 v6 (@total_builtin_put_default_0).2 (@total_value_prim_1 v3 (first (inputs "spec_prim_value_put_1" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7)))).val] i3))).2 (Witness.total v7 rfl) (first (rest (inputs "spec_prim_value_put_1" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7)))).val] i3))) (first (rest (rest (inputs "spec_prim_value_put_1" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7)))).val] i3)))) (first (rest (rest (rest (inputs "spec_prim_value_put_1" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7)))).val] i3)))))).2⟩
    have d1 : v8.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_has_binding_2 v2 v3).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_env_record_has_binding_1_3 v2 v3 v5) v4) := ⟨(first (inputs "env_record_binds" [v0.val,v2.val,v5.val] (positive g1))), i2, (@total_spec_env_record_has_binding_1_3 v2 v3 v5 (Witness.total v2 rfl) (first (rest (inputs "spec_env_record_has_binding" [v2.val,v3.val] i3))) (first (rest (rest (inputs "env_record_binds" [v0.val,v2.val,v5.val] (positive g1)))))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 _v2 v3 v4 v5 g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)) (@total_value_prim_1 (@F.prim_bool_1 v5) (@total_prim_bool_1 v5 (transfer g1 (alternatives (holds (F.decl_env_record_indom_2 v4 v3)) (@F.true_0) (@F.false_0) (@total_true_0).2 (@total_false_0).2))).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_has_binding_1_3 v2 v3 (@F.env_record_object_2 v4 v5)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_has_prop_2 v4 v3) v6) := ⟨i1, i2, (@total_spec_object_has_prop_2 v4 v3 (Witness.total v4 rfl) (first (rest (inputs "spec_env_record_has_binding_1" [v2.val,v3.val,(@F.env_record_object_2 v4 v5).val] i3)))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 g2 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_create_mutable_binding_3 v2 v3 v4).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v0 v1 (F.spec_env_record_create_mutable_binding_1_4 v2 v3 v5 v7) v6) := ⟨(first (inputs "env_record_binds" [v0.val,v2.val,v7.val] (positive g2))), i2, (@total_spec_env_record_create_mutable_binding_1_4 v2 v3 v5 v7 (Witness.total v2 rfl) (first (rest (inputs "spec_env_record_create_mutable_binding" [v2.val,v3.val,v4.val] i3))) (transfer g1 (Stored.someDefault rfl (@F.false_0) v4 (@total_false_0).2 (first (rest (rest (inputs "spec_env_record_create_mutable_binding" [v2.val,v3.val,v4.val] i3))))).2) (first (rest (rest (inputs "env_record_binds" [v0.val,v2.val,v7.val] (positive g2)))))).2⟩
    have d3 : v6.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 _g1 g2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_env_record_create_mutable_binding_1_4 v2 v3 v4 (@F.env_record_decl_1 v5)).val.ok = true := entry.2.2
    exact ⟨(@total_out_void_1 v6 (transfer g2 (Stored.safeDeclare v0 v2 v3 (@F.mutability_of_bool_1 v4) (@F.value_prim_1 (@F.undef_0)) i1 (Witness.total v2 rfl) (first (rest (inputs "spec_env_record_create_mutable_binding_1" [v2.val,v3.val,v4.val,(@F.env_record_decl_1 v5).val] i3))) (@total_mutability_of_bool_1 v4 (first (rest (rest (inputs "spec_env_record_create_mutable_binding_1" [v2.val,v3.val,v4.val,(@F.env_record_decl_1 v5).val] i3))))).2 (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2)).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_create_mutable_binding_1_4 v3 v4 v5 (@F.env_record_object_2 v6 v7)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_has_prop_2 v6 v4) v0) := ⟨i1, i2, (@total_spec_object_has_prop_2 v6 v4 (Witness.total v6 rfl) (first (rest (inputs "spec_env_record_create_mutable_binding_1" [v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val] i3)))).2⟩
    have d1 : v0.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_env_record_create_mutable_binding_2_5 v3 v4 v5 v6 v0) v8) := ⟨i1, i2, (@total_spec_env_record_create_mutable_binding_2_5 v3 v4 v5 v6 v0 (Witness.total v3 rfl) (first (rest (inputs "spec_env_record_create_mutable_binding_1" [v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val] i3))) (first (rest (rest (inputs "spec_env_record_create_mutable_binding_1" [v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val] i3)))) (Witness.total v6 rfl) d1).2⟩
    have d2 : v8.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_create_mutable_binding_2_5 v3 v4 v5 v6 (@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v7 v2 (F.spec_object_define_own_prop_4 v6 v4 v0 (F.throw_true_0)) v8) := ⟨(first (inputs "out_ter" [v7.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (rest (rest (rest (rest (inputs "spec_env_record_create_mutable_binding_2" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))), i2, (@total_spec_object_define_own_prop_4 v6 v4 (@F.descriptor_of_attributes_1 v0) (@F.throw_true_0) (Witness.total v6 rfl) (first (rest (inputs "spec_env_record_create_mutable_binding_2" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))) (SiteModel.Rep.clean (description v0 (transferRep g1 (dataField (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.undef_0)) (@F.true_0) (@F.true_0) v5) (dataIntro (@F.value_prim_1 (@F.undef_0)) (@F.true_0) (@F.true_0) v5 (primValue (@F.undef_0) (undefRep)) (@total_true_0).2 (@total_true_0).2 (first (rest (rest (inputs "spec_env_record_create_mutable_binding_2" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))))) (@total_throw_true_0).2).2⟩
    have d2 : v8.val.ok = true := head prior h2
    have h3 : Inputs (.expr v7 v2 (F.spec_env_record_create_mutable_binding_3_1 v8) v9) := ⟨(first (inputs "out_ter" [v7.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (rest (rest (rest (rest (inputs "spec_env_record_create_mutable_binding_2" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))), i2, (@total_spec_env_record_create_mutable_binding_3_1 v8 d2).2⟩
    have d3 : v9.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.spec_env_record_create_mutable_binding_3_1 (@F.out_ter_2 v1 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    exact ⟨(@total_out_void_1 v1 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "spec_env_record_create_mutable_binding_3" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))))).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_set_mutable_binding_4 v2 v3 v4 v5).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_env_record_set_mutable_binding_1_5 v2 v3 v4 v5 v7) v6) := ⟨(first (inputs "env_record_binds" [v0.val,v2.val,v7.val] (positive g1))), i2, (@total_spec_env_record_set_mutable_binding_1_5 v2 v3 v4 v5 v7 (Witness.total v2 rfl) (first (rest (inputs "spec_env_record_set_mutable_binding" [v2.val,v3.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "spec_env_record_set_mutable_binding" [v2.val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "spec_env_record_set_mutable_binding" [v2.val,v3.val,v4.val,v5.val] i3))))) (first (rest (rest (inputs "env_record_binds" [v0.val,v2.val,v7.val] (positive g1)))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 g2 _scope entry prior => by
    have i1 : v2.val.ok = true := entry.1
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_set_mutable_binding_1_5 v4 v5 v6 v7 (@F.env_record_decl_1 v8)).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v2 v3 (F.spec_returns_1 (F.out_void_1 (F.env_record_write_decl_env_5 v2 v4 v5 v1 v6))) v9) := ⟨i1, i2, (@total_spec_returns_1 (@F.out_void_1 (@F.env_record_write_decl_env_5 v2 v4 v5 v1 v6)) (@total_out_void_1 (@F.env_record_write_decl_env_5 v2 v4 v5 v1 v6) (Stored.safeDeclare v2 v4 v5 v1 v6 i1 (Witness.total v4 rfl) (first (rest (inputs "decl_env_record_binds" [v8.val,v5.val,v1.val,v0.val] (positive g1)))) (first (inputs "mutability_is_mutable" [v1.val] (positive g2))) (first (rest (rest (inputs "spec_env_record_set_mutable_binding_1" [v4.val,v5.val,v6.val,v7.val,(@F.env_record_decl_1 v8).val] i3))))).2).2).2⟩
    have d3 : v9.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun _v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 _g2 _scope entry prior => by
    have i1 : v2.val.ok = true := entry.1
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_set_mutable_binding_1_5 v4 v5 v6 v7 (@F.env_record_decl_1 v8)).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v2 v3 (F.spec_error_or_void_2 v7 (F.native_error_type_0)) v9) := ⟨i1, i2, (@total_spec_error_or_void_2 v7 (@F.native_error_type_0) (first (rest (rest (rest (inputs "spec_env_record_set_mutable_binding_1" [v4.val,v5.val,v6.val,v7.val,(@F.env_record_decl_1 v8).val] i3))))) (@total_native_error_type_0).2).2⟩
    have d3 : v9.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_set_mutable_binding_1_5 v2 v3 v4 v5 (@F.env_record_object_2 v6 v7)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_put_4 v6 v3 v4 v5) v8) := ⟨i1, i2, (@total_spec_object_put_4 v6 v3 v4 v5 (Witness.total v6 rfl) (first (rest (inputs "spec_env_record_set_mutable_binding_1" [v2.val,v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val] i3))) (first (rest (rest (inputs "spec_env_record_set_mutable_binding_1" [v2.val,v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val] i3)))) (first (rest (rest (rest (inputs "spec_env_record_set_mutable_binding_1" [v2.val,v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val] i3)))))).2⟩
    have d1 : v8.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_get_binding_value_3 v3 v4 v5).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_env_record_get_binding_value_1_4 v3 v4 v5 v0) v6) := ⟨(first (inputs "env_record_binds" [v1.val,v3.val,v0.val] (positive g1))), i2, (@total_spec_env_record_get_binding_value_1_4 v3 v4 v5 v0 (Witness.total v3 rfl) (first (rest (inputs "spec_env_record_get_binding_value" [v3.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "spec_env_record_get_binding_value" [v3.val,v4.val,v5.val] i3)))) (first (rest (rest (inputs "env_record_binds" [v1.val,v3.val,v0.val] (positive g1)))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun _v0 _v1 v2 v3 v4 v5 v6 v7 v8 _g1 _g2 _scope entry prior => by
    have i1 : v2.val.ok = true := entry.1
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_get_binding_value_1_4 v4 v5 v6 (@F.env_record_decl_1 v7)).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v2 v3 (F.spec_error_or_cst_3 v6 (F.native_error_ref_0) (F.undef_0)) v8) := ⟨i1, i2, (@total_spec_error_or_cst_3 v6 (@F.native_error_ref_0) (@F.value_prim_1 (@F.undef_0)) (first (rest (rest (inputs "spec_env_record_get_binding_value_1" [v4.val,v5.val,v6.val,(@F.env_record_decl_1 v7).val] i3)))) (@total_native_error_ref_0).2 (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2⟩
    have d3 : v8.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 v2 v3 _v4 v5 _v6 v7 v8 g1 _g2 _scope entry prior => by
    have i1 : v2.val.ok = true := entry.1
    have i2 : v3.val.ok = true := entry.2.1
    have h3 : Inputs (.expr v2 v3 (F.spec_returns_1 (F.out_ter_2 v2 v1)) v8) := ⟨i1, i2, (@total_spec_returns_1 (@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 v1))) (@total_out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 v1)) i1 (@total_res_normal_1 (@F.resvalue_value_1 v1) (@total_resvalue_value_1 v1 (first (rest (rest (rest (inputs "decl_env_record_binds" [v7.val,v5.val,v0.val,v1.val] (positive g1))))))).2).2).2).2⟩
    have d3 : v8.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  step

theorem transferFamily18 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family18 cfg g xs) : Transfer g xs :=
  Execution.Family18.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_get_binding_value_1_4 v3 v4 v5 (@F.env_record_object_2 v6 v7)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_has_prop_2 v6 v4) v0) := ⟨i1, i2, (@total_spec_object_has_prop_2 v6 v4 (Witness.total v6 rfl) (first (rest (inputs "spec_env_record_get_binding_value_1" [v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val] i3)))).2⟩
    have d1 : v0.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_env_record_get_binding_value_2_4 v4 v5 v6 v0) v8) := ⟨i1, i2, (@total_spec_env_record_get_binding_value_2_4 v4 v5 v6 v0 (first (rest (inputs "spec_env_record_get_binding_value_1" [v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val] i3))) (first (rest (rest (inputs "spec_env_record_get_binding_value_1" [v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val] i3)))) (Witness.total v6 rfl) d1).2⟩
    have d2 : v8.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_get_binding_value_2_4 v2 v3 v4 (@F.out_ter_2 v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v5 v1 (F.spec_error_or_cst_3 v3 (F.native_error_ref_0) (F.undef_0)) v6) := ⟨(first (inputs "out_ter" [v5.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (rest (rest (rest (inputs "spec_env_record_get_binding_value_2" [v2.val,v3.val,v4.val,(@F.out_ter_2 v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))), i2, (@total_spec_error_or_cst_3 v3 (@F.native_error_ref_0) (@F.value_prim_1 (@F.undef_0)) (first (rest (inputs "spec_env_record_get_binding_value_2" [v2.val,v3.val,v4.val,(@F.out_ter_2 v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))) (@total_native_error_ref_0).2 (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_get_binding_value_2_4 v2 v3 v4 (@F.out_ter_2 v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v5 v1 (F.spec_object_get_2 v4 v2) v6) := ⟨(first (inputs "out_ter" [v5.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (rest (rest (rest (inputs "spec_env_record_get_binding_value_2" [v2.val,v3.val,v4.val,(@F.out_ter_2 v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))), i2, (@total_spec_object_get_2 v4 v2 (Witness.total v4 rfl) (first (inputs "spec_env_record_get_binding_value_2" [v2.val,v3.val,v4.val,(@F.out_ter_2 v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_delete_binding_2 v2 v3).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_env_record_delete_binding_1_3 v2 v3 v5) v4) := ⟨(first (inputs "env_record_binds" [v0.val,v2.val,v5.val] (positive g1))), i2, (@total_spec_env_record_delete_binding_1_3 v2 v3 v5 (Witness.total v2 rfl) (first (rest (inputs "spec_env_record_delete_binding" [v2.val,v3.val] i3))) (first (rest (rest (inputs "env_record_binds" [v0.val,v2.val,v5.val] (positive g1)))))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 _v3 v4 v5 v6 v7 v8 g1 g2 _scope entry _prior => by
    have i1 : v2.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)))) (transfer (branchValue (branchAnd g2).1) (alternatives (v0 = (F.mutability_deletable_0)) (@F.env_record_write_3 v2 v4 (@F.env_record_decl_1 (@F.decl_env_record_rem_2 v6 v5))) v2 (by exact (@total_env_record_write_3 v2 v4 (@F.env_record_decl_1 (@F.decl_env_record_rem_2 v6 v5)) i1 (Witness.total v4 rfl) (@total_env_record_decl_1 (@F.decl_env_record_rem_2 v6 v5) (@total_decl_env_record_rem_2 v6 v5 (first (inputs "decl_env_record_binds" [v6.val,v5.val,v0.val,v1.val] (positive g1))) (first (rest (inputs "decl_env_record_binds" [v6.val,v5.val,v0.val,v1.val] (positive g1))))).2).2 (by rw [widthState v2 (Stored.stateFits v2 i1)]; decide)).2) i1)) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)) (@total_value_prim_1 (@F.prim_bool_1 v8) (@total_prim_bool_1 v8 (transfer (branchValue (branchAnd g2).2) (alternatives (v0 = (F.mutability_deletable_0)) (@F.true_0) (@F.false_0) (@total_true_0).2 (@total_false_0).2))).2).2).2).2).2, noneReady⟩)
  (fun v0 _v1 _v2 _v3 _v4 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_delete_binding_1_3 v2 v3 (@F.env_record_object_2 v4 v5)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_delete_3 v4 v3 (F.throw_false_0)) v6) := ⟨i1, i2, (@total_spec_object_delete_3 v4 v3 (@F.throw_false_0) (Witness.total v4 rfl) (first (rest (inputs "spec_env_record_delete_binding_1" [v2.val,v3.val,(@F.env_record_object_2 v4 v5).val] i3))) (@total_throw_false_0).2).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_env_record_implicit_this_value_1_2 v2 v4) v3) := ⟨(first (inputs "env_record_binds" [v0.val,v2.val,v4.val] (positive g1))), i2, (@total_spec_env_record_implicit_this_value_1_2 v2 v4 (Witness.total v2 rfl) (first (rest (rest (inputs "env_record_binds" [v0.val,v2.val,v4.val] (positive g1)))))).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 _v2 _v3 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2).2, noneReady⟩)
  (fun v0 _v1 _v2 v3 v4 v5 g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v5)) i1 (@total_res_normal_1 (@F.resvalue_value_1 v5) (@total_resvalue_value_1 v5 (transfer g1 (alternatives (holds v4) (@F.value_object_1 v3) (@F.value_prim_1 (@F.undef_0)) (@total_value_object_1 v3 (Witness.total v3 rfl)).2 (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2))).2).2).2, noneReady⟩)
  (fun v0 v1 _v2 v3 v4 v5 g1 _g2 g3 _scope entry _prior => by
    have i3 : (@F.spec_env_record_create_immutable_binding_2 v3 v4).val.ok = true := entry.2.2
    exact ⟨(@total_out_void_1 v5 (transfer g3 (Stored.safeDeclare v1 v3 v4 (@F.mutability_uninitialized_immutable_0) (@F.value_prim_1 (@F.undef_0)) (first (inputs "env_record_binds" [v1.val,v3.val,(@F.env_record_decl_1 v0).val] (positive g1))) (Witness.total v3 rfl) (first (rest (inputs "spec_env_record_create_immutable_binding" [v3.val,v4.val] i3))) (@total_mutability_uninitialized_immutable_0).2 (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2)).2, noneReady⟩)
  (fun v0 v1 v2 _v3 v4 v5 v6 v7 g1 g2 g3 _scope entry _prior => by
    have i3 : (@F.spec_env_record_initialize_immutable_binding_3 v4 v5 v6).val.ok = true := entry.2.2
    exact ⟨(@total_out_void_1 v7 (transfer g3 (Stored.safeDeclare v2 v4 v5 (@F.mutability_immutable_0) v6 (first (inputs "env_record_binds" [v2.val,v4.val,(@F.env_record_decl_1 v0).val] (positive g1))) (Witness.total v4 rfl) (first (rest (inputs "decl_env_record_binds" [v0.val,v5.val,(@F.mutability_uninitialized_immutable_0).val,v1.val] (positive g2)))) (@total_mutability_immutable_0).2 (first (rest (rest (inputs "spec_env_record_initialize_immutable_binding" [v4.val,v5.val,v6.val] i3))))).2)).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_create_set_mutable_binding_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_env_record_create_mutable_binding_3 v2 v3 v4) v8) := ⟨i1, i2, (@total_spec_env_record_create_mutable_binding_3 v2 v3 v4 (Witness.total v2 rfl) (first (rest (inputs "spec_env_record_create_set_mutable_binding" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_env_record_create_set_mutable_binding" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))).2⟩
    have d1 : v8.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_env_record_create_set_mutable_binding_1_5 v8 v2 v3 v5 v6) v7) := ⟨i1, i2, (@total_spec_env_record_create_set_mutable_binding_1_5 v8 v2 v3 v5 v6 d1 (Witness.total v2 rfl) (first (rest (inputs "spec_env_record_create_set_mutable_binding" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (rest (inputs "spec_env_record_create_set_mutable_binding" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_env_record_create_set_mutable_binding" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_create_set_mutable_binding_1_5 (@F.out_void_1 v0) v3 v4 v5 v6).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v2 (F.spec_env_record_set_mutable_binding_4 v3 v4 v5 v6) v7) := ⟨(first (inputs "out_void" [v0.val] (first (inputs "spec_env_record_create_set_mutable_binding_1" [(@F.out_void_1 v0).val,v3.val,v4.val,v5.val,v6.val] i3)))), i2, (@total_spec_env_record_set_mutable_binding_4 v3 v4 v5 v6 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_env_record_create_set_mutable_binding_1" [(@F.out_void_1 v0).val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "spec_env_record_create_set_mutable_binding_1" [(@F.out_void_1 v0).val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_env_record_create_set_mutable_binding_1" [(@F.out_void_1 v0).val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 g2 _scope entry prior => by
    have i1 : v2.val.ok = true := entry.1
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.spec_entering_eval_code_3 v4 v5 v6).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v2 v1 (F.spec_entering_eval_code_1_3 v5 v6 v0) v7) := ⟨i1, (transfer g2 (alternatives (holds v4) v3 (@F.execution_ctx_initial_1 v0) i2 (@total_execution_ctx_initial_1 v0 (transfer g1 (@total_sym1019 (@F.funcbody_is_strict_1 v5) (@F.sym39 v4 (@F.execution_ctx_strict_1 v3)) (Stored.readBodyStrict v5 (first (rest (inputs "spec_entering_eval_code" [v4.val,v5.val,v6.val] i3)))).2 (@total_sym39 v4 (@F.execution_ctx_strict_1 v3) (first (inputs "spec_entering_eval_code" [v4.val,v5.val,v6.val] i3)) (by exact (@total_execution_ctx_strict_1 v3 i2 (by rw [widthContext v3 (Stored.contextFits v3 i2)]; decide)).2)).2).2)).2)), (@total_spec_entering_eval_code_1_3 v5 v6 v0 (first (rest (inputs "spec_entering_eval_code" [v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_entering_eval_code" [v4.val,v5.val,v6.val] i3)))) (transfer g1 (@total_sym1019 (@F.funcbody_is_strict_1 v5) (@F.sym39 v4 (@F.execution_ctx_strict_1 v3)) (Stored.readBodyStrict v5 (first (rest (inputs "spec_entering_eval_code" [v4.val,v5.val,v6.val] i3)))).2 (@total_sym39 v4 (@F.execution_ctx_strict_1 v3) (first (inputs "spec_entering_eval_code" [v4.val,v5.val,v6.val] i3)) (by exact (@total_execution_ctx_strict_1 v3 i2 (by rw [widthContext v3 (Stored.contextFits v3 i2)]; decide)).2)).2).2)).2⟩
    have d3 : v7.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 g2 _scope entry prior => by
    have i1 : v5.val.ok = true := entry.1
    have i2 : v6.val.ok = true := entry.2.1
    have i3 : (@F.spec_entering_eval_code_1_3 v7 v8 v0).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v2 v3 (F.spec_binding_inst_4 (F.codetype_eval_0) (F.None_0) (F.funcbody_prog_1 v7) (F.nil_0)) v4) := ⟨(first (rest (inputs "," [v1.val,v2.val] (transfer g1 (alternatives (holds v0) (@F.lexical_env_alloc_decl_2 v5 (@F.execution_ctx_lexical_env_1 v6)) (@F.sym42 (.seq .t_env_loc) .t_state (@F.execution_ctx_lexical_env_1 v6) v5) (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v5 (Stored.stateFits v5 i1); exact (@total_lexical_env_alloc_decl_2 v5 (@F.execution_ctx_lexical_env_1 v6) i1 (by exact (@total_execution_ctx_lexical_env_1 v6 i2 (by rw [widthContext v6 (Stored.contextFits v6 i2)]; decide)).2) (by rw [widthState v5 (Stored.stateFits v5 i1)]; decide) w_0_0 w_0_1).2) (@total_sym42 (.seq .t_env_loc) .t_state (@F.execution_ctx_lexical_env_1 v6) v5 (by exact (@total_execution_ctx_lexical_env_1 v6 i2 (by rw [widthContext v6 (Stored.contextFits v6 i2)]; decide)).2) i1).2))))), (transfer g2 (alternatives (holds v0) (@F.execution_ctx_with_lex_same_2 v6 v1) v6 (@total_execution_ctx_with_lex_same_2 v6 v1 i2 (first (inputs "," [v1.val,v2.val] (transfer g1 (alternatives (holds v0) (@F.lexical_env_alloc_decl_2 v5 (@F.execution_ctx_lexical_env_1 v6)) (@F.sym42 (.seq .t_env_loc) .t_state (@F.execution_ctx_lexical_env_1 v6) v5) (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v5 (Stored.stateFits v5 i1); exact (@total_lexical_env_alloc_decl_2 v5 (@F.execution_ctx_lexical_env_1 v6) i1 (by exact (@total_execution_ctx_lexical_env_1 v6 i2 (by rw [widthContext v6 (Stored.contextFits v6 i2)]; decide)).2) (by rw [widthState v5 (Stored.stateFits v5 i1)]; decide) w_0_0 w_0_1).2) (@total_sym42 (.seq .t_env_loc) .t_state (@F.execution_ctx_lexical_env_1 v6) v5 (by exact (@total_execution_ctx_lexical_env_1 v6 i2 (by rw [widthContext v6 (Stored.contextFits v6 i2)]; decide)).2) i1).2))))).2 i2)), (@total_spec_binding_inst_4 (@F.codetype_eval_0) (@F.None_0 .t_object_loc) (@F.funcbody_prog_1 v7) (@F.nil_0 .t_value) (@total_codetype_eval_0).2 (@total_None_0 .t_object_loc).2 (Stored.readProgram v7 (first (inputs "spec_entering_eval_code_1" [v7.val,v8.val,v0.val] i3))).2 (@total_nil_0 .t_value).2).2⟩
    have d3 : v4.val.ok = true := head prior h3
    have h4 : Inputs (.expr v2 v3 (F.spec_entering_eval_code_2_2 v4 v8) v9) := ⟨(first (rest (inputs "," [v1.val,v2.val] (transfer g1 (alternatives (holds v0) (@F.lexical_env_alloc_decl_2 v5 (@F.execution_ctx_lexical_env_1 v6)) (@F.sym42 (.seq .t_env_loc) .t_state (@F.execution_ctx_lexical_env_1 v6) v5) (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v5 (Stored.stateFits v5 i1); exact (@total_lexical_env_alloc_decl_2 v5 (@F.execution_ctx_lexical_env_1 v6) i1 (by exact (@total_execution_ctx_lexical_env_1 v6 i2 (by rw [widthContext v6 (Stored.contextFits v6 i2)]; decide)).2) (by rw [widthState v5 (Stored.stateFits v5 i1)]; decide) w_0_0 w_0_1).2) (@total_sym42 (.seq .t_env_loc) .t_state (@F.execution_ctx_lexical_env_1 v6) v5 (by exact (@total_execution_ctx_lexical_env_1 v6 i2 (by rw [widthContext v6 (Stored.contextFits v6 i2)]; decide)).2) i1).2))))), (transfer g2 (alternatives (holds v0) (@F.execution_ctx_with_lex_same_2 v6 v1) v6 (@total_execution_ctx_with_lex_same_2 v6 v1 i2 (first (inputs "," [v1.val,v2.val] (transfer g1 (alternatives (holds v0) (@F.lexical_env_alloc_decl_2 v5 (@F.execution_ctx_lexical_env_1 v6)) (@F.sym42 (.seq .t_env_loc) .t_state (@F.execution_ctx_lexical_env_1 v6) v5) (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v5 (Stored.stateFits v5 i1); exact (@total_lexical_env_alloc_decl_2 v5 (@F.execution_ctx_lexical_env_1 v6) i1 (by exact (@total_execution_ctx_lexical_env_1 v6 i2 (by rw [widthContext v6 (Stored.contextFits v6 i2)]; decide)).2) (by rw [widthState v5 (Stored.stateFits v5 i1)]; decide) w_0_0 w_0_1).2) (@total_sym42 (.seq .t_env_loc) .t_state (@F.execution_ctx_lexical_env_1 v6) v5 (by exact (@total_execution_ctx_lexical_env_1 v6 i2 (by rw [widthContext v6 (Stored.contextFits v6 i2)]; decide)).2) i1).2))))).2 i2)), (@total_spec_entering_eval_code_2_2 v4 v8 d3 (first (rest (inputs "spec_entering_eval_code_1" [v7.val,v8.val,v0.val] i3)))).2⟩
    have d4 : v9.val.ok = true := second prior h4
    exact ⟨d4, twoReady h3 h4⟩)
  (fun _v0 v1 v2 v3 v4 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_entering_eval_code_2_2 (@F.out_void_1 v2) v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v2 v1 v3 v4) := ⟨(first (inputs "out_void" [v2.val] (first (inputs "spec_entering_eval_code_2" [(@F.out_void_1 v2).val,v3.val] i3)))), i2, (first (rest (inputs "spec_entering_eval_code_2" [(@F.out_void_1 v2).val,v3.val] i3)))⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 g2 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_entering_func_code_4 v2 v3 v4 v7).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v0 v1 (F.spec_entering_func_code_1_6 v2 v4 v5 v3 v6 v7) v8) := ⟨(first (rest (inputs "object_method" [(@F.object_code__0).val,v0.val,v2.val,(@F.Some_1 .t_funcbody v5).val] (positive g1)))), i2, (@total_spec_entering_func_code_1_6 v2 v4 v5 v3 v6 v7 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_entering_func_code" [v2.val,v3.val,v4.val,v7.val] i3)))) (first (inputs "Some" [v5.val] (first (rest (rest (rest (inputs "object_method" [(@F.object_code__0).val,v0.val,v2.val,(@F.Some_1 .t_funcbody v5).val] (positive g1)))))))) (first (rest (inputs "spec_entering_func_code" [v2.val,v3.val,v4.val,v7.val] i3))) (transfer g2 (Stored.readBodyStrict v5 (first (inputs "Some" [v5.val] (first (rest (rest (rest (inputs "object_method" [(@F.object_code__0).val,v0.val,v2.val,(@F.Some_1 .t_funcbody v5).val] (positive g1))))))))).2) (first (rest (rest (rest (inputs "spec_entering_func_code" [v2.val,v3.val,v4.val,v7.val] i3)))))).2⟩
    have d3 : v8.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_entering_func_code_1_6 v2 v3 v4 v5 (@F.strictness_true_0) v6).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_entering_func_code_3_6 v2 v3 (F.true_0) v4 v5 v6) v7) := ⟨i1, i2, (@total_spec_entering_func_code_3_6 v2 v3 (@F.true_0) v4 v5 v6 (Witness.total v2 rfl) (first (rest (inputs "spec_entering_func_code_1" [v2.val,v3.val,v4.val,v5.val,(@F.strictness_true_0).val,v6.val] i3))) (@total_true_0).2 (first (rest (rest (inputs "spec_entering_func_code_1" [v2.val,v3.val,v4.val,v5.val,(@F.strictness_true_0).val,v6.val] i3)))) (first (rest (rest (rest (inputs "spec_entering_func_code_1" [v2.val,v3.val,v4.val,v5.val,(@F.strictness_true_0).val,v6.val] i3))))) (first (rest (rest (rest (rest (rest (inputs "spec_entering_func_code_1" [v2.val,v3.val,v4.val,v5.val,(@F.strictness_true_0).val,v6.val] i3)))))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_entering_func_code_1_6 v2 v3 v4 v5 (@F.strictness_false_0) v6).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_entering_func_code_3_6 v2 v3 (F.false_0) v4 (F.prealloc_global_0) v6) v7) := ⟨i1, i2, (@total_spec_entering_func_code_3_6 v2 v3 (@F.false_0) v4 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_global_0))) v6 (Witness.total v2 rfl) (first (rest (inputs "spec_entering_func_code_1" [v2.val,v3.val,v4.val,v5.val,(@F.strictness_false_0).val,v6.val] i3))) (@total_false_0).2 (first (rest (rest (inputs "spec_entering_func_code_1" [v2.val,v3.val,v4.val,v5.val,(@F.strictness_false_0).val,v6.val] i3)))) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_global_0)) (@total_prealloc_global_0).2).2 (first (rest (rest (rest (rest (rest (inputs "spec_entering_func_code_1" [v2.val,v3.val,v4.val,v5.val,(@F.strictness_false_0).val,v6.val] i3)))))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_entering_func_code_1_6 v2 v3 v4 v5 (@F.strictness_false_0) v7).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_to_object_1 v5) v6) := ⟨i1, i2, (@total_spec_to_object_1 v5 (first (rest (rest (rest (inputs "spec_entering_func_code_1" [v2.val,v3.val,v4.val,v5.val,(@F.strictness_false_0).val,v7.val] i3)))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v1 (F.spec_entering_func_code_2_5 v2 v3 v4 v6 v7) v8) := ⟨i1, i2, (@total_spec_entering_func_code_2_5 v2 v3 v4 v6 v7 (Witness.total v2 rfl) (first (rest (inputs "spec_entering_func_code_1" [v2.val,v3.val,v4.val,v5.val,(@F.strictness_false_0).val,v7.val] i3))) (first (rest (rest (inputs "spec_entering_func_code_1" [v2.val,v3.val,v4.val,v5.val,(@F.strictness_false_0).val,v7.val] i3)))) d2 (first (rest (rest (rest (rest (rest (inputs "spec_entering_func_code_1" [v2.val,v3.val,v4.val,v5.val,(@F.strictness_false_0).val,v7.val] i3)))))))).2⟩
    have d3 : v8.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_entering_func_code_2_5 v3 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))) v7).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v2 (F.spec_entering_func_code_3_6 v3 v4 (F.strictness_false_0) v5 v6 v7) v8) := ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_entering_func_code_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] i3))))))), i2, (@total_spec_entering_func_code_3_6 v3 v4 (@F.strictness_false_0) v5 v6 v7 (Witness.total v3 rfl) (first (rest (inputs "spec_entering_func_code_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] i3))) (@total_strictness_false_0).2 (first (rest (rest (inputs "spec_entering_func_code_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] i3)))) (first (inputs "resvalue_value" [v6.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v6).val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_entering_func_code_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] i3)))))))))))) (first (rest (rest (rest (rest (inputs "spec_entering_func_code_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] i3))))))).2⟩
    have d1 : v8.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_entering_func_code_1_6 v2 v3 v4 (@F.value_object_1 v5) (@F.strictness_false_0) v6).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_entering_func_code_3_6 v2 v3 (F.strictness_false_0) v4 v5 v6) v7) := ⟨i1, i2, (@total_spec_entering_func_code_3_6 v2 v3 (@F.strictness_false_0) v4 (@F.value_object_1 v5) v6 (Witness.total v2 rfl) (first (rest (inputs "spec_entering_func_code_1" [v2.val,v3.val,v4.val,(@F.value_object_1 v5).val,(@F.strictness_false_0).val,v6.val] i3))) (@total_strictness_false_0).2 (first (rest (rest (inputs "spec_entering_func_code_1" [v2.val,v3.val,v4.val,(@F.value_object_1 v5).val,(@F.strictness_false_0).val,v6.val] i3)))) (@total_value_object_1 v5 (Witness.total v5 rfl)).2 (first (rest (rest (rest (rest (rest (inputs "spec_entering_func_code_1" [v2.val,v3.val,v4.val,(@F.value_object_1 v5).val,(@F.strictness_false_0).val,v6.val] i3)))))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 _v5 v6 v7 v8 v9 v10 v11 v12 v13 g1 g2 g3 _scope entry prior => by
    have i3 : (@F.spec_entering_func_code_3_6 v6 v7 v8 v9 v10 v12).val.ok = true := entry.2.2
    have h4 : Inputs (.expr v1 v2 (F.spec_binding_inst_4 (F.codetype_func_0) (F.Some_1 v6) (F.funcbody_prog_1 v9) v7) v3) := ⟨(first (rest (inputs "," [v0.val,v1.val] (transfer g2 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v4 (Stored.stateFits v4 (first (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1))))); exact (@total_lexical_env_alloc_decl_2 v4 v11 (first (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1)))) (first (inputs "Some" [v11.val] (first (rest (rest (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1)))))))) (by rw [widthState v4 (Stored.stateFits v4 (first (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1)))))]; decide) w_0_0 w_0_1).2))))), (transfer g3 (@total_execution_ctx_intro_same_3 v0 v10 v8 (first (inputs "," [v0.val,v1.val] (transfer g2 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v4 (Stored.stateFits v4 (first (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1))))); exact (@total_lexical_env_alloc_decl_2 v4 v11 (first (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1)))) (first (inputs "Some" [v11.val] (first (rest (rest (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1)))))))) (by rw [widthState v4 (Stored.stateFits v4 (first (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1)))))]; decide) w_0_0 w_0_1).2)))) (first (rest (rest (rest (rest (inputs "spec_entering_func_code_3" [v6.val,v7.val,v8.val,v9.val,v10.val,v12.val] i3)))))) (first (rest (rest (inputs "spec_entering_func_code_3" [v6.val,v7.val,v8.val,v9.val,v10.val,v12.val] i3))))).2), (@total_spec_binding_inst_4 (@F.codetype_func_0) (@F.Some_1 .t_object_loc v6) (@F.funcbody_prog_1 v9) v7 (@total_codetype_func_0).2 (@total_Some_1 .t_object_loc v6 (Witness.total v6 rfl)).2 (Stored.readProgram v9 (first (rest (rest (rest (inputs "spec_entering_func_code_3" [v6.val,v7.val,v8.val,v9.val,v10.val,v12.val] i3)))))).2 (first (rest (inputs "spec_entering_func_code_3" [v6.val,v7.val,v8.val,v9.val,v10.val,v12.val] i3)))).2⟩
    have d4 : v3.val.ok = true := head prior h4
    have h5 : Inputs (.expr v1 v2 (F.spec_entering_func_code_4_2 v3 v12) v13) := ⟨(first (rest (inputs "," [v0.val,v1.val] (transfer g2 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v4 (Stored.stateFits v4 (first (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1))))); exact (@total_lexical_env_alloc_decl_2 v4 v11 (first (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1)))) (first (inputs "Some" [v11.val] (first (rest (rest (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1)))))))) (by rw [widthState v4 (Stored.stateFits v4 (first (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1)))))]; decide) w_0_0 w_0_1).2))))), (transfer g3 (@total_execution_ctx_intro_same_3 v0 v10 v8 (first (inputs "," [v0.val,v1.val] (transfer g2 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v4 (Stored.stateFits v4 (first (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1))))); exact (@total_lexical_env_alloc_decl_2 v4 v11 (first (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1)))) (first (inputs "Some" [v11.val] (first (rest (rest (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1)))))))) (by rw [widthState v4 (Stored.stateFits v4 (first (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1)))))]; decide) w_0_0 w_0_1).2)))) (first (rest (rest (rest (rest (inputs "spec_entering_func_code_3" [v6.val,v7.val,v8.val,v9.val,v10.val,v12.val] i3)))))) (first (rest (rest (inputs "spec_entering_func_code_3" [v6.val,v7.val,v8.val,v9.val,v10.val,v12.val] i3))))).2), (@total_spec_entering_func_code_4_2 v3 v12 d4 (first (rest (rest (rest (rest (rest (inputs "spec_entering_func_code_3" [v6.val,v7.val,v8.val,v9.val,v10.val,v12.val] i3)))))))).2⟩
    have d5 : v13.val.ok = true := second prior h5
    exact ⟨d5, twoReady h4 h5⟩)
  step

theorem transferFamily19 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family19 cfg g xs) : Transfer g xs :=
  Execution.Family19.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_entering_func_code_4_2 (@F.out_void_1 v1) v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 v3 v4) := ⟨(first (inputs "out_void" [v1.val] (first (inputs "spec_entering_func_code_4" [(@F.out_void_1 v1).val,v3.val] i3)))), i2, (first (rest (inputs "spec_entering_func_code_4" [(@F.out_void_1 v1).val,v3.val] i3)))⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 _v2 _v3 _v4 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_void_1 v0 i1).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 g1 _scope entry prior => by
    have i1 : v2.val.ok = true := entry.1
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_formal_params_4 v4 v5 (@F.sym47 .t_string v6 v7) v8).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v2 v3 (F.spec_env_record_has_binding_2 v5 v6) v9) := ⟨i1, i2, (@total_spec_env_record_has_binding_2 v5 v6 (Witness.total v5 rfl) (first (inputs "::" [v6.val,v7.val] (first (rest (rest (inputs "spec_binding_inst_formal_params" [v4.val,v5.val,(@F.sym47 .t_string v6 v7).val,v8.val] i3))))))).2⟩
    have d2 : v9.val.ok = true := head prior h2
    have h3 : Inputs (.expr v2 v3 (F.spec_binding_inst_formal_params_1_7 v1 v5 v6 v7 v8 v0 v9) v10) := ⟨i1, i2, (@total_spec_binding_inst_formal_params_1_7 v1 v5 v6 v7 v8 v0 v9 (formalBinding v4 v0 v1 (first (inputs "spec_binding_inst_formal_params" [v4.val,v5.val,(@F.sym47 .t_string v6 v7).val,v8.val] i3)) g1).2 (Witness.total v5 rfl) (first (inputs "::" [v6.val,v7.val] (first (rest (rest (inputs "spec_binding_inst_formal_params" [v4.val,v5.val,(@F.sym47 .t_string v6 v7).val,v8.val] i3)))))) (first (rest (inputs "::" [v6.val,v7.val] (first (rest (rest (inputs "spec_binding_inst_formal_params" [v4.val,v5.val,(@F.sym47 .t_string v6 v7).val,v8.val] i3))))))) (first (rest (rest (rest (inputs "spec_binding_inst_formal_params" [v4.val,v5.val,(@F.sym47 .t_string v6 v7).val,v8.val] i3))))) (formalBinding v4 v0 v1 (first (inputs "spec_binding_inst_formal_params" [v4.val,v5.val,(@F.sym47 .t_string v6 v7).val,v8.val] i3)) g1).1 d2).2⟩
    have d3 : v10.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_formal_params_1_7 v3 v4 v5 v6 v7 v8 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_env_record_create_mutable_binding_3 v4 v5 (F.None_0)) v10) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_binding_inst_formal_params_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))))), i2, (@total_spec_env_record_create_mutable_binding_3 v4 v5 (@F.None_0 .t_bool) (Witness.total v4 rfl) (first (rest (rest (inputs "spec_binding_inst_formal_params_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))) (@total_None_0 .t_bool).2).2⟩
    have d1 : v10.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_binding_inst_formal_params_2_7 v3 v4 v5 v6 v7 v8 v10) v9) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_binding_inst_formal_params_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))))), i2, (@total_spec_binding_inst_formal_params_2_7 v3 v4 v5 v6 v7 v8 v10 (first (inputs "spec_binding_inst_formal_params_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)) (Witness.total v4 rfl) (first (rest (rest (inputs "spec_binding_inst_formal_params_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))) (first (rest (rest (rest (inputs "spec_binding_inst_formal_params_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_binding_inst_formal_params_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_binding_inst_formal_params_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))) d1).2⟩
    have d2 : v9.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_formal_params_2_7 v3 v4 v5 v6 v7 v8 (@F.out_void_1 v1)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_binding_inst_formal_params_3_6 v3 v4 v5 v6 v7 v8) v9) := ⟨(first (inputs "out_void" [v1.val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_binding_inst_formal_params_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v1).val] i3)))))))))), i2, (@total_spec_binding_inst_formal_params_3_6 v3 v4 v5 v6 v7 v8 (first (inputs "spec_binding_inst_formal_params_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v1).val] i3)) (Witness.total v4 rfl) (first (rest (rest (inputs "spec_binding_inst_formal_params_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v1).val] i3)))) (first (rest (rest (rest (inputs "spec_binding_inst_formal_params_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v1).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_binding_inst_formal_params_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v1).val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_binding_inst_formal_params_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v1).val] i3)))))))).2⟩
    have d1 : v9.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_formal_params_1_7 v3 v4 v5 v6 v7 v8 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_binding_inst_formal_params_3_6 v3 v4 v5 v6 v7 v8) v9) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_binding_inst_formal_params_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))))), i2, (@total_spec_binding_inst_formal_params_3_6 v3 v4 v5 v6 v7 v8 (first (inputs "spec_binding_inst_formal_params_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)) (Witness.total v4 rfl) (first (rest (rest (inputs "spec_binding_inst_formal_params_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))) (first (rest (rest (rest (inputs "spec_binding_inst_formal_params_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_binding_inst_formal_params_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_binding_inst_formal_params_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))).2⟩
    have d1 : v9.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_formal_params_3_6 v3 v4 v5 v6 v7 v8).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_env_record_set_mutable_binding_4 v4 v5 v8 v7) v0) := ⟨i1, i2, (@total_spec_env_record_set_mutable_binding_4 v4 v5 v8 v7 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_binding_inst_formal_params_3" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val] i3)))) (first (rest (rest (rest (rest (rest (inputs "spec_binding_inst_formal_params_3" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val] i3))))))) (first (rest (rest (rest (rest (inputs "spec_binding_inst_formal_params_3" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val] i3))))))).2⟩
    have d1 : v0.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_binding_inst_formal_params_4_5 v3 v4 v6 v7 v0) v9) := ⟨i1, i2, (@total_spec_binding_inst_formal_params_4_5 v3 v4 v6 v7 v0 (first (inputs "spec_binding_inst_formal_params_3" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val] i3)) (Witness.total v4 rfl) (first (rest (rest (rest (inputs "spec_binding_inst_formal_params_3" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_binding_inst_formal_params_3" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val] i3)))))) d1).2⟩
    have d2 : v9.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_formal_params_4_5 v3 v4 v5 v6 (@F.out_void_1 v1)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_binding_inst_formal_params_4 v3 v4 v5 v6) v7) := ⟨(first (inputs "out_void" [v1.val] (first (rest (rest (rest (rest (inputs "spec_binding_inst_formal_params_4" [v3.val,v4.val,v5.val,v6.val,(@F.out_void_1 v1).val] i3)))))))), i2, (@total_spec_binding_inst_formal_params_4 v3 v4 v5 v6 (first (inputs "spec_binding_inst_formal_params_4" [v3.val,v4.val,v5.val,v6.val,(@F.out_void_1 v1).val] i3)) (Witness.total v4 rfl) (first (rest (rest (inputs "spec_binding_inst_formal_params_4" [v3.val,v4.val,v5.val,v6.val,(@F.out_void_1 v1).val] i3)))) (first (rest (rest (rest (inputs "spec_binding_inst_formal_params_4" [v3.val,v4.val,v5.val,v6.val,(@F.out_void_1 v1).val] i3)))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 _v2 _v3 _v4 _scope entry _prior => by
    have i1 : v1.val.ok = true := entry.1
    exact ⟨(@total_out_void_1 v1 i1).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 _scope entry prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_function_decls_4 v3 (@F.sym47 .t_funcdecl v4 v5) v6 v7).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_creating_function_object_4 (F.funcdecl_parameters_1 v4) (F.funcdecl_body_1 v4) (F.execution_ctx_variable_env_1 v2) v0) v8) := ⟨i1, i2, (@total_spec_creating_function_object_4 (@F.funcdecl_parameters_1 v4) (@F.funcdecl_body_1 v4) (@F.execution_ctx_variable_env_1 v2) v0 (Stored.readParams v4 (first (inputs "::" [v4.val,v5.val] (first (rest (inputs "spec_binding_inst_function_decls" [v3.val,(@F.sym47 .t_funcdecl v4 v5).val,v6.val,v7.val] i3)))))).2 (Stored.readBody v4 (first (inputs "::" [v4.val,v5.val] (first (rest (inputs "spec_binding_inst_function_decls" [v3.val,(@F.sym47 .t_funcdecl v4 v5).val,v6.val,v7.val] i3)))))).2 (by exact (@total_execution_ctx_variable_env_1 v2 i2 (by rw [widthContext v2 (Stored.contextFits v2 i2)]; decide)).2) (transfer g1 (Stored.readBodyStrict (@F.funcdecl_body_1 v4) (Stored.readBody v4 (first (inputs "::" [v4.val,v5.val] (first (rest (inputs "spec_binding_inst_function_decls" [v3.val,(@F.sym47 .t_funcdecl v4 v5).val,v6.val,v7.val] i3)))))).2).2)).2⟩
    have d2 : v8.val.ok = true := head prior h2
    have h3 : Inputs (.expr v1 v2 (F.spec_binding_inst_function_decls_1_6 v3 v4 v5 v6 v7 v8) v9) := ⟨i1, i2, (@total_spec_binding_inst_function_decls_1_6 v3 v4 v5 v6 v7 v8 (Witness.total v3 rfl) (first (inputs "::" [v4.val,v5.val] (first (rest (inputs "spec_binding_inst_function_decls" [v3.val,(@F.sym47 .t_funcdecl v4 v5).val,v6.val,v7.val] i3))))) (first (rest (inputs "::" [v4.val,v5.val] (first (rest (inputs "spec_binding_inst_function_decls" [v3.val,(@F.sym47 .t_funcdecl v4 v5).val,v6.val,v7.val] i3)))))) (first (rest (rest (inputs "spec_binding_inst_function_decls" [v3.val,(@F.sym47 .t_funcdecl v4 v5).val,v6.val,v7.val] i3)))) (first (rest (rest (rest (inputs "spec_binding_inst_function_decls" [v3.val,(@F.sym47 .t_funcdecl v4 v5).val,v6.val,v7.val] i3))))) d2).2⟩
    have d3 : v9.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 v8 v9 v10 _scope entry prior => by
    have i2 : v4.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_function_decls_1_6 v1 v5 v6 v7 v9 (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v3 v4 (F.spec_env_record_has_binding_2 v1 (F.funcdecl_name_1 v5)) v0) := ⟨(first (inputs "out_ter" [v3.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8))).val] (first (rest (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_1" [v1.val,v5.val,v6.val,v7.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8)))).val] i3))))))))), i2, (@total_spec_env_record_has_binding_2 v1 (@F.funcdecl_name_1 v5) (Witness.total v1 rfl) (Stored.readName v5 (first (rest (inputs "spec_binding_inst_function_decls_1" [v1.val,v5.val,v6.val,v7.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8)))).val] i3)))).2).2⟩
    have d1 : v0.val.ok = true := head prior h1
    have h2 : Inputs (.expr v3 v4 (F.spec_binding_inst_function_decls_2_7 v1 v5 v6 v7 v8 v9 v0) v10) := ⟨(first (inputs "out_ter" [v3.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8))).val] (first (rest (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_1" [v1.val,v5.val,v6.val,v7.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8)))).val] i3))))))))), i2, (@total_spec_binding_inst_function_decls_2_7 v1 v5 v6 v7 v8 v9 v0 (Witness.total v1 rfl) (first (rest (inputs "spec_binding_inst_function_decls_1" [v1.val,v5.val,v6.val,v7.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8)))).val] i3))) (first (rest (rest (inputs "spec_binding_inst_function_decls_1" [v1.val,v5.val,v6.val,v7.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8)))).val] i3)))) (first (rest (rest (rest (inputs "spec_binding_inst_function_decls_1" [v1.val,v5.val,v6.val,v7.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8)))).val] i3))))) (Witness.total v8 rfl) (first (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_1" [v1.val,v5.val,v6.val,v7.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8)))).val] i3)))))) d1).2⟩
    have d2 : v10.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 v8 v9 v10 _scope entry prior => by
    have i2 : v4.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_function_decls_2_7 v1 v5 v6 v7 v8 v9 (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v3 v4 (F.spec_env_record_create_mutable_binding_3 v1 (F.funcdecl_name_1 v5) (F.Some_1 v9)) v0) := ⟨(first (inputs "out_ter" [v3.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_2" [v1.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))))), i2, (@total_spec_env_record_create_mutable_binding_3 v1 (@F.funcdecl_name_1 v5) (@F.Some_1 .t_bool v9) (Witness.total v1 rfl) (Stored.readName v5 (first (rest (inputs "spec_binding_inst_function_decls_2" [v1.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))).2 (@total_Some_1 .t_bool v9 (first (rest (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_2" [v1.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))).2).2⟩
    have d1 : v0.val.ok = true := head prior h1
    have h2 : Inputs (.expr v3 v4 (F.spec_binding_inst_function_decls_4_7 v1 v5 v6 v7 v8 v9 v0) v10) := ⟨(first (inputs "out_ter" [v3.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_2" [v1.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))))), i2, (@total_spec_binding_inst_function_decls_4_7 v1 v5 v6 v7 v8 v9 v0 (Witness.total v1 rfl) (first (rest (inputs "spec_binding_inst_function_decls_2" [v1.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))) (first (rest (rest (inputs "spec_binding_inst_function_decls_2" [v1.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))) (first (rest (rest (rest (inputs "spec_binding_inst_function_decls_2" [v1.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))) (Witness.total v8 rfl) (first (rest (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_2" [v1.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))) d1).2⟩
    have d2 : v10.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_function_decls_2_7 (@F.env_loc_global_env_record_0) v3 v4 v5 v6 v7 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_object_get_prop_2 (F.prealloc_global_0) (F.funcdecl_name_1 v3)) v8) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_2" [(@F.env_loc_global_env_record_0).val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))))), i2, (@total_spec_object_get_prop_2 (show E .t_object_loc from (@F.prealloc_global_0)) (@F.funcdecl_name_1 v3) (@total_prealloc_global_0).2 (Stored.readName v3 (first (rest (inputs "spec_binding_inst_function_decls_2" [(@F.env_loc_global_env_record_0).val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))).2).2⟩
    have d1 : v8.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_binding_inst_function_decls_3_6 v3 v4 v5 v6 v7 v8) v9) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_2" [(@F.env_loc_global_env_record_0).val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))))), i2, (@total_spec_binding_inst_function_decls_3_6 v3 v4 v5 v6 v7 v8 (first (rest (inputs "spec_binding_inst_function_decls_2" [(@F.env_loc_global_env_record_0).val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))) (first (rest (rest (inputs "spec_binding_inst_function_decls_2" [(@F.env_loc_global_env_record_0).val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))) (first (rest (rest (rest (inputs "spec_binding_inst_function_decls_2" [(@F.env_loc_global_env_record_0).val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))) (Witness.total v6 rfl) (first (rest (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_2" [(@F.env_loc_global_env_record_0).val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))) d1).2⟩
    have d2 : v9.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _g1 g2 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_function_decls_3_6 v3 v4 v5 v6 v7 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8))).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_4 (F.prealloc_global_0) (F.funcdecl_name_1 v3) v9 (F.true_0)) v10) := ⟨(first (inputs "ret" [v1.val,(@F.full_descriptor_some_1 v8).val] (first (rest (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3))))))))), i2, (@total_spec_object_define_own_prop_4 (show E .t_object_loc from (@F.prealloc_global_0)) (@F.funcdecl_name_1 v3) v9 (@F.true_0) (@total_prealloc_global_0).2 (Stored.readName v3 (first (inputs "spec_binding_inst_function_decls_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3))).2 (transfer g2 (SiteModel.Rep.clean (description (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.undef_0)) (@F.true_0) (@F.true_0) v7)) (dataField (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.undef_0)) (@F.true_0) (@F.true_0) v7) (dataIntro (@F.value_prim_1 (@F.undef_0)) (@F.true_0) (@F.true_0) v7 (primValue (@F.undef_0) (undefRep)) (@total_true_0).2 (@total_true_0).2 (first (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3))))))))))) (@total_true_0).2).2⟩
    have d3 : v10.val.ok = true := head prior h3
    have h4 : Inputs (.expr v1 v2 (F.spec_binding_inst_function_decls_4_7 (F.env_loc_global_env_record_0) v3 v4 v5 v6 v7 v10) v11) := ⟨(first (inputs "ret" [v1.val,(@F.full_descriptor_some_1 v8).val] (first (rest (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3))))))))), i2, (@total_spec_binding_inst_function_decls_4_7 (@F.env_loc_global_env_record_0) v3 v4 v5 v6 v7 v10 (@total_env_loc_global_env_record_0).2 (first (inputs "spec_binding_inst_function_decls_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3)) (first (rest (inputs "spec_binding_inst_function_decls_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3))) (first (rest (rest (inputs "spec_binding_inst_function_decls_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3)))) (Witness.total v6 rfl) (first (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3)))))) d3).2⟩
    have d4 : v11.val.ok = true := second prior h4
    exact ⟨d4, twoReady h3 h4⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_function_decls_4_7 v3 v4 v5 v6 v7 v8 (@F.out_ter_2 v1 (@F.res_normal_1 v9))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_binding_inst_function_decls_5_6 v3 v4 v5 v6 v7 v8) v10) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v9).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_4" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 v9)).val] i3)))))))))), i2, (@total_spec_binding_inst_function_decls_5_6 v3 v4 v5 v6 v7 v8 (Witness.total v3 rfl) (first (rest (inputs "spec_binding_inst_function_decls_4" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 v9)).val] i3))) (first (rest (rest (inputs "spec_binding_inst_function_decls_4" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 v9)).val] i3)))) (first (rest (rest (rest (inputs "spec_binding_inst_function_decls_4" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 v9)).val] i3))))) (Witness.total v7 rfl) (first (rest (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_4" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 v9)).val] i3)))))))).2⟩
    have d1 : v10.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_function_decls_3_6 v3 v4 v5 v6 v8 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v7))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_binding_inst_function_decls_3a_6 v3 v4 v5 v6 v8 v7) v9) := ⟨(first (inputs "ret" [v1.val,(@F.full_descriptor_some_1 v7).val] (first (rest (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_3" [v3.val,v4.val,v5.val,v6.val,v8.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v7)).val] i3))))))))), i2, (@total_spec_binding_inst_function_decls_3a_6 v3 v4 v5 v6 v8 (@F.full_descriptor_some_1 v7) (first (inputs "spec_binding_inst_function_decls_3" [v3.val,v4.val,v5.val,v6.val,v8.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v7)).val] i3)) (first (rest (inputs "spec_binding_inst_function_decls_3" [v3.val,v4.val,v5.val,v6.val,v8.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v7)).val] i3))) (first (rest (rest (inputs "spec_binding_inst_function_decls_3" [v3.val,v4.val,v5.val,v6.val,v8.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v7)).val] i3)))) (Witness.total v6 rfl) (first (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_3" [v3.val,v4.val,v5.val,v6.val,v8.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v7)).val] i3)))))) (first (rest (inputs "ret" [v1.val,(@F.full_descriptor_some_1 v7).val] (first (rest (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_3" [v3.val,v4.val,v5.val,v6.val,v8.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v7)).val] i3))))))))))).2⟩
    have d2 : v9.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 _v3 _v4 _v5 _v6 _v7 v8 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v8) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v8.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_function_decls_3a_6 v2 v3 v4 v5 v7 (@F.full_descriptor_some_1 v6)).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_binding_inst_function_decls_5_6 (F.env_loc_global_env_record_0) v2 v3 v4 v5 v7) v8) := ⟨i1, i2, (@total_spec_binding_inst_function_decls_5_6 (@F.env_loc_global_env_record_0) v2 v3 v4 v5 v7 (@total_env_loc_global_env_record_0).2 (first (inputs "spec_binding_inst_function_decls_3a" [v2.val,v3.val,v4.val,v5.val,v7.val,(@F.full_descriptor_some_1 v6).val] i3)) (first (rest (inputs "spec_binding_inst_function_decls_3a" [v2.val,v3.val,v4.val,v5.val,v7.val,(@F.full_descriptor_some_1 v6).val] i3))) (first (rest (rest (inputs "spec_binding_inst_function_decls_3a" [v2.val,v3.val,v4.val,v5.val,v7.val,(@F.full_descriptor_some_1 v6).val] i3)))) (Witness.total v5 rfl) (first (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_3a" [v2.val,v3.val,v4.val,v5.val,v7.val,(@F.full_descriptor_some_1 v6).val] i3))))))).2⟩
    have d2 : v8.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 _scope entry prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_function_decls_2_7 v0 v4 v5 v6 v7 v8 (@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v2 v3 (F.spec_binding_inst_function_decls_5_6 v0 v4 v5 v6 v7 v8) v9) := ⟨(first (inputs "out_ter" [v2.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_2" [v0.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))))), i2, (@total_spec_binding_inst_function_decls_5_6 v0 v4 v5 v6 v7 v8 (Witness.total v0 rfl) (first (rest (inputs "spec_binding_inst_function_decls_2" [v0.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))) (first (rest (rest (inputs "spec_binding_inst_function_decls_2" [v0.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))) (first (rest (rest (rest (inputs "spec_binding_inst_function_decls_2" [v0.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))) (Witness.total v7 rfl) (first (rest (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_2" [v0.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))).2⟩
    have d2 : v9.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i1 : v2.val.ok = true := entry.1
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_function_decls_5_6 v1 v4 v5 v6 v7 v8).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v2 v3 (F.spec_env_record_set_mutable_binding_4 v1 (F.funcdecl_name_1 v4) (F.value_object_1 v7) v6) v0) := ⟨i1, i2, (@total_spec_env_record_set_mutable_binding_4 v1 (@F.funcdecl_name_1 v4) (@F.value_object_1 v7) v6 (Witness.total v1 rfl) (Stored.readName v4 (first (rest (inputs "spec_binding_inst_function_decls_5" [v1.val,v4.val,v5.val,v6.val,v7.val,v8.val] i3)))).2 (@total_value_object_1 v7 (Witness.total v7 rfl)).2 (first (rest (rest (rest (inputs "spec_binding_inst_function_decls_5" [v1.val,v4.val,v5.val,v6.val,v7.val,v8.val] i3)))))).2⟩
    have d1 : v0.val.ok = true := head prior h1
    have h2 : Inputs (.expr v2 v3 (F.spec_binding_inst_function_decls_6_5 v1 v5 v6 v8 v0) v9) := ⟨i1, i2, (@total_spec_binding_inst_function_decls_6_5 v1 v5 v6 v8 v0 (Witness.total v1 rfl) (first (rest (rest (inputs "spec_binding_inst_function_decls_5" [v1.val,v4.val,v5.val,v6.val,v7.val,v8.val] i3)))) (first (rest (rest (rest (inputs "spec_binding_inst_function_decls_5" [v1.val,v4.val,v5.val,v6.val,v7.val,v8.val] i3))))) (first (rest (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_5" [v1.val,v4.val,v5.val,v6.val,v7.val,v8.val] i3))))))) d1).2⟩
    have d2 : v9.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_function_decls_6_5 v0 v4 v5 v6 (@F.out_void_1 v2)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v2 v3 (F.spec_binding_inst_function_decls_4 v0 v4 v5 v6) v7) := ⟨(first (inputs "out_void" [v2.val] (first (rest (rest (rest (rest (inputs "spec_binding_inst_function_decls_6" [v0.val,v4.val,v5.val,v6.val,(@F.out_void_1 v2).val] i3)))))))), i2, (@total_spec_binding_inst_function_decls_4 v0 v4 v5 v6 (Witness.total v0 rfl) (first (rest (inputs "spec_binding_inst_function_decls_6" [v0.val,v4.val,v5.val,v6.val,(@F.out_void_1 v2).val] i3))) (first (rest (rest (inputs "spec_binding_inst_function_decls_6" [v0.val,v4.val,v5.val,v6.val,(@F.out_void_1 v2).val] i3)))) (first (rest (rest (rest (inputs "spec_binding_inst_function_decls_6" [v0.val,v4.val,v5.val,v6.val,(@F.out_void_1 v2).val] i3)))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i1 : v3.val.ok = true := entry.1
    have i2 : v4.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_arg_obj_5 v5 v6 v7 v2 v0).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v3 v4 (F.spec_create_arguments_object_5 v5 v6 v7 (F.execution_ctx_variable_env_1 v4) v0) v1) := ⟨i1, i2, (@total_spec_create_arguments_object_5 v5 v6 v7 (@F.execution_ctx_variable_env_1 v4) v0 (Witness.total v5 rfl) (first (rest (inputs "spec_binding_inst_arg_obj" [v5.val,v6.val,v7.val,v2.val,v0.val] i3))) (first (rest (rest (inputs "spec_binding_inst_arg_obj" [v5.val,v6.val,v7.val,v2.val,v0.val] i3)))) (by exact (@total_execution_ctx_variable_env_1 v4 i2 (by rw [widthContext v4 (Stored.contextFits v4 i2)]; decide)).2) (first (rest (rest (rest (rest (inputs "spec_binding_inst_arg_obj" [v5.val,v6.val,v7.val,v2.val,v0.val] i3))))))).2⟩
    have d1 : v1.val.ok = true := head prior h1
    have h2 : Inputs (.expr v3 v4 (F.spec_binding_inst_arg_obj_1_3 v2 v0 v1) v8) := ⟨i1, i2, (@total_spec_binding_inst_arg_obj_1_3 v2 v0 v1 (Witness.total v2 rfl) (first (rest (rest (rest (rest (inputs "spec_binding_inst_arg_obj" [v5.val,v6.val,v7.val,v2.val,v0.val] i3)))))) d1).2⟩
    have d2 : v8.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v4.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_arg_obj_1_3 v1 (@F.true_0) (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v3 v4 (F.spec_env_record_create_immutable_binding_2 v1 (F.lit19)) v0) := ⟨(first (inputs "out_ter" [v3.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))).val] (first (rest (rest (inputs "spec_binding_inst_arg_obj_1" [v1.val,(@F.true_0).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val] i3)))))), i2, (@total_spec_env_record_create_immutable_binding_2 v1 (@F.lit19) (Witness.total v1 rfl) (@total_lit19).2).2⟩
    have d1 : v0.val.ok = true := head prior h1
    have h2 : Inputs (.expr v3 v4 (F.spec_binding_inst_arg_obj_2_3 v1 v5 v0) v6) := ⟨(first (inputs "out_ter" [v3.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))).val] (first (rest (rest (inputs "spec_binding_inst_arg_obj_1" [v1.val,(@F.true_0).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val] i3)))))), i2, (@total_spec_binding_inst_arg_obj_2_3 v1 v5 v0 (Witness.total v1 rfl) (Witness.total v5 rfl) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.spec_binding_inst_arg_obj_2_3 v0 v4 (@F.out_void_1 v2)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v2 v3 (F.spec_env_record_initialize_immutable_binding_3 v0 (F.lit19) (F.value_object_1 v4)) v5) := ⟨(first (inputs "out_void" [v2.val] (first (rest (rest (inputs "spec_binding_inst_arg_obj_2" [v0.val,v4.val,(@F.out_void_1 v2).val] i3)))))), i2, (@total_spec_env_record_initialize_immutable_binding_3 v0 (@F.lit19) (@F.value_object_1 v4) (Witness.total v0 rfl) (@total_lit19).2 (@total_value_object_1 v4 (Witness.total v4 rfl)).2).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  step

end JsProof.JSCert.Typed.Total.Site.Visible
