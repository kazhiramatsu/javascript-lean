import JSitePlainTransfer

namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total Total.Site Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily16 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family16 cfg g xs) : Transfer g xs :=
  Execution.Family16.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 _gextra1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3d_e_7 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))) v4 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] := projected (k:="spec_object_define_own_prop_array_3d_e") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val]) r801 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5)))) (first (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))) z3.2.1
    have z8 : Free (@F.native_error_range_0).val := bounded_native_error (@F.native_error_range_0) (@total_native_error_range_0).2
    have z9 : Free (@F.spec_error_1 (@F.native_error_range_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_range_0).val]) r718 ⟨z8, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_error_1 (F.native_error_range_0)) v10) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5)))).val] (first (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))), i2, (@total_spec_error_1 (@F.native_error_range_0) (@total_native_error_range_0).2).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d2 : v10.val.ok = true := (firstChild prior h2).1
    have z12 : Free v10.val := (firstChild prior h2).2
    exact ⟨⟨d2, z12⟩, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _gextra1 g2 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3d_e_7 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))) v4 v10 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] := projected (k:="spec_object_define_own_prop_array_3d_e") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val]) r801 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5)))) (first (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))) z3.2.1
    have z8 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) (SiteModel.Rep.clean (primNumber (@F.JsNumber_of_int_1 v4) (numberOfInt v4 (Stored.integerFits v4 (first (rest (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))))))
    have z9 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) z8
    have z10 : Free (@F.Some_1 .t_value (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)))).val := assembled (k:="Some") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))).val]) r70 ⟨z9, trivial⟩
    have z11 : Free (@F.descriptor_with_value_2 v10 (@F.Some_1 .t_value (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))))).val := @make_descriptor_with_value_2 v10 (@F.Some_1 .t_value (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)))) (updateValue v10 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) (primNumber (@F.JsNumber_of_int_1 v4) (numberOfInt v4 (Stored.integerFits v4 (first (rest (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))))))).2 z10
    have z12 : Free v6.val := moved g2 z11
    have z13 : Free (@F.spec_object_define_own_prop_array_3f_g_6 v3 v4 v9 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8))).val := assembled (k:="spec_object_define_own_prop_array_3f_g") (xs:=[v3.val,v4.val,v9.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val]) r802 ⟨z3.1, z3.2.2.1, z3.2.2.2.2.2.2.1, z12, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_array_3f_g_6 v3 v4 v9 v6 v7 v8) v11) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5)))).val] (first (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))), i2, (@total_spec_object_define_own_prop_array_3f_g_6 v3 v4 v9 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) (Witness.total v3 rfl) (first (rest (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))) (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))))) (transfer g2 (updateValue v10 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) (primNumber (@F.JsNumber_of_int_1 v4) (numberOfInt v4 (Stored.integerFits v4 (first (rest (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))))))).2) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))))).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d3 : v11.val.ok = true := (firstChild prior h3).1
    have z16 : Free v11.val := (firstChild prior h3).2
    exact ⟨⟨d3, z16⟩, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3f_g_6 v2 v4 v3 v5 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7))).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v4.val,v3.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] := projected (k:="spec_object_define_own_prop_array_3f_g") (xs:=[v2.val,v4.val,v3.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val]) r802 i3 before.2.2
    have z4 : Free (@F.builtin_define_own_prop_default_0).val := assembled (k:="builtin_define_own_prop_default") (xs:=[]) r125 trivial
    have z5 : Free (@F.lit27).val := bounded_string (@F.lit27) (@total_lit27).2
    have z6 : Free (@F.spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 (@F.lit27) v5 v6).val := assembled (k:="spec_object_define_own_prop_1") (xs:=[(@F.builtin_define_own_prop_default_0).val,v2.val,(@F.lit27).val,v5.val,v6.val]) r789 ⟨z4, z3.1, z5, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v5 v6) v8) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 (@F.lit27) v5 v6 (@total_builtin_define_own_prop_default_0).2 (Witness.total v2 rfl) (@total_lit27).2 (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3f_g" [v2.val,v4.val,v3.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3f_g" [v2.val,v4.val,v3.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v8.val.ok = true := (firstChild prior h2).1
    have z9 : Free v8.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _gextra1 _gextra2 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3f_g_6 v2 v3 v4 v5 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7))).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] := projected (k:="spec_object_define_own_prop_array_3f_g") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val]) r802 i3 before.2.2
    have z6 : Free (@F.spec_object_define_own_prop_reject_1 v6).val := assembled (k:="spec_object_define_own_prop_reject") (xs:=[v6.val]) r823 ⟨z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v8) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_reject_1 v6 (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3f_g" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v8.val.ok = true := (firstChild prior h2).1
    have z9 : Free v8.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 gextra1 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3f_g_6 v2 v3 v4 v5 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7))).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] := projected (k:="spec_object_define_own_prop_array_3f_g") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val]) r802 i3 before.2.2
    have z4 : Free (@F.spec_object_define_own_prop_array_3h_i_6 v2 v3 v4 v5 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7))).val := assembled (k:="spec_object_define_own_prop_array_3h_i") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val]) r803 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_array_3h_i_6 v2 v3 v4 v5 v6 v7) v8) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_array_3h_i_6 v2 v3 v4 v5 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) (Witness.total v2 rfl) (first (inputs "<" [v3.val,v4.val] (positive gextra1))) (first (rest (inputs "<" [v3.val,v4.val] (positive gextra1)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3f_g" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3f_g" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3f_g" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3)))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v8.val.ok = true := (firstChild prior h2).1
    have z7 : Free v8.val := (firstChild prior h2).2
    exact ⟨⟨d2, z7⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3h_i_6 v2 v3 v4 v5 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7))).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] := projected (k:="spec_object_define_own_prop_array_3h_i") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val]) r803 i3 before.2.2
    have z4 : Free (@F.true_0).val := bounded_bool (@F.true_0) (@total_true_0).2
    have z5 : Free (@F.spec_object_define_own_prop_array_3j_7 v2 v3 v4 v5 (@F.true_0) v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7))).val := assembled (k:="spec_object_define_own_prop_array_3j") (xs:=[v2.val,v3.val,v4.val,v5.val,(@F.true_0).val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val]) r804 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z4, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_array_3j_7 v2 v3 v4 v5 (F.true_0) v6 v7) v8) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_array_3j_7 v2 v3 v4 v5 (@F.true_0) v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3))))) (@total_true_0).2 (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3)))))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v8.val.ok = true := (firstChild prior h2).1
    have z8 : Free v8.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3h_i_6 v2 v3 v4 v5 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7))).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] := projected (k:="spec_object_define_own_prop_array_3h_i") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val]) r803 i3 before.2.2
    have z4 : Free (@F.false_0).val := bounded_bool (@F.false_0) (@total_false_0).2
    have z7 : Free (@F.descriptor_with_writable_2 v5 (@F.Some_1 .t_bool (@F.true_0))).val := @make_descriptor_with_writable_2 v5 (@F.Some_1 .t_bool (@F.true_0)) (updateWritable v5 (@F.true_0) (first (inputs "descriptor_writable" [v5.val] (transfer g1 (@total_Some_1 .t_bool (@F.false_0) (@total_false_0).2).2))) (yesRep)).2 z3.2.2.2.1
    have z8 : Free (@F.spec_object_define_own_prop_array_3j_7 v2 v3 v4 (@F.descriptor_with_writable_2 v5 (@F.Some_1 .t_bool (@F.true_0))) (@F.false_0) v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7))).val := assembled (k:="spec_object_define_own_prop_array_3j") (xs:=[v2.val,v3.val,v4.val,(@F.descriptor_with_writable_2 v5 (@F.Some_1 .t_bool (@F.true_0))).val,(@F.false_0).val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val]) r804 ⟨z3.1, z3.2.1, z3.2.2.1, z7, z4, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_array_3j_7 v2 v3 v4 (F.descriptor_with_writable_2 v5 (F.Some_1 (F.true_0))) (F.false_0) v6 v7) v8) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_array_3j_7 v2 v3 v4 (@F.descriptor_with_writable_2 v5 (@F.Some_1 .t_bool (@F.true_0))) (@F.false_0) v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3)))) (updateWritable v5 (@F.true_0) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3))))) (yesRep)).2 (@total_false_0).2 (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3h_i" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val] i3)))))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v8.val.ok = true := (firstChild prior h2).1
    have z11 : Free v8.val := (firstChild prior h2).2
    exact ⟨⟨d2, z11⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3j_7 v2 v3 v4 v5 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8))).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val] := projected (k:="spec_object_define_own_prop_array_3j") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val]) r804 i3 before.2.2
    have z4 : Free (@F.builtin_define_own_prop_default_0).val := assembled (k:="builtin_define_own_prop_default") (xs:=[]) r125 trivial
    have z5 : Free (@F.lit27).val := bounded_string (@F.lit27) (@total_lit27).2
    have z6 : Free (@F.spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 (@F.lit27) v5 v7).val := assembled (k:="spec_object_define_own_prop_1") (xs:=[(@F.builtin_define_own_prop_default_0).val,v2.val,(@F.lit27).val,v5.val,v7.val]) r789 ⟨z4, z3.1, z5, z3.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v5 v7) v9) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 (@F.lit27) v5 v7 (@total_builtin_define_own_prop_default_0).2 (Witness.total v2 rfl) (@total_lit27).2 (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3j" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val] i3))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3j" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val] i3)))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v9.val.ok = true := (firstChild prior h1).1
    have z9 : Free v9.val := (firstChild prior h1).2
    have z10 : Free (@F.spec_object_define_own_prop_array_3k_l_8 v2 v9 v3 v4 v5 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8))).val := assembled (k:="spec_object_define_own_prop_array_3k_l") (xs:=[v2.val,v9.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val]) r805 ⟨z3.1, z9, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, z3.2.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_array_3k_l_8 v2 v9 v3 v4 v5 v6 v7 v8) v10) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_array_3k_l_8 v2 v9 v3 v4 v5 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) (Witness.total v2 rfl) d1 (first (rest (inputs "spec_object_define_own_prop_array_3j" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3j" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3j" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3j" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3j" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val] i3))))))) (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3j" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val] i3))))))))).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v10.val.ok = true := (later prior h2).1
    have z13 : Free v10.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 v7 v8 v9 entry before _prior => by
    have i3 : (@F.spec_object_define_own_prop_array_3k_l_8 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v4 v5 v6 v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] := projected (k:="spec_object_define_own_prop_array_3k_l") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val]) r805 i3 before.2.2
    exact ⟨⟨(first (rest (inputs "spec_object_define_own_prop_array_3k_l" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] i3))), z3.2.1⟩, noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3k_l_8 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5 v6 v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] := projected (k:="spec_object_define_own_prop_array_3k_l") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val]) r805 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (rest (inputs "spec_object_define_own_prop_array_3k_l" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] i3))) z3.2.1
    have z8 : Free (@F.spec_object_define_own_prop_array_3l_6 v3 v4 v5 v6 v7 v8).val := assembled (k:="spec_object_define_own_prop_array_3l") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val]) r806 ⟨z3.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, z3.2.2.2.2.2.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_6 v3 v4 v5 v6 v7 v8) v10) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (rest (inputs "spec_object_define_own_prop_array_3k_l" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] i3))))), i2, (@total_spec_object_define_own_prop_array_3l_6 v3 v4 v5 v6 v7 v8 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_object_define_own_prop_array_3k_l" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3k_l" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3k_l" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3k_l" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] i3))))))) (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3k_l" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] i3))))))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v10.val.ok = true := (firstChild prior h1).1
    have z11 : Free v10.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_6 v2 v3 v4 v5 v6 v7).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] := projected (k:="spec_object_define_own_prop_array_3l") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,v7.val]) r806 i3 before.2.2
    have z4 : Free (@F.sym43 v4 (@F.sym45)).val := bounded_int (@F.sym43 v4 (@F.sym45)) (SiteModel.Rep.clean (minusRep v4 (@F.sym45) (Stored.integerFits v4 (first (rest (inputs "<" [v3.val,v4.val] (positive g1))))) (oneRep)))
    have z5 : Free (@F.spec_object_define_own_prop_array_3l_ii_6 v2 v3 (@F.sym43 v4 (@F.sym45)) v5 v6 v7).val := assembled (k:="spec_object_define_own_prop_array_3l_ii") (xs:=[v2.val,v3.val,(@F.sym43 v4 (@F.sym45)).val,v5.val,v6.val,v7.val]) r807 ⟨z3.1, z3.2.1, z4, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_ii_6 v2 v3 (F.sym43 v4 (F.sym45)) v5 v6 v7) v8) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_array_3l_ii_6 v2 v3 (@F.sym43 v4 (@F.sym45)) v5 v6 v7 (Witness.total v2 rfl) (first (inputs "<" [v3.val,v4.val] (positive g1))) (SiteModel.Rep.clean (minusRep v4 (@F.sym45) (Stored.integerFits v4 (first (rest (inputs "<" [v3.val,v4.val] (positive g1))))) (oneRep))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3)))))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v8.val.ok = true := (firstChild prior h2).1
    have z8 : Free v8.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_ii_6 v2 v3 v4 v5 v6 v7).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] := projected (k:="spec_object_define_own_prop_array_3l_ii") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,v7.val]) r807 i3 before.2.2
    have z4 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) (SiteModel.Rep.clean (primNumber (@F.JsNumber_of_int_1 v4) (numberOfInt v4 (Stored.integerFits v4 (first (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3))))))))
    have z5 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) z4
    have z6 : Free (@F.spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)))).val := assembled (k:="spec_to_string") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))).val]) r898 ⟨z5, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_string_1 (F.value_prim_1 (F.JsNumber_of_int_1 v4))) v8) := ⟨⟨i1, i2, (@total_spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) (primNumber (@F.JsNumber_of_int_1 v4) (numberOfInt v4 (Stored.integerFits v4 (first (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3)))))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v8.val.ok = true := (firstChild prior h1).1
    have z9 : Free v8.val := (firstChild prior h1).2
    have z10 : Free (@F.spec_object_define_own_prop_array_3l_ii_1_7 v2 v3 v4 v5 v6 v7 v8).val := assembled (k:="spec_object_define_own_prop_array_3l_ii_1") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,v8.val]) r808 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, z9, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_ii_1_7 v2 v3 v4 v5 v6 v7 v8) v9) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_array_3l_ii_1_7 v2 v3 v4 v5 v6 v7 v8 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_array_3l_ii" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3))))))) d1).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v9.val.ok = true := (later prior h2).1
    have z13 : Free v9.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_ii_1_7 v3 v5 v6 v7 v8 v9 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] := projected (k:="spec_object_define_own_prop_array_3l_ii_1") (xs:=[v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val]) r808 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))) z3.2.2.2.2.2.2.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))) z4.2.1
    have z6 : FreeList [(@F.value_prim_1 (@F.prim_string_1 v4)).val] := @expose_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))))) z5.1
    have z7 : FreeList [(@F.prim_string_1 v4).val] := @expose_value_prim_1 (@F.prim_string_1 v4) (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))))))) z6.1
    have z8 : FreeList [v4.val] := @expose_prim_string_1 v4 (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))))))))) z7.1
    have z9 : Free (@F.false_0).val := bounded_bool (@F.false_0) (@total_false_0).2
    have z10 : Free (@F.spec_object_delete_3 v3 v4 (@F.false_0)).val := assembled (k:="spec_object_delete") (xs:=[v3.val,v4.val,(@F.false_0).val]) r825 ⟨z3.1, z8.1, z9, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_delete_3 v3 v4 (F.false_0)) v10) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))), i2, (@total_spec_object_delete_3 v3 v4 (@F.false_0) (Witness.total v3 rfl) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))))))))))) (@total_false_0).2).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d1 : v10.val.ok = true := (firstChild prior h1).1
    have z13 : Free v10.val := (firstChild prior h1).2
    have z14 : Free (@F.spec_object_define_own_prop_array_3l_ii_2_7 v3 v5 v6 v7 v8 v9 v10).val := assembled (k:="spec_object_define_own_prop_array_3l_ii_2") (xs:=[v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,v10.val]) r809 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, z13, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_ii_2_7 v3 v5 v6 v7 v8 v9 v10) v11) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))), i2, (@total_spec_object_define_own_prop_array_3l_ii_2_7 v3 v5 v6 v7 v8 v9 v10 (Witness.total v3 rfl) (first (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))) d1).2⟩, ⟨z4.1, before.2.1, z14⟩⟩
    have d2 : v11.val.ok = true := (later prior h2).1
    have z17 : Free v11.val := (later prior h2).2
    exact ⟨⟨d2, z17⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_ii_2_7 v3 v4 v5 v6 v7 v8 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] := projected (k:="spec_object_define_own_prop_array_3l_ii_2") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r809 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))) z3.2.2.2.2.2.2.1
    have z8 : Free (@F.spec_object_define_own_prop_array_3l_6 v3 v4 v5 v6 v7 v8).val := assembled (k:="spec_object_define_own_prop_array_3l") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val]) r806 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_6 v3 v4 v5 v6 v7 v8) v9) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))))), i2, (@total_spec_object_define_own_prop_array_3l_6 v3 v4 v5 v6 v7 v8 (Witness.total v3 rfl) (first (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v9.val.ok = true := (firstChild prior h1).1
    have z11 : Free v9.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_ii_2_7 v3 v4 v5 v6 v7 v8 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] := projected (k:="spec_object_define_own_prop_array_3l_ii_2") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val]) r809 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))) z3.2.2.2.2.2.2.1
    have z8 : Free (@F.spec_object_define_own_prop_array_3l_iii_1_5 v3 v5 v6 v7 v8).val := assembled (k:="spec_object_define_own_prop_array_3l_iii_1") (xs:=[v3.val,v5.val,v6.val,v7.val,v8.val]) r810 ⟨z3.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_iii_1_5 v3 v5 v6 v7 v8) v9) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))))), i2, (@total_spec_object_define_own_prop_array_3l_iii_1_5 v3 v5 v6 v7 v8 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v9.val.ok = true := (firstChild prior h1).1
    have z11 : Free v9.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_iii_1_5 v2 v3 v4 v6 v7).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v6.val,v7.val] := projected (k:="spec_object_define_own_prop_array_3l_iii_1") (xs:=[v2.val,v3.val,v4.val,v6.val,v7.val]) r810 i3 before.2.2
    have z4 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v3 (@F.sym45)))).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v3 (@F.sym45)))) (SiteModel.Rep.clean (primNumber (@F.JsNumber_of_int_1 (@F.sym40 v3 (@F.sym45))) (numberOfInt (@F.sym40 v3 (@F.sym45)) (plusRep v3 (@F.sym45) (Stored.integerFits v3 (first (rest (inputs "spec_object_define_own_prop_array_3l_iii_1" [v2.val,v3.val,v4.val,v6.val,v7.val] i3)))) (oneRep)))))
    have z5 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v3 (@F.sym45))))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v3 (@F.sym45)))) z4
    have z6 : Free (@F.Some_1 .t_value (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v3 (@F.sym45)))))).val := assembled (k:="Some") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v3 (@F.sym45))))).val]) r70 ⟨z5, trivial⟩
    have z7 : Free (@F.descriptor_with_value_2 v4 (@F.Some_1 .t_value (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v3 (@F.sym45))))))).val := @make_descriptor_with_value_2 v4 (@F.Some_1 .t_value (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v3 (@F.sym45)))))) (updateValue v4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v3 (@F.sym45))))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3l_iii_1" [v2.val,v3.val,v4.val,v6.val,v7.val] i3)))) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v3 (@F.sym45)))) (primNumber (@F.JsNumber_of_int_1 (@F.sym40 v3 (@F.sym45))) (numberOfInt (@F.sym40 v3 (@F.sym45)) (plusRep v3 (@F.sym45) (Stored.integerFits v3 (first (rest (inputs "spec_object_define_own_prop_array_3l_iii_1" [v2.val,v3.val,v4.val,v6.val,v7.val] i3)))) (oneRep)))))).2 z6
    have z8 : Free v5.val := moved g1 z7
    have z9 : Free (@F.spec_object_define_own_prop_array_3l_iii_2_4 v2 v5 v6 v7).val := assembled (k:="spec_object_define_own_prop_array_3l_iii_2") (xs:=[v2.val,v5.val,v6.val,v7.val]) r811 ⟨z3.1, z8, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_2_4 v2 v5 v6 v7) v8) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_array_3l_iii_2_4 v2 v5 v6 v7 (Witness.total v2 rfl) (transfer g1 (updateValue v4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v3 (@F.sym45))))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3l_iii_1" [v2.val,v3.val,v4.val,v6.val,v7.val] i3)))) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v3 (@F.sym45)))) (primNumber (@F.JsNumber_of_int_1 (@F.sym40 v3 (@F.sym45))) (numberOfInt (@F.sym40 v3 (@F.sym45)) (plusRep v3 (@F.sym45) (Stored.integerFits v3 (first (rest (inputs "spec_object_define_own_prop_array_3l_iii_1" [v2.val,v3.val,v4.val,v6.val,v7.val] i3)))) (oneRep)))))).2) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_iii_1" [v2.val,v3.val,v4.val,v6.val,v7.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_iii_1" [v2.val,v3.val,v4.val,v6.val,v7.val] i3))))))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v8.val.ok = true := (firstChild prior h2).1
    have z12 : Free v8.val := (firstChild prior h2).2
    exact ⟨⟨d2, z12⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_iii_2_4 v2 v3 (@F.false_0) v5).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,(@F.false_0).val,v5.val] := projected (k:="spec_object_define_own_prop_array_3l_iii_2") (xs:=[v2.val,v3.val,(@F.false_0).val,v5.val]) r811 i3 before.2.2
    have z4 : Free (@F.descriptor_with_writable_2 v3 (@F.Some_1 .t_bool (@F.false_0))).val := @make_descriptor_with_writable_2 v3 (@F.Some_1 .t_bool (@F.false_0)) (updateWritable v3 (@F.false_0) (first (rest (inputs "spec_object_define_own_prop_array_3l_iii_2" [v2.val,v3.val,(@F.false_0).val,v5.val] i3))) (noRep)).2 z3.2.1
    have z5 : Free (@F.spec_object_define_own_prop_array_3l_iii_3_3 v2 (@F.descriptor_with_writable_2 v3 (@F.Some_1 .t_bool (@F.false_0))) v5).val := assembled (k:="spec_object_define_own_prop_array_3l_iii_3") (xs:=[v2.val,(@F.descriptor_with_writable_2 v3 (@F.Some_1 .t_bool (@F.false_0))).val,v5.val]) r812 ⟨z3.1, z4, z3.2.2.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_3_3 v2 (F.descriptor_with_writable_2 v3 (F.Some_1 (F.false_0))) v5) v4) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_array_3l_iii_3_3 v2 (@F.descriptor_with_writable_2 v3 (@F.Some_1 .t_bool (@F.false_0))) v5 (Witness.total v2 rfl) (updateWritable v3 (@F.false_0) (first (rest (inputs "spec_object_define_own_prop_array_3l_iii_2" [v2.val,v3.val,(@F.false_0).val,v5.val] i3))) (noRep)).2 (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_iii_2" [v2.val,v3.val,(@F.false_0).val,v5.val] i3)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z8 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_iii_2_4 v2 v3 (@F.true_0) v5).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,(@F.true_0).val,v5.val] := projected (k:="spec_object_define_own_prop_array_3l_iii_2") (xs:=[v2.val,v3.val,(@F.true_0).val,v5.val]) r811 i3 before.2.2
    have z4 : Free (@F.spec_object_define_own_prop_array_3l_iii_3_3 v2 v3 v5).val := assembled (k:="spec_object_define_own_prop_array_3l_iii_3") (xs:=[v2.val,v3.val,v5.val]) r812 ⟨z3.1, z3.2.1, z3.2.2.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_3_3 v2 v3 v5) v4) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_array_3l_iii_3_3 v2 v3 v5 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_array_3l_iii_2" [v2.val,v3.val,(@F.true_0).val,v5.val] i3))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l_iii_2" [v2.val,v3.val,(@F.true_0).val,v5.val] i3)))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_iii_3_3 v2 v3 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v6.val] := projected (k:="spec_object_define_own_prop_array_3l_iii_3") (xs:=[v2.val,v3.val,v6.val]) r812 i3 before.2.2
    have z4 : Free (@F.builtin_define_own_prop_default_0).val := assembled (k:="builtin_define_own_prop_default") (xs:=[]) r125 trivial
    have z5 : Free (@F.lit27).val := bounded_string (@F.lit27) (@total_lit27).2
    have z6 : Free (@F.false_0).val := bounded_bool (@F.false_0) (@total_false_0).2
    have z7 : Free (@F.spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 (@F.lit27) v3 (@F.false_0)).val := assembled (k:="spec_object_define_own_prop_1") (xs:=[(@F.builtin_define_own_prop_default_0).val,v2.val,(@F.lit27).val,v3.val,(@F.false_0).val]) r789 ⟨z4, z3.1, z5, z3.2.1, z6, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v3 (F.false_0)) v4) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 (@F.lit27) v3 (@F.false_0) (@total_builtin_define_own_prop_default_0).2 (Witness.total v2 rfl) (@total_lit27).2 (first (rest (inputs "spec_object_define_own_prop_array_3l_iii_3" [v2.val,v3.val,v6.val] i3))) (@total_false_0).2).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z10 : Free v4.val := (firstChild prior h1).2
    have z11 : Free (@F.spec_object_define_own_prop_array_3l_iii_4_3 v2 v6 v4).val := assembled (k:="spec_object_define_own_prop_array_3l_iii_4") (xs:=[v2.val,v6.val,v4.val]) r813 ⟨z3.1, z3.2.2.1, z10, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_4_3 v2 v6 v4) v5) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_array_3l_iii_4_3 v2 v6 v4 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_define_own_prop_array_3l_iii_3" [v2.val,v3.val,v6.val] i3)))) d1).2⟩, ⟨before.1, before.2.1, z11⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z14 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z14⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_iii_4_3 v3 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] := projected (k:="spec_object_define_own_prop_array_3l_iii_4") (xs:=[v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val]) r813 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3l_iii_4" [v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3)))) z3.2.2.1
    have z8 : Free (@F.spec_object_define_own_prop_reject_1 v5).val := assembled (k:="spec_object_define_own_prop_reject") (xs:=[v5.val]) r823 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_reject_1 v5) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val] (first (rest (rest (inputs "spec_object_define_own_prop_array_3l_iii_4" [v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3)))))), i2, (@total_spec_object_define_own_prop_reject_1 v5 (first (rest (inputs "spec_object_define_own_prop_array_3l_iii_4" [v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3)))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z11 : Free v7.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3l_6 v2 v3 v4 v5 v6 v7).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] := projected (k:="spec_object_define_own_prop_array_3l") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,v7.val]) r806 i3 before.2.2
    have z4 : Free (@F.spec_object_define_own_prop_array_3m_n_2 v2 v6).val := assembled (k:="spec_object_define_own_prop_array_3m_n") (xs:=[v2.val,v6.val]) r814 ⟨z3.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_array_3m_n_2 v2 v6) v8) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_array_3m_n_2 v2 v6 (Witness.total v2 rfl) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3l" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val] i3))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v8.val.ok = true := (firstChild prior h2).1
    have z7 : Free v8.val := (firstChild prior h2).2
    exact ⟨⟨d2, z7⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z3 : FreeList [v2.val,(@F.false_0).val] := projected (k:="spec_object_define_own_prop_array_3m_n") (xs:=[v2.val,(@F.false_0).val]) r814 (@total_spec_object_define_own_prop_array_3m_n_2 v2 (@F.false_0) (Witness.total v2 rfl) (@total_false_0).2).2 before.2.2
    have z4 : Free (@F.builtin_define_own_prop_default_0).val := assembled (k:="builtin_define_own_prop_default") (xs:=[]) r125 trivial
    have z5 : Free (@F.lit27).val := bounded_string (@F.lit27) (@total_lit27).2
    have z6 : Free (@F.None_0 .t_value).val := assembled (k:="None") (xs:=[]) r69 trivial
    have z7 : Free (@F.descriptor_intro_6 (@F.None_0 .t_value) (@F.Some_1 .t_bool (@F.false_0)) (@F.None_0 .t_value) (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.None_0 .t_bool)).val := @make_descriptor_intro_6 (@F.None_0 .t_value) (@F.Some_1 .t_bool (@F.false_0)) (@F.None_0 .t_value) (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.None_0 .t_bool) z6
    have z8 : Free (@F.spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 (@F.lit27) (@F.descriptor_intro_6 (@F.None_0 .t_value) (@F.Some_1 .t_bool (@F.false_0)) (@F.None_0 .t_value) (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.None_0 .t_bool)) (@F.false_0)).val := assembled (k:="spec_object_define_own_prop_1") (xs:=[(@F.builtin_define_own_prop_default_0).val,v2.val,(@F.lit27).val,(@F.descriptor_intro_6 (@F.None_0 .t_value) (@F.Some_1 .t_bool (@F.false_0)) (@F.None_0 .t_value) (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.None_0 .t_bool)).val,(@F.false_0).val]) r789 ⟨z4, z3.1, z5, z7, z3.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) (F.descriptor_intro_6 (F.None_0) (F.Some_1 (F.false_0)) (F.None_0) (F.None_0) (F.None_0) (F.None_0)) (F.false_0)) v3) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 (@F.lit27) (@F.descriptor_intro_6 (@F.None_0 .t_value) (@F.Some_1 .t_bool (@F.false_0)) (@F.None_0 .t_value) (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.None_0 .t_bool)) (@F.false_0) (@total_builtin_define_own_prop_default_0).2 (Witness.total v2 rfl) (@total_lit27).2 (@total_descriptor_intro_6 (@F.None_0 .t_value) (@F.Some_1 .t_bool (@F.false_0)) (@F.None_0 .t_value) (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.None_0 .t_bool) (@total_None_0 .t_value).2 (@total_Some_1 .t_bool (@F.false_0) (@total_false_0).2).2 (@total_None_0 .t_value).2 (@total_None_0 .t_value).2 (@total_None_0 .t_bool).2 (@total_None_0 .t_bool).2 none (by rw [noneVal]; rfl) (some false) (by rw [someFalse]; rfl) none (by rw [noneVal]; rfl) none (by rw [noneVal]; rfl) none (by rw [noneVal]; rfl) none (by rw [noneVal]; rfl)).2 (@total_false_0).2).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z11 : Free v3.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun v0 _v1 _v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z4 : Free (@F.prim_bool_1 (@F.true_0)).val := bounded_prim (@F.prim_bool_1 (@F.true_0)) (@total_prim_bool_1 (@F.true_0) (@total_true_0).2).2
    have z5 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.true_0)) z4
    have z6 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) before.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_prim_value_get_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_prim_value_get") (xs:=[v2.val,v3.val]) r851 i3 before.2.2
    have z4 : Free (@F.spec_to_object_1 v2).val := assembled (k:="spec_to_object") (xs:=[v2.val]) r894 ⟨z3.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_to_object_1 v2 (first (inputs "spec_prim_value_get" [v2.val,v3.val] i3))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_prim_value_get_1_3 v2 v3 v4).val := assembled (k:="spec_prim_value_get_1") (xs:=[v2.val,v3.val,v4.val]) r852 ⟨z3.1, z3.2.1, z7, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_prim_value_get_1_3 v2 v3 v4) v5) := ⟨⟨i1, i2, (@total_spec_prim_value_get_1_3 v2 v3 v4 (first (inputs "spec_prim_value_get" [v2.val,v3.val] i3)) (first (rest (inputs "spec_prim_value_get" [v2.val,v3.val] i3))) d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z11 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  step

theorem transferFamily17 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family17 cfg g xs) : Transfer g xs :=
  Execution.Family17.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_prim_value_get_1_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val] := projected (k:="spec_prim_value_get_1") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val]) r852 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) (first (rest (rest (inputs "spec_prim_value_get_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val] i3)))) z3.2.2.1
    have z7 : Free (@F.builtin_get_default_0).val := assembled (k:="builtin_get_default") (xs:=[]) r129 trivial
    have z8 : Free v5.val := bounded_object_loc v5 (Witness.total v5 rfl)
    have z9 : Free (@F.spec_object_get_1_4 (@F.builtin_get_default_0) v3 v5 v4).val := assembled (k:="spec_object_get_1") (xs:=[(@F.builtin_get_default_0).val,v3.val,v5.val,v4.val]) r829 ⟨z7, z3.1, z8, z3.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_get_1_4 (F.builtin_get_default_0) v3 v5 v4) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))).val] (first (rest (rest (inputs "spec_prim_value_get_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val] i3)))))), i2, (@total_spec_object_get_1_4 (@F.builtin_get_default_0) v3 v5 v4 (@total_builtin_get_default_0).2 (first (inputs "spec_prim_value_get_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val] i3)) (Witness.total v5 rfl) (first (rest (inputs "spec_prim_value_get_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val] i3)))).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z12 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z12⟩, oneMore h1⟩)
  (fun v0 v1 _v2 _v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z5 : Free (@F.native_error_ref_0).val := bounded_native_error (@F.native_error_ref_0) (@total_native_error_ref_0).2
    have z6 : Free (@F.spec_error_1 (@F.native_error_ref_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_ref_0).val]) r718 ⟨z5, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_ref_0)) v4) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_ref_0) (@total_native_error_ref_0).2).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z9 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _g2 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z7 : Free (@F.native_error_ref_0).val := bounded_native_error (@F.native_error_ref_0) (@total_native_error_ref_0).2
    have z8 : Free (@F.spec_error_1 (@F.native_error_ref_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_ref_0).val]) r718 ⟨z7, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_ref_0)) v4) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_ref_0) (@total_native_error_ref_0).2).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d3 : v4.val.ok = true := (firstChild prior h3).1
    have z11 : Free v4.val := (firstChild prior h3).2
    exact ⟨⟨d3, z11⟩, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 g1 _g2 entry before prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_put_value_2 (@F.resvalue_ref_1 v3) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.resvalue_ref_1 v3).val,v4.val] := projected (k:="spec_put_value") (xs:=[(@F.resvalue_ref_1 v3).val,v4.val]) r855 i3 before.2.2
    have z7 : Free (@F.prealloc_global_0).val := bounded_prealloc (@F.prealloc_global_0) (@total_prealloc_global_0).2
    have z8 : Free (@F.ref_name_1 v3).val := bounded_string (@F.ref_name_1 v3) (by exact (@total_ref_name_1 v3 (first (inputs "ref_is_unresolvable" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_unresolvable" [v3.val] (positive g1))))]; decide)).2)
    have z9 : Free (@F.throw_false_0).val := bounded_bool (@F.throw_false_0) (@total_throw_false_0).2
    have z10 : Free (@F.spec_object_put_4 (show E .t_object_loc from (@F.prealloc_global_0)) (@F.ref_name_1 v3) v4 (@F.throw_false_0)).val := assembled (k:="spec_object_put") (xs:=[(show E .t_object_loc from (@F.prealloc_global_0)).val,(@F.ref_name_1 v3).val,v4.val,(@F.throw_false_0).val]) r844 ⟨z7, z8, z3.2.1, z9, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.spec_object_put_4 (F.prealloc_global_0) (F.ref_name_1 v3) v4 (F.throw_false_0)) v0) := ⟨⟨i1, i2, (@total_spec_object_put_4 (show E .t_object_loc from (@F.prealloc_global_0)) (@F.ref_name_1 v3) v4 (@F.throw_false_0) (@total_prealloc_global_0).2 (by exact (@total_ref_name_1 v3 (first (inputs "ref_is_unresolvable" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_unresolvable" [v3.val] (positive g1))))]; decide)).2) (first (rest (inputs "spec_put_value" [(@F.resvalue_ref_1 v3).val,v4.val] i3))) (@total_throw_false_0).2).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d3 : v0.val.ok = true := (firstChild prior h3).1
    have z13 : Free v0.val := (firstChild prior h3).2
    exact ⟨⟨d3, z13⟩, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 g2 _g3 entry before prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_put_value_2 (@F.resvalue_ref_1 v3) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.resvalue_ref_1 v3).val,v4.val] := projected (k:="spec_put_value") (xs:=[(@F.resvalue_ref_1 v3).val,v4.val]) r855 i3 before.2.2
    have z4 : FreeList [v3.val] := @expose_resvalue_ref_1 v3 (first (inputs "spec_put_value" [(@F.resvalue_ref_1 v3).val,v4.val] i3)) z3.1
    have z5 : Free (@F.ref_base_1 v3).val := @make_ref_base_1 v3 z4.1
    have z6 : Free (@F.ref_base_type_value_1 v0).val := moved g2.symm z5
    have z7 : FreeList [v0.val] := projected (k:="ref_base_type_value") (xs:=[v0.val]) r455 (transfer g2.symm (by exact (@total_ref_base_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)) z6
    have z8 : Free (@F.ref_name_1 v3).val := bounded_string (@F.ref_name_1 v3) (by exact (@total_ref_name_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)
    have z9 : Free (@F.ref_strict_1 v3).val := bounded_bool (@F.ref_strict_1 v3) (by exact (@total_ref_strict_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)
    have z10 : Free (@F.spec_prim_value_put_4 v0 (@F.ref_name_1 v3) v4 (@F.ref_strict_1 v3)).val := assembled (k:="spec_prim_value_put") (xs:=[v0.val,(@F.ref_name_1 v3).val,v4.val,(@F.ref_strict_1 v3).val]) r853 ⟨z7.1, z8, z3.2.1, z9, trivial⟩
    have h4 : Ready (.expr v1 v2 (F.spec_prim_value_put_4 v0 (F.ref_name_1 v3) v4 (F.ref_strict_1 v3)) v5) := ⟨⟨i1, i2, (@total_spec_prim_value_put_4 v0 (@F.ref_name_1 v3) v4 (@F.ref_strict_1 v3) (first (inputs "ref_base_type_value" [v0.val] (transfer g2.symm (by exact (@total_ref_base_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)))) (by exact (@total_ref_name_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2) (first (rest (inputs "spec_put_value" [(@F.resvalue_ref_1 v3).val,v4.val] i3))) (by exact (@total_ref_strict_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d4 : v5.val.ok = true := (firstChild prior h4).1
    have z13 : Free v5.val := (firstChild prior h4).2
    exact ⟨⟨d4, z13⟩, oneMore h4⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _g2 _g3 entry before prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_put_value_2 (@F.resvalue_ref_1 v3) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.resvalue_ref_1 v3).val,v4.val] := projected (k:="spec_put_value") (xs:=[(@F.resvalue_ref_1 v3).val,v4.val]) r855 i3 before.2.2
    have z5 : Free v0.val := bounded_object_loc v0 (Witness.total v0 rfl)
    have z9 : Free (@F.ref_name_1 v3).val := bounded_string (@F.ref_name_1 v3) (by exact (@total_ref_name_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)
    have z10 : Free (@F.ref_strict_1 v3).val := bounded_bool (@F.ref_strict_1 v3) (by exact (@total_ref_strict_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)
    have z11 : Free (@F.spec_object_put_4 v0 (@F.ref_name_1 v3) v4 (@F.ref_strict_1 v3)).val := assembled (k:="spec_object_put") (xs:=[v0.val,(@F.ref_name_1 v3).val,v4.val,(@F.ref_strict_1 v3).val]) r844 ⟨z5, z9, z3.2.1, z10, trivial⟩
    have h4 : Ready (.expr v1 v2 (F.spec_object_put_4 v0 (F.ref_name_1 v3) v4 (F.ref_strict_1 v3)) v5) := ⟨⟨i1, i2, (@total_spec_object_put_4 v0 (@F.ref_name_1 v3) v4 (@F.ref_strict_1 v3) (Witness.total v0 rfl) (by exact (@total_ref_name_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2) (first (rest (inputs "spec_put_value" [(@F.resvalue_ref_1 v3).val,v4.val] i3))) (by exact (@total_ref_strict_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)).2⟩, ⟨before.1, before.2.1, z11⟩⟩
    have d4 : v5.val.ok = true := (firstChild prior h4).1
    have z14 : Free v5.val := (firstChild prior h4).2
    exact ⟨⟨d4, z14⟩, oneMore h4⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_put_value_2 (@F.resvalue_ref_1 v3) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.resvalue_ref_1 v3).val,v4.val] := projected (k:="spec_put_value") (xs:=[(@F.resvalue_ref_1 v3).val,v4.val]) r855 i3 before.2.2
    have z4 : FreeList [v3.val] := @expose_resvalue_ref_1 v3 (first (inputs "spec_put_value" [(@F.resvalue_ref_1 v3).val,v4.val] i3)) z3.1
    have z5 : Free (@F.ref_base_1 v3).val := @make_ref_base_1 v3 z4.1
    have z6 : Free (@F.ref_base_type_env_loc_1 v0).val := moved g1.symm z5
    have z7 : FreeList [v0.val] := projected (k:="ref_base_type_env_loc") (xs:=[v0.val]) r454 (@total_ref_base_type_env_loc_1 v0 (Witness.total v0 rfl)).2 z6
    have z8 : Free (@F.ref_name_1 v3).val := bounded_string (@F.ref_name_1 v3) (by exact (@total_ref_name_1 v3 (first (inputs "ref_base" [v3.val] (transfer g1 (@total_ref_base_type_env_loc_1 v0 (Witness.total v0 rfl)).2))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_base" [v3.val] (transfer g1 (@total_ref_base_type_env_loc_1 v0 (Witness.total v0 rfl)).2))))]; decide)).2)
    have z9 : Free (@F.ref_strict_1 v3).val := bounded_bool (@F.ref_strict_1 v3) (by exact (@total_ref_strict_1 v3 (first (inputs "ref_base" [v3.val] (transfer g1 (@total_ref_base_type_env_loc_1 v0 (Witness.total v0 rfl)).2))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_base" [v3.val] (transfer g1 (@total_ref_base_type_env_loc_1 v0 (Witness.total v0 rfl)).2))))]; decide)).2)
    have z10 : Free (@F.spec_env_record_set_mutable_binding_4 v0 (@F.ref_name_1 v3) v4 (@F.ref_strict_1 v3)).val := assembled (k:="spec_env_record_set_mutable_binding") (xs:=[v0.val,(@F.ref_name_1 v3).val,v4.val,(@F.ref_strict_1 v3).val]) r711 ⟨z7.1, z8, z3.2.1, z9, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_env_record_set_mutable_binding_4 v0 (F.ref_name_1 v3) v4 (F.ref_strict_1 v3)) v5) := ⟨⟨i1, i2, (@total_spec_env_record_set_mutable_binding_4 v0 (@F.ref_name_1 v3) v4 (@F.ref_strict_1 v3) (Witness.total v0 rfl) (by exact (@total_ref_name_1 v3 (first (inputs "resvalue_ref" [v3.val] (first (inputs "spec_put_value" [(@F.resvalue_ref_1 v3).val,v4.val] i3)))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "resvalue_ref" [v3.val] (first (inputs "spec_put_value" [(@F.resvalue_ref_1 v3).val,v4.val] i3)))))]; decide)).2) (first (rest (inputs "spec_put_value" [(@F.resvalue_ref_1 v3).val,v4.val] i3))) (by exact (@total_ref_strict_1 v3 (first (inputs "resvalue_ref" [v3.val] (first (inputs "spec_put_value" [(@F.resvalue_ref_1 v3).val,v4.val] i3)))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "resvalue_ref" [v3.val] (first (inputs "spec_put_value" [(@F.resvalue_ref_1 v3).val,v4.val] i3)))))]; decide)).2)).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z13 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z13⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_prim_value_put_4 (@F.value_prim_1 v2) v3 v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.value_prim_1 v2).val,v3.val,v4.val,v5.val] := projected (k:="spec_prim_value_put") (xs:=[(@F.value_prim_1 v2).val,v3.val,v4.val,v5.val]) r853 i3 before.2.2
    have z4 : FreeList [v2.val] := @expose_value_prim_1 v2 (first (inputs "spec_prim_value_put" [(@F.value_prim_1 v2).val,v3.val,v4.val,v5.val] i3)) z3.1
    have z5 : Free (@F.spec_to_object_1 (@F.value_prim_1 v2)).val := assembled (k:="spec_to_object") (xs:=[(@F.value_prim_1 v2).val]) r894 ⟨z3.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_object_1 v2) v6) := ⟨⟨i1, i2, (@total_spec_to_object_1 (@F.value_prim_1 v2) (first (inputs "spec_prim_value_put" [(@F.value_prim_1 v2).val,v3.val,v4.val,v5.val] i3))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_prim_value_put_1_5 v2 v3 v4 v5 v6).val := assembled (k:="spec_prim_value_put_1") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r854 ⟨z4.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z8, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_prim_value_put_1_5 v2 v3 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_spec_prim_value_put_1_5 v2 v3 v4 v5 v6 (first (inputs "value_prim" [v2.val] (first (inputs "spec_prim_value_put" [(@F.value_prim_1 v2).val,v3.val,v4.val,v5.val] i3)))) (first (rest (inputs "spec_prim_value_put" [(@F.value_prim_1 v2).val,v3.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "spec_prim_value_put" [(@F.value_prim_1 v2).val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "spec_prim_value_put" [(@F.value_prim_1 v2).val,v3.val,v4.val,v5.val] i3))))) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z12 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_prim_value_put_1_5 v3 v4 v5 v6 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7)))).val] := projected (k:="spec_prim_value_put_1") (xs:=[v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7)))).val]) r854 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7))) (first (rest (rest (rest (rest (inputs "spec_prim_value_put_1" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7)))).val] i3)))))) z3.2.2.2.2.1
    have z7 : Free (@F.builtin_put_default_0).val := assembled (k:="builtin_put_default") (xs:=[]) r138 trivial
    have z8 : Free (@F.value_prim_1 v3).val := @make_value_prim_1 v3 z3.1
    have z9 : Free v7.val := bounded_object_loc v7 (Witness.total v7 rfl)
    have z10 : Free (@F.spec_object_put_1_6 (@F.builtin_put_default_0) (@F.value_prim_1 v3) v7 v4 v5 v6).val := assembled (k:="spec_object_put_1") (xs:=[(@F.builtin_put_default_0).val,(@F.value_prim_1 v3).val,v7.val,v4.val,v5.val,v6.val]) r845 ⟨z7, z8, z9, z3.2.1, z3.2.2.1, z3.2.2.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_put_1_6 (F.builtin_put_default_0) v3 v7 v4 v5 v6) v8) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7))).val] (first (rest (rest (rest (rest (inputs "spec_prim_value_put_1" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7)))).val] i3)))))))), i2, (@total_spec_object_put_1_6 (@F.builtin_put_default_0) (@F.value_prim_1 v3) v7 v4 v5 v6 (@total_builtin_put_default_0).2 (@total_value_prim_1 v3 (first (inputs "spec_prim_value_put_1" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7)))).val] i3))).2 (Witness.total v7 rfl) (first (rest (inputs "spec_prim_value_put_1" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7)))).val] i3))) (first (rest (rest (inputs "spec_prim_value_put_1" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7)))).val] i3)))) (first (rest (rest (rest (inputs "spec_prim_value_put_1" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7)))).val] i3)))))).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d1 : v8.val.ok = true := (firstChild prior h1).1
    have z13 : Free v8.val := (firstChild prior h1).2
    exact ⟨⟨d1, z13⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_has_binding_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_env_record_has_binding") (xs:=[v2.val,v3.val]) r706 i3 before.2.2
    have z4 : Free v5.val := fromEnv v0 v2 v5 g1 before.1
    have z5 : Free (@F.spec_env_record_has_binding_1_3 v2 v3 v5).val := assembled (k:="spec_env_record_has_binding_1") (xs:=[v2.val,v3.val,v5.val]) r707 ⟨z3.1, z3.2.1, z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_env_record_has_binding_1_3 v2 v3 v5) v4) := ⟨⟨(first (inputs "env_record_binds" [v0.val,v2.val,v5.val] (positive g1))), i2, (@total_spec_env_record_has_binding_1_3 v2 v3 v5 (Witness.total v2 rfl) (first (rest (inputs "spec_env_record_has_binding" [v2.val,v3.val] i3))) (first (rest (rest (inputs "env_record_binds" [v0.val,v2.val,v5.val] (positive g1)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z8 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 _v1 _v2 v3 v4 v5 g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z9 : Free (@F.prim_bool_1 v5).val := bounded_prim (@F.prim_bool_1 v5) (@total_prim_bool_1 v5 (transfer g1 (alternatives (holds (F.decl_env_record_indom_2 v4 v3)) (@F.true_0) (@F.false_0) (@total_true_0).2 (@total_false_0).2))).2
    have z10 : Free (@F.value_prim_1 (@F.prim_bool_1 v5)).val := @make_value_prim_1 (@F.prim_bool_1 v5) z9
    have z11 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)) z10
    have z12 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))) z11
    have z13 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) before.1 z12
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)) (@total_value_prim_1 (@F.prim_bool_1 v5) (@total_prim_bool_1 v5 (transfer g1 (alternatives (holds (F.decl_env_record_indom_2 v4 v3)) (@F.true_0) (@F.false_0) (@total_true_0).2 (@total_false_0).2))).2).2).2).2).2, z13⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_has_binding_1_3 v2 v3 (@F.env_record_object_2 v4 v5)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,(@F.env_record_object_2 v4 v5).val] := projected (k:="spec_env_record_has_binding_1") (xs:=[v2.val,v3.val,(@F.env_record_object_2 v4 v5).val]) r707 i3 before.2.2
    have z4 : FreeList [v4.val,v5.val] := projected (k:="env_record_object") (xs:=[v4.val,v5.val]) r181 (first (rest (rest (inputs "spec_env_record_has_binding_1" [v2.val,v3.val,(@F.env_record_object_2 v4 v5).val] i3)))) z3.2.2.1
    have z5 : Free (@F.spec_object_has_prop_2 v4 v3).val := assembled (k:="spec_object_has_prop") (xs:=[v4.val,v3.val]) r841 ⟨z4.1, z3.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_has_prop_2 v4 v3) v6) := ⟨⟨i1, i2, (@total_spec_object_has_prop_2 v4 v3 (Witness.total v4 rfl) (first (rest (inputs "spec_env_record_has_binding_1" [v2.val,v3.val,(@F.env_record_object_2 v4 v5).val] i3)))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 g2 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_create_mutable_binding_3 v2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val] := projected (k:="spec_env_record_create_mutable_binding") (xs:=[v2.val,v3.val,v4.val]) r695 i3 before.2.2
    have z4 : Free (@F.false_0).val := bounded_bool (@F.false_0) (@total_false_0).2
    have z5 : Free (@F.unsome_default_2 .t_bool (@F.false_0) v4).val := @make_unsome_default_2 .t_bool (@F.false_0) v4 z4 z3.2.2.1
    have z6 : Free v5.val := moved g1 z5
    have z7 : Free v7.val := fromEnv v0 v2 v7 g2 before.1
    have z8 : Free (@F.spec_env_record_create_mutable_binding_1_4 v2 v3 v5 v7).val := assembled (k:="spec_env_record_create_mutable_binding_1") (xs:=[v2.val,v3.val,v5.val,v7.val]) r696 ⟨z3.1, z3.2.1, z6, z7, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_env_record_create_mutable_binding_1_4 v2 v3 v5 v7) v6) := ⟨⟨(first (inputs "env_record_binds" [v0.val,v2.val,v7.val] (positive g2))), i2, (@total_spec_env_record_create_mutable_binding_1_4 v2 v3 v5 v7 (Witness.total v2 rfl) (first (rest (inputs "spec_env_record_create_mutable_binding" [v2.val,v3.val,v4.val] i3))) (transfer g1 (Stored.someDefault rfl (@F.false_0) v4 (@total_false_0).2 (first (rest (rest (inputs "spec_env_record_create_mutable_binding" [v2.val,v3.val,v4.val] i3))))).2) (first (rest (rest (inputs "env_record_binds" [v0.val,v2.val,v7.val] (positive g2)))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d3 : v6.val.ok = true := (firstChild prior h3).1
    have z11 : Free v6.val := (firstChild prior h3).2
    exact ⟨⟨d3, z11⟩, oneMore h3⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 _g1 g2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_env_record_create_mutable_binding_1_4 v2 v3 v4 (@F.env_record_decl_1 v5)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,(@F.env_record_decl_1 v5).val] := projected (k:="spec_env_record_create_mutable_binding_1") (xs:=[v2.val,v3.val,v4.val,(@F.env_record_decl_1 v5).val]) r696 i3 before.2.2
    have z5 : Free (@F.mutability_of_bool_1 v4).val := @make_mutability_of_bool_1 v4
    have z6 : Free (@F.undef_0).val := bounded_prim (@F.undef_0) (@total_undef_0).2
    have z7 : Free (@F.value_prim_1 (@F.undef_0)).val := @make_value_prim_1 (@F.undef_0) z6
    have z8 : Free (@F.env_record_write_decl_env_5 v0 v2 v3 (@F.mutability_of_bool_1 v4) (@F.value_prim_1 (@F.undef_0))).val := @make_env_record_write_decl_env_5 v0 v2 v3 (@F.mutability_of_bool_1 v4) (@F.value_prim_1 (@F.undef_0)) before.1 z3.1 z3.2.1 z5 z7
    have z9 : Free v6.val := moved g2 z8
    have z10 : Free (@F.out_void_1 v6).val := @make_out_void_1 v6 z9
    exact ⟨⟨(@total_out_void_1 v6 (transfer g2 (Stored.safeDeclare v0 v2 v3 (@F.mutability_of_bool_1 v4) (@F.value_prim_1 (@F.undef_0)) i1 (Witness.total v2 rfl) (first (rest (inputs "spec_env_record_create_mutable_binding_1" [v2.val,v3.val,v4.val,(@F.env_record_decl_1 v5).val] i3))) (@total_mutability_of_bool_1 v4 (first (rest (rest (inputs "spec_env_record_create_mutable_binding_1" [v2.val,v3.val,v4.val,(@F.env_record_decl_1 v5).val] i3))))).2 (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2)).2, z10⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_create_mutable_binding_1_4 v3 v4 v5 (@F.env_record_object_2 v6 v7)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val] := projected (k:="spec_env_record_create_mutable_binding_1") (xs:=[v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val]) r696 i3 before.2.2
    have z4 : FreeList [v6.val,v7.val] := projected (k:="env_record_object") (xs:=[v6.val,v7.val]) r181 (first (rest (rest (rest (inputs "spec_env_record_create_mutable_binding_1" [v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val] i3))))) z3.2.2.2.1
    have z5 : Free (@F.spec_object_has_prop_2 v6 v4).val := assembled (k:="spec_object_has_prop") (xs:=[v6.val,v4.val]) r841 ⟨z4.1, z3.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_has_prop_2 v6 v4) v0) := ⟨⟨i1, i2, (@total_spec_object_has_prop_2 v6 v4 (Witness.total v6 rfl) (first (rest (inputs "spec_env_record_create_mutable_binding_1" [v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val] i3)))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v0.val.ok = true := (firstChild prior h1).1
    have z8 : Free v0.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_env_record_create_mutable_binding_2_5 v3 v4 v5 v6 v0).val := assembled (k:="spec_env_record_create_mutable_binding_2") (xs:=[v3.val,v4.val,v5.val,v6.val,v0.val]) r697 ⟨z3.1, z3.2.1, z3.2.2.1, z4.1, z8, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_env_record_create_mutable_binding_2_5 v3 v4 v5 v6 v0) v8) := ⟨⟨i1, i2, (@total_spec_env_record_create_mutable_binding_2_5 v3 v4 v5 v6 v0 (Witness.total v3 rfl) (first (rest (inputs "spec_env_record_create_mutable_binding_1" [v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val] i3))) (first (rest (rest (inputs "spec_env_record_create_mutable_binding_1" [v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val] i3)))) (Witness.total v6 rfl) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v8.val.ok = true := (later prior h2).1
    have z12 : Free v8.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_create_mutable_binding_2_5 v3 v4 v5 v6 (@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] := projected (k:="spec_env_record_create_mutable_binding_2") (xs:=[v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val]) r697 i3 before.2.2
    have z4 : FreeList [v7.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] := @expose_out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (first (rest (rest (rest (rest (inputs "spec_env_record_create_mutable_binding_2" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))) z3.2.2.2.2.1
    have z8 : Free (@F.undef_0).val := bounded_prim (@F.undef_0) (@total_undef_0).2
    have z9 : Free (@F.value_prim_1 (@F.undef_0)).val := @make_value_prim_1 (@F.undef_0) z8
    have z10 : Free (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.undef_0)) (@F.true_0) (@F.true_0) v5).val := @make_attributes_data_intro_4 (@F.value_prim_1 (@F.undef_0)) (@F.true_0) (@F.true_0) v5 (SiteModel.Rep.clean (dataIntro (@F.value_prim_1 (@F.undef_0)) (@F.true_0) (@F.true_0) v5 (primValue (@F.undef_0) (undefRep)) (@total_true_0).2 (@total_true_0).2 (first (rest (rest (inputs "spec_env_record_create_mutable_binding_2" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))) z9
    have z11 : Free (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.undef_0)) (@F.true_0) (@F.true_0) v5)).val := @make_attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.undef_0)) (@F.true_0) (@F.true_0) v5) z10
    have z12 : Free v0.val := moved g1 z11
    have z13 : Free (@F.descriptor_of_attributes_1 v0).val := @make_descriptor_of_attributes_1 v0 (SiteModel.Rep.clean (description v0 (transferRep g1 (dataField (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.undef_0)) (@F.true_0) (@F.true_0) v5) (dataIntro (@F.value_prim_1 (@F.undef_0)) (@F.true_0) (@F.true_0) v5 (primValue (@F.undef_0) (undefRep)) (@total_true_0).2 (@total_true_0).2 (first (rest (rest (inputs "spec_env_record_create_mutable_binding_2" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))))) z12
    have z14 : Free (@F.throw_true_0).val := bounded_bool (@F.throw_true_0) (@total_throw_true_0).2
    have z15 : Free (@F.spec_object_define_own_prop_4 v6 v4 (@F.descriptor_of_attributes_1 v0) (@F.throw_true_0)).val := assembled (k:="spec_object_define_own_prop") (xs:=[v6.val,v4.val,(@F.descriptor_of_attributes_1 v0).val,(@F.throw_true_0).val]) r788 ⟨z3.2.2.2.1, z3.2.1, z13, z14, trivial⟩
    have h2 : Ready (.expr v7 v2 (F.spec_object_define_own_prop_4 v6 v4 v0 (F.throw_true_0)) v8) := ⟨⟨(first (inputs "out_ter" [v7.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (rest (rest (rest (rest (inputs "spec_env_record_create_mutable_binding_2" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))), i2, (@total_spec_object_define_own_prop_4 v6 v4 (@F.descriptor_of_attributes_1 v0) (@F.throw_true_0) (Witness.total v6 rfl) (first (rest (inputs "spec_env_record_create_mutable_binding_2" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))) (SiteModel.Rep.clean (description v0 (transferRep g1 (dataField (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.undef_0)) (@F.true_0) (@F.true_0) v5) (dataIntro (@F.value_prim_1 (@F.undef_0)) (@F.true_0) (@F.true_0) v5 (primValue (@F.undef_0) (undefRep)) (@total_true_0).2 (@total_true_0).2 (first (rest (rest (inputs "spec_env_record_create_mutable_binding_2" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))))) (@total_throw_true_0).2).2⟩, ⟨z4.1, before.2.1, z15⟩⟩
    have d2 : v8.val.ok = true := (firstChild prior h2).1
    have z18 : Free v8.val := (firstChild prior h2).2
    have z19 : Free (@F.spec_env_record_create_mutable_binding_3_1 v8).val := assembled (k:="spec_env_record_create_mutable_binding_3") (xs:=[v8.val]) r698 ⟨z18, trivial⟩
    have h3 : Ready (.expr v7 v2 (F.spec_env_record_create_mutable_binding_3_1 v8) v9) := ⟨⟨(first (inputs "out_ter" [v7.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (rest (rest (rest (rest (inputs "spec_env_record_create_mutable_binding_2" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))), i2, (@total_spec_env_record_create_mutable_binding_3_1 v8 d2).2⟩, ⟨z4.1, before.2.1, z19⟩⟩
    have d3 : v9.val.ok = true := (later prior h3).1
    have z22 : Free v9.val := (later prior h3).2
    exact ⟨⟨d3, z22⟩, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.spec_env_record_create_mutable_binding_3_1 (@F.out_ter_2 v1 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] := projected (k:="spec_env_record_create_mutable_binding_3") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val]) r698 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 v3).val] := @expose_out_ter_2 v1 (@F.res_normal_1 v3) (first (inputs "spec_env_record_create_mutable_binding_3" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3)) z3.1
    have z6 : Free (@F.out_void_1 v1).val := @make_out_void_1 v1 z4.1
    exact ⟨⟨(@total_out_void_1 v1 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "spec_env_record_create_mutable_binding_3" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))))).2, z6⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_set_mutable_binding_4 v2 v3 v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val] := projected (k:="spec_env_record_set_mutable_binding") (xs:=[v2.val,v3.val,v4.val,v5.val]) r711 i3 before.2.2
    have z4 : Free v7.val := fromEnv v0 v2 v7 g1 before.1
    have z5 : Free (@F.spec_env_record_set_mutable_binding_1_5 v2 v3 v4 v5 v7).val := assembled (k:="spec_env_record_set_mutable_binding_1") (xs:=[v2.val,v3.val,v4.val,v5.val,v7.val]) r712 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_env_record_set_mutable_binding_1_5 v2 v3 v4 v5 v7) v6) := ⟨⟨(first (inputs "env_record_binds" [v0.val,v2.val,v7.val] (positive g1))), i2, (@total_spec_env_record_set_mutable_binding_1_5 v2 v3 v4 v5 v7 (Witness.total v2 rfl) (first (rest (inputs "spec_env_record_set_mutable_binding" [v2.val,v3.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "spec_env_record_set_mutable_binding" [v2.val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "spec_env_record_set_mutable_binding" [v2.val,v3.val,v4.val,v5.val] i3))))) (first (rest (rest (inputs "env_record_binds" [v0.val,v2.val,v7.val] (positive g1)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z8 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 g2 entry before prior => by
    have i1 : v2.val.ok = true := entry.1
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_set_mutable_binding_1_5 v4 v5 v6 v7 (@F.env_record_decl_1 v8)).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v5.val,v6.val,v7.val,(@F.env_record_decl_1 v8).val] := projected (k:="spec_env_record_set_mutable_binding_1") (xs:=[v4.val,v5.val,v6.val,v7.val,(@F.env_record_decl_1 v8).val]) r712 i3 before.2.2
    have z4 : FreeList [v8.val] := projected (k:="env_record_decl") (xs:=[v8.val]) r180 (first (rest (rest (rest (rest (inputs "spec_env_record_set_mutable_binding_1" [v4.val,v5.val,v6.val,v7.val,(@F.env_record_decl_1 v8).val] i3)))))) z3.2.2.2.2.1
    have z5 : Free v1.val := (fromDecl v8 v5 v1 v0 g1 z4.1).1
    have z7 : Free (@F.env_record_write_decl_env_5 v2 v4 v5 v1 v6).val := @make_env_record_write_decl_env_5 v2 v4 v5 v1 v6 before.1 z3.1 z3.2.1 z5 z3.2.2.1
    have z8 : Free (@F.out_void_1 (@F.env_record_write_decl_env_5 v2 v4 v5 v1 v6)).val := @make_out_void_1 (@F.env_record_write_decl_env_5 v2 v4 v5 v1 v6) z7
    have z9 : Free (@F.spec_returns_1 (@F.out_void_1 (@F.env_record_write_decl_env_5 v2 v4 v5 v1 v6))).val := assembled (k:="spec_returns") (xs:=[(@F.out_void_1 (@F.env_record_write_decl_env_5 v2 v4 v5 v1 v6)).val]) r856 ⟨z8, trivial⟩
    have h3 : Ready (.expr v2 v3 (F.spec_returns_1 (F.out_void_1 (F.env_record_write_decl_env_5 v2 v4 v5 v1 v6))) v9) := ⟨⟨i1, i2, (@total_spec_returns_1 (@F.out_void_1 (@F.env_record_write_decl_env_5 v2 v4 v5 v1 v6)) (@total_out_void_1 (@F.env_record_write_decl_env_5 v2 v4 v5 v1 v6) (Stored.safeDeclare v2 v4 v5 v1 v6 i1 (Witness.total v4 rfl) (first (rest (inputs "decl_env_record_binds" [v8.val,v5.val,v1.val,v0.val] (positive g1)))) (first (inputs "mutability_is_mutable" [v1.val] (positive g2))) (first (rest (rest (inputs "spec_env_record_set_mutable_binding_1" [v4.val,v5.val,v6.val,v7.val,(@F.env_record_decl_1 v8).val] i3))))).2).2).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d3 : v9.val.ok = true := (firstChild prior h3).1
    have z12 : Free v9.val := (firstChild prior h3).2
    exact ⟨⟨d3, z12⟩, oneMore h3⟩)
  (fun _v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 _g2 entry before prior => by
    have i1 : v2.val.ok = true := entry.1
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_set_mutable_binding_1_5 v4 v5 v6 v7 (@F.env_record_decl_1 v8)).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v5.val,v6.val,v7.val,(@F.env_record_decl_1 v8).val] := projected (k:="spec_env_record_set_mutable_binding_1") (xs:=[v4.val,v5.val,v6.val,v7.val,(@F.env_record_decl_1 v8).val]) r712 i3 before.2.2
    have z7 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z8 : Free (@F.spec_error_or_void_2 v7 (@F.native_error_type_0)).val := assembled (k:="spec_error_or_void") (xs:=[v7.val,(@F.native_error_type_0).val]) r721 ⟨z3.2.2.2.1, z7, trivial⟩
    have h3 : Ready (.expr v2 v3 (F.spec_error_or_void_2 v7 (F.native_error_type_0)) v9) := ⟨⟨i1, i2, (@total_spec_error_or_void_2 v7 (@F.native_error_type_0) (first (rest (rest (rest (inputs "spec_env_record_set_mutable_binding_1" [v4.val,v5.val,v6.val,v7.val,(@F.env_record_decl_1 v8).val] i3))))) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d3 : v9.val.ok = true := (firstChild prior h3).1
    have z11 : Free v9.val := (firstChild prior h3).2
    exact ⟨⟨d3, z11⟩, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_set_mutable_binding_1_5 v2 v3 v4 v5 (@F.env_record_object_2 v6 v7)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val] := projected (k:="spec_env_record_set_mutable_binding_1") (xs:=[v2.val,v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val]) r712 i3 before.2.2
    have z4 : FreeList [v6.val,v7.val] := projected (k:="env_record_object") (xs:=[v6.val,v7.val]) r181 (first (rest (rest (rest (rest (inputs "spec_env_record_set_mutable_binding_1" [v2.val,v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val] i3)))))) z3.2.2.2.2.1
    have z5 : Free (@F.spec_object_put_4 v6 v3 v4 v5).val := assembled (k:="spec_object_put") (xs:=[v6.val,v3.val,v4.val,v5.val]) r844 ⟨z4.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_put_4 v6 v3 v4 v5) v8) := ⟨⟨i1, i2, (@total_spec_object_put_4 v6 v3 v4 v5 (Witness.total v6 rfl) (first (rest (inputs "spec_env_record_set_mutable_binding_1" [v2.val,v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val] i3))) (first (rest (rest (inputs "spec_env_record_set_mutable_binding_1" [v2.val,v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val] i3)))) (first (rest (rest (rest (inputs "spec_env_record_set_mutable_binding_1" [v2.val,v3.val,v4.val,v5.val,(@F.env_record_object_2 v6 v7).val] i3)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v8.val.ok = true := (firstChild prior h1).1
    have z8 : Free v8.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_get_binding_value_3 v3 v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val] := projected (k:="spec_env_record_get_binding_value") (xs:=[v3.val,v4.val,v5.val]) r703 i3 before.2.2
    have z4 : Free v0.val := fromEnv v1 v3 v0 g1 before.1
    have z5 : Free (@F.spec_env_record_get_binding_value_1_4 v3 v4 v5 v0).val := assembled (k:="spec_env_record_get_binding_value_1") (xs:=[v3.val,v4.val,v5.val,v0.val]) r704 ⟨z3.1, z3.2.1, z3.2.2.1, z4, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_env_record_get_binding_value_1_4 v3 v4 v5 v0) v6) := ⟨⟨(first (inputs "env_record_binds" [v1.val,v3.val,v0.val] (positive g1))), i2, (@total_spec_env_record_get_binding_value_1_4 v3 v4 v5 v0 (Witness.total v3 rfl) (first (rest (inputs "spec_env_record_get_binding_value" [v3.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "spec_env_record_get_binding_value" [v3.val,v4.val,v5.val] i3)))) (first (rest (rest (inputs "env_record_binds" [v1.val,v3.val,v0.val] (positive g1)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z8 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun _v0 _v1 v2 v3 v4 v5 v6 v7 v8 _g1 _g2 entry before prior => by
    have i1 : v2.val.ok = true := entry.1
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_get_binding_value_1_4 v4 v5 v6 (@F.env_record_decl_1 v7)).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v5.val,v6.val,(@F.env_record_decl_1 v7).val] := projected (k:="spec_env_record_get_binding_value_1") (xs:=[v4.val,v5.val,v6.val,(@F.env_record_decl_1 v7).val]) r704 i3 before.2.2
    have z8 : Free (@F.native_error_ref_0).val := bounded_native_error (@F.native_error_ref_0) (@total_native_error_ref_0).2
    have z9 : Free (@F.undef_0).val := bounded_prim (@F.undef_0) (@total_undef_0).2
    have z10 : Free (@F.value_prim_1 (@F.undef_0)).val := @make_value_prim_1 (@F.undef_0) z9
    have z11 : Free (@F.spec_error_or_cst_3 v6 (@F.native_error_ref_0) (@F.value_prim_1 (@F.undef_0))).val := assembled (k:="spec_error_or_cst") (xs:=[v6.val,(@F.native_error_ref_0).val,(@F.value_prim_1 (@F.undef_0)).val]) r720 ⟨z3.2.2.1, z8, z10, trivial⟩
    have h3 : Ready (.expr v2 v3 (F.spec_error_or_cst_3 v6 (F.native_error_ref_0) (F.undef_0)) v8) := ⟨⟨i1, i2, (@total_spec_error_or_cst_3 v6 (@F.native_error_ref_0) (@F.value_prim_1 (@F.undef_0)) (first (rest (rest (inputs "spec_env_record_get_binding_value_1" [v4.val,v5.val,v6.val,(@F.env_record_decl_1 v7).val] i3)))) (@total_native_error_ref_0).2 (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2⟩, ⟨before.1, before.2.1, z11⟩⟩
    have d3 : v8.val.ok = true := (firstChild prior h3).1
    have z14 : Free v8.val := (firstChild prior h3).2
    exact ⟨⟨d3, z14⟩, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 _g2 entry before prior => by
    have i1 : v2.val.ok = true := entry.1
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.spec_env_record_get_binding_value_1_4 v4 v5 v6 (@F.env_record_decl_1 v7)).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v5.val,v6.val,(@F.env_record_decl_1 v7).val] := projected (k:="spec_env_record_get_binding_value_1") (xs:=[v4.val,v5.val,v6.val,(@F.env_record_decl_1 v7).val]) r704 i3 before.2.2
    have z4 : FreeList [v7.val] := projected (k:="env_record_decl") (xs:=[v7.val]) r180 (first (rest (rest (rest (inputs "spec_env_record_get_binding_value_1" [v4.val,v5.val,v6.val,(@F.env_record_decl_1 v7).val] i3))))) z3.2.2.2.1
    have z6 : Free v1.val := (fromDecl v7 v5 v0 v1 g1 z4.1).2
    have z7 : Free (@F.resvalue_value_1 v1).val := @make_resvalue_value_1 v1 z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 v1)).val := @make_res_normal_1 (@F.resvalue_value_1 v1) z7
    have z9 : Free (@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 v1))).val := @make_out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 v1)) before.1 z8
    have z10 : Free (@F.spec_returns_1 (@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 v1)))).val := assembled (k:="spec_returns") (xs:=[(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 v1))).val]) r856 ⟨z9, trivial⟩
    have h3 : Ready (.expr v2 v3 (F.spec_returns_1 (F.out_ter_2 v2 v1)) v8) := ⟨⟨i1, i2, (@total_spec_returns_1 (@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 v1))) (@total_out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 v1)) i1 (@total_res_normal_1 (@F.resvalue_value_1 v1) (@total_resvalue_value_1 v1 (first (rest (rest (rest (inputs "decl_env_record_binds" [v7.val,v5.val,v0.val,v1.val] (positive g1))))))).2).2).2).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d3 : v8.val.ok = true := (firstChild prior h3).1
    have z13 : Free v8.val := (firstChild prior h3).2
    exact ⟨⟨d3, z13⟩, oneMore h3⟩)
  step

end JsProof.JSCert.Typed.NoSymbols
