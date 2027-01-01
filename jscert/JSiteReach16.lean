import JSiteReachTransfer
import JSiteReachSlots0
import JSiteReachSlots1
import JSiteReachSlots2
import JSiteReachSlots3
import JSiteReachSlots4
import JSiteReachSlots5

namespace JsProof.JSCert.Typed.Reach
open Concrete Total Total.Site Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily16 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family16 cfg g xs) : Transfer base g xs :=
  Execution.Family16.rec (motive := fun g xs _ => Transfer base g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 _gextra1 entry _result origin prior => by
    have i3 : (@F.spec_object_define_own_prop_array_3d_e_7 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))) v4 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5)))) (Site.first (Site.rest (Site.inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))).mp (availableSlot ((readNode (k:="spec_object_define_own_prop_array_3d_e") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val]) r801 marker801 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))
    have p2 : Post base (.expr v1 v2 (F.spec_error_1 (F.native_error_range_0)) v10) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_error_1 (F.native_error_range_0)) v10) := ⟨z3, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_range_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_error_1 (F.native_error_range_0)) v10) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _gextra1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_object_define_own_prop_array_3d_e_7 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))) v4 v10 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5)))) (Site.first (Site.rest (Site.inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))).mp (availableSlot ((readNode (k:="spec_object_define_own_prop_array_3d_e") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val]) r801 marker801 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_object_define_own_prop_array_3d_e" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v5))))).val,v4.val,v10.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))
    have p3 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_array_3f_g_6 v3 v4 v9 v6 v7 v8) v11) := firstChild prior
    have h3 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_array_3f_g_6 v3 v4 v9 v6 v7 v8) v11) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop_array_3f_g") (xs:=[v3.val,v4.val,v9.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val]) r802 marker802))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_array_3f_g_6 v3 v4 v9 v6 v7 v8) v11) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 v2 _v3 _v4 v5 v6 _v7 v8 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v5 v6) v8) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v5 v6) v8) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_1") (xs:=[(@F.builtin_define_own_prop_default_0).val,v2.val,(@F.lit27).val,v5.val,v6.val]) r789 marker789))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v5 v6) v8) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 _v4 _v5 v6 _v7 v8 _gextra1 _gextra2 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v8) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v8) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_reject") (xs:=[v6.val]) r823 marker823))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v8) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _gextra1 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_array_3h_i_6 v2 v3 v4 v5 v6 v7) v8) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_array_3h_i_6 v2 v3 v4 v5 v6 v7) v8) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_array_3h_i") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val]) r803 marker803))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_array_3h_i_6 v2 v3 v4 v5 v6 v7) v8) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_array_3j_7 v2 v3 v4 v5 (F.true_0) v6 v7) v8) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_array_3j_7 v2 v3 v4 v5 (F.true_0) v6 v7) v8) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_array_3j") (xs:=[v2.val,v3.val,v4.val,v5.val,(@F.true_0).val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val]) r804 marker804))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_array_3j_7 v2 v3 v4 v5 (F.true_0) v6 v7) v8) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_array_3j_7 v2 v3 v4 (F.descriptor_with_writable_2 v5 (F.Some_1 (F.true_0))) (F.false_0) v6 v7) v8) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_array_3j_7 v2 v3 v4 (F.descriptor_with_writable_2 v5 (F.Some_1 (F.true_0))) (F.false_0) v6 v7) v8) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_array_3j") (xs:=[v2.val,v3.val,v4.val,(@F.descriptor_with_writable_2 v5 (@F.Some_1 .t_bool (@F.true_0))).val,(@F.false_0).val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val]) r804 marker804))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_array_3j_7 v2 v3 v4 (F.descriptor_with_writable_2 v5 (F.Some_1 (F.true_0))) (F.false_0) v6 v7) v8) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v5 v7) v9) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v5 v7) v9) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_1") (xs:=[(@F.builtin_define_own_prop_default_0).val,v2.val,(@F.lit27).val,v5.val,v7.val]) r789 marker789))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v5 v7) v9) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_array_3k_l_8 v2 v9 v3 v4 v5 v6 v7 v8) v10) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_array_3k_l_8 v2 v9 v3 v4 v5 v6 v7 v8) v10) := ⟨origin.1, (.inl ((node (k:="spec_object_define_own_prop_array_3k_l") (xs:=[v2.val,v9.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val]) r805 marker805 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_array_3k_l_8 v2 v9 v3 v4 v5 v6 v7 v8) v10) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 v7 v8 v9 entry result origin _prior => by
    have i3 : (@F.spec_object_define_own_prop_array_3k_l_8 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v4 v5 v6 v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (Site.first (Site.rest (Site.inputs "spec_object_define_own_prop_array_3k_l" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] i3)))).mp (availableSlot ((readNode (k:="spec_object_define_own_prop_array_3k_l") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val]) r805 marker805 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_object_define_own_prop_array_3k_l" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] i3))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 entry _result origin prior => by
    have i3 : (@F.spec_object_define_own_prop_array_3k_l_8 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5 v6 v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.rest (Site.inputs "spec_object_define_own_prop_array_3k_l" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] i3)))).mp (availableSlot ((readNode (k:="spec_object_define_own_prop_array_3k_l") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val]) r805 marker805 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_object_define_own_prop_array_3k_l" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val] i3))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_6 v3 v4 v5 v6 v7 v8) v10) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_6 v3 v4 v5 v6 v7 v8) v10) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop_array_3l") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val]) r806 marker806))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_6 v3 v4 v5 v6 v7 v8) v10) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_ii_6 v2 v3 (F.sym43 v4 (F.sym45)) v5 v6 v7) v8) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_ii_6 v2 v3 (F.sym43 v4 (F.sym45)) v5 v6 v7) v8) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_array_3l_ii") (xs:=[v2.val,v3.val,(@F.sym43 v4 (@F.sym45)).val,v5.val,v6.val,v7.val]) r807 marker807))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_ii_6 v2 v3 (F.sym43 v4 (F.sym45)) v5 v6 v7) v8) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_string_1 (F.value_prim_1 (F.JsNumber_of_int_1 v4))) v8) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_string_1 (F.value_prim_1 (F.JsNumber_of_int_1 v4))) v8) := ⟨origin.1, (.inl (neutral (k:="spec_to_string") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))).val]) r898 marker898))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_string_1 (F.value_prim_1 (F.JsNumber_of_int_1 v4))) v8) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_ii_1_7 v2 v3 v4 v5 v6 v7 v8) v9) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_ii_1_7 v2 v3 v4 v5 v6 v7 v8) v9) := ⟨origin.1, (.inl ((node (k:="spec_object_define_own_prop_array_3l_ii_1") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,v8.val]) r808 marker808 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_ii_1_7 v2 v3 v4 v5 v6 v7 v8) v9) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 entry _result origin prior => by
    have i3 : (@F.spec_object_define_own_prop_array_3l_ii_1_7 v3 v5 v6 v7 v8 v9 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_object_define_own_prop_array_3l_ii_1") (xs:=[v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val]) r808 marker808 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_3l_ii_1" [v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_delete_3 v3 v4 (F.false_0)) v10) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_delete_3 v3 v4 (F.false_0)) v10) := ⟨z3, (.inl (neutral (k:="spec_object_delete") (xs:=[v3.val,v4.val,(@F.false_0).val]) r825 marker825))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_delete_3 v3 v4 (F.false_0)) v10) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_ii_2_7 v3 v5 v6 v7 v8 v9 v10) v11) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_ii_2_7 v3 v5 v6 v7 v8 v9 v10) v11) := ⟨z3, (.inl ((node (k:="spec_object_define_own_prop_array_3l_ii_2") (xs:=[v3.val,v5.val,v6.val,v7.val,v8.val,v9.val,v10.val]) r809 marker809 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_ii_2_7 v3 v5 v6 v7 v8 v9 v10) v11) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.spec_object_define_own_prop_array_3l_ii_2_7 v3 v4 v5 v6 v7 v8 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_object_define_own_prop_array_3l_ii_2") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r809 marker809 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_6 v3 v4 v5 v6 v7 v8) v9) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_6 v3 v4 v5 v6 v7 v8) v9) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop_array_3l") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val]) r806 marker806))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_6 v3 v4 v5 v6 v7 v8) v9) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.spec_object_define_own_prop_array_3l_ii_2_7 v3 v4 v5 v6 v7 v8 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_object_define_own_prop_array_3l_ii_2") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val]) r809 marker809 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_3l_ii_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_iii_1_5 v3 v5 v6 v7 v8) v9) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_iii_1_5 v3 v5 v6 v7 v8) v9) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop_array_3l_iii_1") (xs:=[v3.val,v5.val,v6.val,v7.val,v8.val]) r810 marker810))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_iii_1_5 v3 v5 v6 v7 v8) v9) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 _v3 _v4 v5 v6 v7 v8 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_2_4 v2 v5 v6 v7) v8) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_2_4 v2 v5 v6 v7) v8) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_array_3l_iii_2") (xs:=[v2.val,v5.val,v6.val,v7.val]) r811 marker811))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_2_4 v2 v5 v6 v7) v8) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_3_3 v2 (F.descriptor_with_writable_2 v3 (F.Some_1 (F.false_0))) v5) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_3_3 v2 (F.descriptor_with_writable_2 v3 (F.Some_1 (F.false_0))) v5) v4) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_array_3l_iii_3") (xs:=[v2.val,(@F.descriptor_with_writable_2 v3 (@F.Some_1 .t_bool (@F.false_0))).val,v5.val]) r812 marker812))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_3_3 v2 (F.descriptor_with_writable_2 v3 (F.Some_1 (F.false_0))) v5) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_3_3 v2 v3 v5) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_3_3 v2 v3 v5) v4) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_array_3l_iii_3") (xs:=[v2.val,v3.val,v5.val]) r812 marker812))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_3_3 v2 v3 v5) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v3 (F.false_0)) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v3 (F.false_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_1") (xs:=[(@F.builtin_define_own_prop_default_0).val,v2.val,(@F.lit27).val,v3.val,(@F.false_0).val]) r789 marker789))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v3 (F.false_0)) v4) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_4_3 v2 v6 v4) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_4_3 v2 v6 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_object_define_own_prop_array_3l_iii_4") (xs:=[v2.val,v6.val,v4.val]) r813 marker813 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_4_3 v2 v6 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _v6 v7 entry _result origin prior => by
    have i3 : (@F.spec_object_define_own_prop_array_3l_iii_4_3 v3 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_3l_iii_4" [v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3))))).mp (availableSlot ((readNode (k:="spec_object_define_own_prop_array_3l_iii_4") (xs:=[v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val]) r813 marker813 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_3l_iii_4" [v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3)))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_reject_1 v5) v7) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_reject_1 v5) v7) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop_reject") (xs:=[v5.val]) r823 marker823))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_reject_1 v5) v7) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 _v3 _v4 _v5 v6 _v7 v8 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_array_3m_n_2 v2 v6) v8) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_array_3m_n_2 v2 v6) v8) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_array_3m_n") (xs:=[v2.val,v6.val]) r814 marker814))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_array_3m_n_2 v2 v6) v8) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) (F.descriptor_intro_6 (F.None_0) (F.Some_1 (F.false_0)) (F.None_0) (F.None_0) (F.None_0) (F.None_0)) (F.false_0)) v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) (F.descriptor_intro_6 (F.None_0) (F.Some_1 (F.false_0)) (F.None_0) (F.None_0) (F.None_0) (F.None_0)) (F.false_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_1") (xs:=[(@F.builtin_define_own_prop_default_0).val,v2.val,(@F.lit27).val,(@F.descriptor_intro_6 (@F.None_0 .t_value) (@F.Some_1 .t_bool (@F.false_0)) (@F.None_0 .t_value) (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.None_0 .t_bool)).val,(@F.false_0).val]) r789 marker789))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) (F.descriptor_intro_6 (F.None_0) (F.Some_1 (F.false_0)) (F.None_0) (F.None_0) (F.None_0) (F.None_0)) (F.false_0)) v3) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 _v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_to_object") (xs:=[v2.val]) r894 marker894))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_prim_value_get_1_3 v2 v3 v4) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_prim_value_get_1_3 v2 v3 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_prim_value_get_1") (xs:=[v2.val,v3.val,v4.val]) r852 marker852 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_prim_value_get_1_3 v2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  step

theorem transferFamily17 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family17 cfg g xs) : Transfer base g xs :=
  Execution.Family17.rec (motive := fun g xs _ => Transfer base g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_prim_value_get_1_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_prim_value_get_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val] i3))))).mp (availableSlot ((readNode (k:="spec_prim_value_get_1") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val]) r852 marker852 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_prim_value_get_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val] i3)))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_get_1_4 (F.builtin_get_default_0) v3 v5 v4) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_get_1_4 (F.builtin_get_default_0) v3 v5 v4) v6) := ⟨z3, (.inl (neutral (k:="spec_object_get_1") (xs:=[(@F.builtin_get_default_0).val,v3.val,v5.val,v4.val]) r829 marker829))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_get_1_4 (F.builtin_get_default_0) v3 v5 v4) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 _v2 _v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_ref_0)) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_ref_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_ref_0).val]) r718 marker718))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_ref_0)) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_ref_0)) v4) := firstChild prior
    have h3 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_ref_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_ref_0).val]) r718 marker718))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_ref_0)) v4) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v1 v2 (F.spec_object_put_4 (F.prealloc_global_0) (F.ref_name_1 v3) v4 (F.throw_false_0)) v0) := firstChild prior
    have h3 : Entry base (.expr v1 v2 (F.spec_object_put_4 (F.prealloc_global_0) (F.ref_name_1 v3) v4 (F.throw_false_0)) v0) := ⟨origin.1, (.inl (neutral (k:="spec_object_put") (xs:=[(show E .t_object_loc from (@F.prealloc_global_0)).val,(@F.ref_name_1 v3).val,v4.val,(@F.throw_false_0).val]) r844 marker844))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_object_put_4 (F.prealloc_global_0) (F.ref_name_1 v3) v4 (F.throw_false_0)) v0) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _g2 _g3 _entry _result origin prior => by
    have p4 : Post base (.expr v1 v2 (F.spec_prim_value_put_4 v0 (F.ref_name_1 v3) v4 (F.ref_strict_1 v3)) v5) := firstChild prior
    have h4 : Entry base (.expr v1 v2 (F.spec_prim_value_put_4 v0 (F.ref_name_1 v3) v4 (F.ref_strict_1 v3)) v5) := ⟨origin.1, (.inl (neutral (k:="spec_prim_value_put") (xs:=[v0.val,(@F.ref_name_1 v3).val,v4.val,(@F.ref_strict_1 v3).val]) r853 marker853))⟩
    have d4 : Return base (.expr v1 v2 (F.spec_prim_value_put_4 v0 (F.ref_name_1 v3) v4 (F.ref_strict_1 v3)) v5) := p4.2.2 h4
    exact ⟨d4, oneMore h4⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _g2 _g3 _entry _result origin prior => by
    have p4 : Post base (.expr v1 v2 (F.spec_object_put_4 v0 (F.ref_name_1 v3) v4 (F.ref_strict_1 v3)) v5) := firstChild prior
    have h4 : Entry base (.expr v1 v2 (F.spec_object_put_4 v0 (F.ref_name_1 v3) v4 (F.ref_strict_1 v3)) v5) := ⟨origin.1, (.inl (neutral (k:="spec_object_put") (xs:=[v0.val,(@F.ref_name_1 v3).val,v4.val,(@F.ref_strict_1 v3).val]) r844 marker844))⟩
    have d4 : Return base (.expr v1 v2 (F.spec_object_put_4 v0 (F.ref_name_1 v3) v4 (F.ref_strict_1 v3)) v5) := p4.2.2 h4
    exact ⟨d4, oneMore h4⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v1 v2 (F.spec_env_record_set_mutable_binding_4 v0 (F.ref_name_1 v3) v4 (F.ref_strict_1 v3)) v5) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_env_record_set_mutable_binding_4 v0 (F.ref_name_1 v3) v4 (F.ref_strict_1 v3)) v5) := ⟨origin.1, (.inl (neutral (k:="spec_env_record_set_mutable_binding") (xs:=[v0.val,(@F.ref_name_1 v3).val,v4.val,(@F.ref_strict_1 v3).val]) r711 marker711))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_env_record_set_mutable_binding_4 v0 (F.ref_name_1 v3) v4 (F.ref_strict_1 v3)) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_object_1 v2) v6) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_object_1 v2) v6) := ⟨origin.1, (.inl (neutral (k:="spec_to_object") (xs:=[(@F.value_prim_1 v2).val]) r894 marker894))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_object_1 v2) v6) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_prim_value_put_1_5 v2 v3 v4 v5 v6) v7) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_prim_value_put_1_5 v2 v3 v4 v5 v6) v7) := ⟨origin.1, (.inl ((node (k:="spec_prim_value_put_1") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r854 marker854 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_prim_value_put_1_5 v2 v3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry _result origin prior => by
    have i3 : (@F.spec_prim_value_put_1_5 v3 v4 v5 v6 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_prim_value_put_1" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7)))).val] i3))))))).mp (availableSlot ((readNode (k:="spec_prim_value_put_1") (xs:=[v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7)))).val]) r854 marker854 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_prim_value_put_1" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v7)))).val] i3)))))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_put_1_6 (F.builtin_put_default_0) v3 v7 v4 v5 v6) v8) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_put_1_6 (F.builtin_put_default_0) v3 v7 v4 v5 v6) v8) := ⟨z3, (.inl (neutral (k:="spec_object_put_1") (xs:=[(@F.builtin_put_default_0).val,(@F.value_prim_1 v3).val,v7.val,v4.val,v5.val,v6.val]) r845 marker845))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_put_1_6 (F.builtin_put_default_0) v3 v7 v4 v5 v6) v8) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_env_record_has_binding_1_3 v2 v3 v5) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_env_record_has_binding_1_3 v2 v3 v5) v4) := ⟨origin.1, (.inl (neutral (k:="spec_env_record_has_binding_1") (xs:=[v2.val,v3.val,v5.val]) r707 marker707))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_env_record_has_binding_1_3 v2 v3 v5) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 _v4 v5 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 _v2 v3 v4 _v5 v6 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_has_prop_2 v4 v3) v6) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_has_prop_2 v4 v3) v6) := ⟨origin.1, (.inl (neutral (k:="spec_object_has_prop") (xs:=[v4.val,v3.val]) r841 marker841))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_has_prop_2 v4 v3) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 _v4 v5 v6 v7 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v0 v1 (F.spec_env_record_create_mutable_binding_1_4 v2 v3 v5 v7) v6) := firstChild prior
    have h3 : Entry base (.expr v0 v1 (F.spec_env_record_create_mutable_binding_1_4 v2 v3 v5 v7) v6) := ⟨origin.1, (.inl (neutral (k:="spec_env_record_create_mutable_binding_1") (xs:=[v2.val,v3.val,v5.val,v7.val]) r696 marker696))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_env_record_create_mutable_binding_1_4 v2 v3 v5 v7) v6) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 _g1 g2 entry result origin _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_env_record_create_mutable_binding_1_4 v2 v3 v4 (@F.env_record_decl_1 v5)).val.ok = true := entry.2.2
    have z3 : Retains base v6.val := move g2 (declarationWrite v0 v2 v3 (@F.mutability_of_bool_1 v4) (@F.value_prim_1 (@F.undef_0)) (Stored.safeDeclare v0 v2 v3 (@F.mutability_of_bool_1 v4) (@F.value_prim_1 (@F.undef_0)) i1 (Witness.total v2 rfl) (first (rest (inputs "spec_env_record_create_mutable_binding_1" [v2.val,v3.val,v4.val,(@F.env_record_decl_1 v5).val] i3))) (@total_mutability_of_bool_1 v4 (first (rest (rest (inputs "spec_env_record_create_mutable_binding_1" [v2.val,v3.val,v4.val,(@F.env_record_decl_1 v5).val] i3))))).2 (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2 origin.1)
    exact ⟨((Reach.outVoid v6 result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _v7 v8 _entry _result origin prior => by
    have p1 : Post base (.expr v1 v2 (F.spec_object_has_prop_2 v6 v4) v0) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_has_prop_2 v6 v4) v0) := ⟨origin.1, (.inl (neutral (k:="spec_object_has_prop") (xs:=[v6.val,v4.val]) r841 marker841))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_has_prop_2 v6 v4) v0) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_env_record_create_mutable_binding_2_5 v3 v4 v5 v6 v0) v8) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_env_record_create_mutable_binding_2_5 v3 v4 v5 v6 v0) v8) := ⟨origin.1, (.inl ((node (k:="spec_env_record_create_mutable_binding_2") (xs:=[v3.val,v4.val,v5.val,v6.val,v0.val]) r697 marker697 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_env_record_create_mutable_binding_2_5 v3 v4 v5 v6 v0) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 entry _result origin prior => by
    have i3 : (@F.spec_env_record_create_mutable_binding_2_5 v3 v4 v5 v6 (@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v7.val := (Reach.outState v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_env_record_create_mutable_binding_2" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))).mp (availableSlot ((readNode (k:="spec_env_record_create_mutable_binding_2") (xs:=[v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val]) r697 marker697 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_env_record_create_mutable_binding_2" [v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))
    have p2 : Post base (.expr v7 v2 (F.spec_object_define_own_prop_4 v6 v4 v0 (F.throw_true_0)) v8) := firstChild prior
    have h2 : Entry base (.expr v7 v2 (F.spec_object_define_own_prop_4 v6 v4 v0 (F.throw_true_0)) v8) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v6.val,v4.val,(@F.descriptor_of_attributes_1 v0).val,(@F.throw_true_0).val]) r788 marker788))⟩
    have d2 : Return base (.expr v7 v2 (F.spec_object_define_own_prop_4 v6 v4 v0 (F.throw_true_0)) v8) := p2.2.2 h2
    have p3 : Post base (.expr v7 v2 (F.spec_env_record_create_mutable_binding_3_1 v8) v9) := later prior
    have h3 : Entry base (.expr v7 v2 (F.spec_env_record_create_mutable_binding_3_1 v8) v9) := ⟨z3, (.inl ((node (k:="spec_env_record_create_mutable_binding_3") (xs:=[v8.val]) r698 marker698 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v7 v2 (F.spec_env_record_create_mutable_binding_3_1 v8) v9) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.spec_env_record_create_mutable_binding_3_1 (@F.out_ter_2 v1 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 v3) (Site.first (Site.inputs "spec_env_record_create_mutable_binding_3" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))).mp (availableSlot ((readNode (k:="spec_env_record_create_mutable_binding_3") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val]) r698 marker698 i3) origin.2).1 (Site.first (Site.inputs "spec_env_record_create_mutable_binding_3" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3)))
    exact ⟨((Reach.outVoid v1 result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_env_record_set_mutable_binding_1_5 v2 v3 v4 v5 v7) v6) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_env_record_set_mutable_binding_1_5 v2 v3 v4 v5 v7) v6) := ⟨origin.1, (.inl (neutral (k:="spec_env_record_set_mutable_binding_1") (xs:=[v2.val,v3.val,v4.val,v5.val,v7.val]) r712 marker712))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_env_record_set_mutable_binding_1_5 v2 v3 v4 v5 v7) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _v7 _v8 v9 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v2 v3 (F.spec_returns_1 (F.out_void_1 (F.env_record_write_decl_env_5 v2 v4 v5 v1 v6))) v9) := firstChild prior
    have h3 : Entry base (.expr v2 v3 (F.spec_returns_1 (F.out_void_1 (F.env_record_write_decl_env_5 v2 v4 v5 v1 v6))) v9) := ⟨origin.1, (.inl ((node (k:="spec_returns") (xs:=[(@F.out_void_1 (@F.env_record_write_decl_env_5 v2 v4 v5 v1 v6)).val]) r856 marker856 p3.1.2.2).mpr ⟨fun _ => ((Reach.outVoid (@F.env_record_write_decl_env_5 v2 v4 v5 v1 v6) (Site.first (Site.inputs "spec_returns" [(@F.out_void_1 (@F.env_record_write_decl_env_5 v2 v4 v5 v1 v6)).val] p3.1.2.2))).mpr (declarationWrite v2 v4 v5 v1 v6 (Site.first (Site.inputs "out_void" [(@F.env_record_write_decl_env_5 v2 v4 v5 v1 v6).val] (Site.first (Site.inputs "spec_returns" [(@F.out_void_1 (@F.env_record_write_decl_env_5 v2 v4 v5 v1 v6)).val] p3.1.2.2)))) origin.1)), trivial⟩))⟩
    have d3 : Return base (.expr v2 v3 (F.spec_returns_1 (F.out_void_1 (F.env_record_write_decl_env_5 v2 v4 v5 v1 v6))) v9) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun _v0 _v1 v2 v3 _v4 _v5 _v6 v7 _v8 v9 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v2 v3 (F.spec_error_or_void_2 v7 (F.native_error_type_0)) v9) := firstChild prior
    have h3 : Entry base (.expr v2 v3 (F.spec_error_or_void_2 v7 (F.native_error_type_0)) v9) := ⟨origin.1, (.inl (neutral (k:="spec_error_or_void") (xs:=[v7.val,(@F.native_error_type_0).val]) r721 marker721))⟩
    have d3 : Return base (.expr v2 v3 (F.spec_error_or_void_2 v7 (F.native_error_type_0)) v9) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 _v7 v8 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_put_4 v6 v3 v4 v5) v8) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_put_4 v6 v3 v4 v5) v8) := ⟨origin.1, (.inl (neutral (k:="spec_object_put") (xs:=[v6.val,v3.val,v4.val,v5.val]) r844 marker844))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_put_4 v6 v3 v4 v5) v8) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v1 v2 (F.spec_env_record_get_binding_value_1_4 v3 v4 v5 v0) v6) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_env_record_get_binding_value_1_4 v3 v4 v5 v0) v6) := ⟨origin.1, (.inl (neutral (k:="spec_env_record_get_binding_value_1") (xs:=[v3.val,v4.val,v5.val,v0.val]) r704 marker704))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_env_record_get_binding_value_1_4 v3 v4 v5 v0) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun _v0 _v1 v2 v3 _v4 _v5 v6 _v7 v8 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v2 v3 (F.spec_error_or_cst_3 v6 (F.native_error_ref_0) (F.undef_0)) v8) := firstChild prior
    have h3 : Entry base (.expr v2 v3 (F.spec_error_or_cst_3 v6 (F.native_error_ref_0) (F.undef_0)) v8) := ⟨origin.1, (.inl (neutral (k:="spec_error_or_cst") (xs:=[v6.val,(@F.native_error_ref_0).val,(@F.value_prim_1 (@F.undef_0)).val]) r720 marker720))⟩
    have d3 : Return base (.expr v2 v3 (F.spec_error_or_cst_3 v6 (F.native_error_ref_0) (F.undef_0)) v8) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun _v0 v1 v2 v3 _v4 _v5 _v6 _v7 v8 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v2 v3 (F.spec_returns_1 (F.out_ter_2 v2 v1)) v8) := firstChild prior
    have h3 : Entry base (.expr v2 v3 (F.spec_returns_1 (F.out_ter_2 v2 v1)) v8) := ⟨origin.1, (.inl ((node (k:="spec_returns") (xs:=[(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 v1))).val]) r856 marker856 p3.1.2.2).mpr ⟨fun _ => ((Reach.outState v2 (@F.res_normal_1 (@F.resvalue_value_1 v1)) (Site.first (Site.inputs "spec_returns" [(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 v1))).val] p3.1.2.2))).mpr origin.1), trivial⟩))⟩
    have d3 : Return base (.expr v2 v3 (F.spec_returns_1 (F.out_ter_2 v2 v1)) v8) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  step

end JsProof.JSCert.Typed.Reach
