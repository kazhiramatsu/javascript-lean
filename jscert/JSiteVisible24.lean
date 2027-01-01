import JSiteVisible

namespace JsProof.JSCert.Typed.Total.Site.Visible
open Concrete Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily24 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family24 cfg g xs) : Transfer g xs :=
  Execution.Family24.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 _v2 v3 _g1 _g2 _scope entry _prior => by
    have i3 : (@F.spec_call_global_eval_3_1 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) (first (inputs "out_ter" [v1.val,v3.val] (first (inputs "spec_call_global_eval_3" [(@F.out_ter_2 v1 v3).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2).2, noneReady⟩)
  (fun _v0 v1 _v2 v3 _g1 _scope entry _prior => by
    have i3 : (@F.spec_call_global_eval_3_1 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_throw_1 (@F.res_value_1 v3)) (first (inputs "out_ter" [v1.val,v3.val] (first (inputs "spec_call_global_eval_3" [(@F.out_ter_2 v1 v3).val] i3)))) (@total_res_throw_1 (@F.res_value_1 v3) (by exact (@total_res_value_1 v3 (first (rest (inputs "out_ter" [v1.val,v3.val] (first (inputs "spec_call_global_eval_3" [(@F.out_ter_2 v1 v3).val] i3))))) (by rw [widthRes v3 (Stored.resFits v3 (first (rest (inputs "out_ter" [v1.val,v3.val] (first (inputs "spec_call_global_eval_3" [(@F.out_ter_2 v1 v3).val] i3))))))]; decide)).2)).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _v5 v6 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_to_number_1 v2) v4) := ⟨i1, i2, (@total_spec_to_number_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v1 (F.spec_call_global_is_nan_1_1 v4) v3) := ⟨i1, i2, (@total_spec_call_global_is_nan_1_1 v4 d2).2⟩
    have d3 : v3.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun v0 _v1 _v2 v3 v4 g1 _scope entry _prior => by
    have i3 : (@F.spec_call_global_is_nan_1_1 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) (first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))).val] (first (inputs "spec_call_global_is_nan_1" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)) (@total_value_prim_1 (@F.prim_bool_1 v3) (@total_prim_bool_1 v3 (transfer g1 (alternatives (v4 = (F.JsNumber_nan_0)) (@F.true_0) (@F.false_0) (@total_true_0).2 (@total_false_0).2))).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _v5 v6 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_to_number_1 v2) v4) := ⟨i1, i2, (@total_spec_to_number_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v1 (F.spec_call_global_is_finite_1_1 v4) v3) := ⟨i1, i2, (@total_spec_call_global_is_finite_1_1 v4 d2).2⟩
    have d3 : v3.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun v0 _v1 _v2 v3 v4 g1 _scope entry _prior => by
    have i3 : (@F.spec_call_global_is_finite_1_1 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) (first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))).val] (first (inputs "spec_call_global_is_finite_1" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)) (@total_value_prim_1 (@F.prim_bool_1 v3) (@total_prim_bool_1 v3 (transfer g1 (alternatives ((v4 = (F.JsNumber_nan_0)) ∨ ((v4 = (F.JsNumber_infinity_0)) ∨ (v4 = (F.JsNumber_neg_infinity_0)))) (@F.false_0) (@F.true_0) (@total_false_0).2 (@total_true_0).2))).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 _v2 v3 v4 v5 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_call_1_2 v4 v3) v5) := ⟨i1, i2, (@total_spec_call_object_call_1_2 v4 v3 (first (inputs "::" [v4.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] (positive g1)))))) (first (inputs "arguments_from" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] (positive g1)))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_call_1_2 v2 v4).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) v4) v3) := ⟨i1, i2, (@total_spec_construct_prealloc_2 (@F.prealloc_object_0) v4 (@total_prealloc_object_0).2 (first (rest (inputs "spec_call_object_call_1" [v2.val,v4.val] i3)))).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_call_1_2 v2 v4).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_to_object_1 v2) v3) := ⟨i1, i2, (@total_spec_to_object_1 v2 (first (inputs "spec_call_object_call_1" [v2.val,v4.val] i3))).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_new_1_1 v3) v4) := ⟨i1, i2, (@total_spec_call_object_new_1_1 v3 (first (inputs "::" [v3.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_call_object_new_1_1 v2).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v2)) i1 (@total_res_normal_1 (@F.resvalue_value_1 v2) (@total_resvalue_value_1 v2 (first (inputs "spec_call_object_new_1" [v2.val] i3))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 _v3 v4 _g1 _g2 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_new_1_1 v2).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨i1, i2, (@total_spec_to_object_1 v2 (first (inputs "spec_call_object_new_1" [v2.val] i3))).2⟩
    have d3 : v4.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 _v1 _v2 v3 v4 v5 _g1 g2 g3 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) (first (rest (inputs "," [v4.val,v5.val] (transfer g3 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v3 i1 (transfer g2 (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0))) (@F.lit12) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0)) (@total_prealloc_object_proto_0).2).2 (@total_lit12).2).2) w_0_0 w_0_1 w_0_2 w_0_3).2))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)) (@total_resvalue_value_1 (@F.value_object_1 v4) (@total_value_object_1 v4 (Witness.total v4 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 _v3 v4 v5 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_get_proto_of_1_1 v2) v5) := ⟨i1, i2, (@total_spec_call_object_get_proto_of_1_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v4.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 v3 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h1 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d1 : v3.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 v2 v3 g1 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "object_proto" [v0.val,v2.val,v3.val] (positive g1))) (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (rest (rest (inputs "object_proto" [v0.val,v2.val,v3.val] (positive g1)))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _v5 v6 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_get_own_prop_descriptor_1_2 v2 v3) v4) := ⟨i1, i2, (@total_spec_call_object_get_own_prop_descriptor_1_2 v2 v3 (first (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (positive g1)))))) (first (inputs "::" [v3.val,(@F.nil_0 .t_value).val] (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (positive g1)))))))))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_get_own_prop_descriptor_1_2 (@F.value_object_1 v2) v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_string_1 v3) v5) := ⟨i1, i2, (@total_spec_to_string_1 v3 (first (rest (inputs "spec_call_object_get_own_prop_descriptor_1" [(@F.value_object_1 v2).val,v3.val] i3)))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_get_own_prop_descriptor_2_2 v2 v5) v4) := ⟨i1, i2, (@total_spec_call_object_get_own_prop_descriptor_2_2 v2 v5 (Witness.total v2 rfl) d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_get_own_prop_descriptor_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_object_get_own_prop_2 v3 v4) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_get_own_prop_descriptor_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_object_get_own_prop_2 v3 v4 (Witness.total v3 rfl) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_get_own_prop_descriptor_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_from_descriptor_1 v6) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_get_own_prop_descriptor_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_from_descriptor_1 v6 d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 v1 v2 v3 _v4 v5 v6 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_create_1_2 v2 v3) v6) := ⟨i1, i2, (@total_spec_call_object_create_1_2 v2 v3 (first (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (positive g1)))))) (first (inputs "::" [v3.val,(@F.nil_0 .t_value).val] (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (positive g1)))))))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 _v3 v4 _gextra1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h3 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d3 : v4.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 v2 v3 v4 v5 _gextra1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_create_1_2 v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v5) := ⟨i1, i2, (@total_spec_construct_prealloc_2 (@F.prealloc_object_0) (@F.nil_0 .t_value) (@total_prealloc_object_0).2 (@total_nil_0 .t_value).2).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_create_2_3 v5 v2 v3) v4) := ⟨i1, i2, (@total_spec_call_object_create_2_3 v5 v2 v3 d1 (first (inputs "spec_call_object_create_1" [v2.val,v3.val] i3)) (first (rest (inputs "spec_call_object_create_1" [v2.val,v3.val] i3)))).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 g2 g3 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_create_2_3 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v7 v8).val.ok = true := entry.2.2
    have h4 : Inputs (.expr v6 v2 (F.spec_call_object_create_3_2 v3 v8) v9) := ⟨(transfer g3 (by exact (@total_object_write_3 v0 v3 v5 (first (inputs "object_binds" [v0.val,v3.val,v4.val] (positive g1))) (Witness.total v3 rfl) (transfer g2 (SiteModel.Rep.clean (prototypeRep v4 v7 (Stored.objectFits v4 (first (rest (rest (inputs "object_binds" [v0.val,v3.val,v4.val] (positive g1)))))) (first (rest (inputs "spec_call_object_create_2" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v7.val,v8.val] i3)))))) (by rw [widthState v0 (Stored.stateFits v0 (first (inputs "object_binds" [v0.val,v3.val,v4.val] (positive g1))))]; decide)).2)), i2, (@total_spec_call_object_create_3_2 v3 v8 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_call_object_create_2" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v7.val,v8.val] i3))))).2⟩
    have d4 : v9.val.ok = true := head prior h4
    exact ⟨d4, oneReady h4⟩)
  step

theorem transferFamily25 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family25 cfg g xs) : Transfer g xs :=
  Execution.Family25.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_create_3_2 v2 v3).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_define_props_1_2 v2 v3) v4) := ⟨i1, i2, (@total_spec_call_object_define_props_1_2 (@F.value_object_1 v2) v3 (@total_value_object_1 v2 (Witness.total v2 rfl)).2 (first (rest (inputs "spec_call_object_create_3" [v2.val,v3.val] i3)))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) (@total_resvalue_value_1 (@F.value_object_1 v2) (@total_value_object_1 v2 (Witness.total v2 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _v6 v7 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_define_prop_1_3 v2 v3 v4) v5) := ⟨i1, i2, (@total_spec_call_object_define_prop_1_3 v2 v3 v4 (first (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))).val] (first (rest (inputs "arguments_from" [v7.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))).val] (positive g1)))))) (first (inputs "::" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))).val] (first (rest (inputs "arguments_from" [v7.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))).val] (positive g1))))))))) (first (inputs "::" [v4.val,(@F.nil_0 .t_value).val] (first (rest (inputs "::" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))).val] (first (rest (inputs "arguments_from" [v7.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))).val] (positive g1))))))))))))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 _v3 _v4 v5 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v5) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_prop_1_3 (@F.value_object_1 v2) v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_string_1 v3) v5) := ⟨i1, i2, (@total_spec_to_string_1 v3 (first (rest (inputs "spec_call_object_define_prop_1" [(@F.value_object_1 v2).val,v3.val,v4.val] i3)))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_define_prop_2_3 v2 v5 v4) v6) := ⟨i1, i2, (@total_spec_call_object_define_prop_2_3 v2 v5 v4 (Witness.total v2 rfl) d1 (first (rest (rest (inputs "spec_call_object_define_prop_1" [(@F.value_object_1 v2).val,v3.val,v4.val] i3))))).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_prop_2_3 v3 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) v5).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v2 (F.spec_to_descriptor_1 v5) v7) := ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_define_prop_2" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val] i3))))), i2, (@total_spec_to_descriptor_1 v5 (first (rest (rest (inputs "spec_call_object_define_prop_2" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val] i3))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v2 (F.spec_call_object_define_prop_3_3 v3 v4 v7) v6) := ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_define_prop_2" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val] i3))))), i2, (@total_spec_call_object_define_prop_3_3 v3 v4 v7 (Witness.total v3 rfl) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_define_prop_2" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val] i3)))))))))))))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_prop_3_3 v3 v4 (@F.ret_2 .t_descriptor v0 v5)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v2 (F.spec_object_define_own_prop_4 v3 v4 v5 (F.throw_true_0)) v6) := ⟨(first (inputs "ret" [v0.val,v5.val] (first (rest (rest (inputs "spec_call_object_define_prop_3" [v3.val,v4.val,(@F.ret_2 .t_descriptor v0 v5).val] i3)))))), i2, (@total_spec_object_define_own_prop_4 v3 v4 v5 (@F.throw_true_0) (Witness.total v3 rfl) (first (rest (inputs "spec_call_object_define_prop_3" [v3.val,v4.val,(@F.ret_2 .t_descriptor v0 v5).val] i3))) (first (rest (inputs "ret" [v0.val,v5.val] (first (rest (rest (inputs "spec_call_object_define_prop_3" [v3.val,v4.val,(@F.ret_2 .t_descriptor v0 v5).val] i3))))))) (@total_throw_true_0).2).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v2 (F.spec_call_object_define_prop_4_2 v3 v6) v7) := ⟨(first (inputs "ret" [v0.val,v5.val] (first (rest (rest (inputs "spec_call_object_define_prop_3" [v3.val,v4.val,(@F.ret_2 .t_descriptor v0 v5).val] i3)))))), i2, (@total_spec_call_object_define_prop_4_2 v3 v6 (Witness.total v3 rfl) d1).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 _v2 v3 v4 _scope entry _prior => by
    have i3 : (@F.spec_call_object_define_prop_4_2 v3 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val] (first (rest (inputs "spec_call_object_define_prop_4" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _v5 v6 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_define_props_1_2 v2 v3) v4) := ⟨i1, i2, (@total_spec_call_object_define_props_1_2 v2 v3 (first (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (positive g1)))))) (first (inputs "::" [v3.val,(@F.nil_0 .t_value).val] (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (positive g1)))))))))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_props_1_2 (@F.value_object_1 v2) v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_object_1 v3) v5) := ⟨i1, i2, (@total_spec_to_object_1 v3 (first (rest (inputs "spec_call_object_define_props_1" [(@F.value_object_1 v2).val,v3.val] i3)))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_define_props_2_2 v5 v2) v4) := ⟨i1, i2, (@total_spec_call_object_define_props_2_2 v5 v2 d1 (Witness.total v2 rfl)).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v1 v2 (F.spec_call_object_define_props_3_4 v3 v4 v5 (F.nil_0)) v6) := ⟨(first (inputs "object_properties_enumerable_keys_as_list" [v1.val,v4.val,v5.val] (positive g1))), i2, (@total_spec_call_object_define_props_3_4 v3 v4 v5 (@F.nil_0 (.pair .t_string .t_descriptor)) (Witness.total v3 rfl) (Witness.total v4 rfl) (first (rest (rest (inputs "object_properties_enumerable_keys_as_list" [v1.val,v4.val,v5.val] (positive g1))))) (@total_nil_0 (.pair .t_string .t_descriptor)).2).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_props_3_4 v2 v3 (@F.nil_0 .t_string) v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_call_object_define_props_6_2 v2 v4) v5) := ⟨i1, i2, (@total_spec_call_object_define_props_6_2 v2 v4 (Witness.total v2 rfl) (first (rest (rest (rest (inputs "spec_call_object_define_props_3" [v2.val,v3.val,(@F.nil_0 .t_string).val,v4.val] i3)))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_props_3_4 v2 v3 (@F.sym47 .t_string v4 v5) v6).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_get_2 v3 v4) v8) := ⟨i1, i2, (@total_spec_object_get_2 v3 v4 (Witness.total v3 rfl) (first (inputs "::" [v4.val,v5.val] (first (rest (rest (inputs "spec_call_object_define_props_3" [v2.val,v3.val,(@F.sym47 .t_string v4 v5).val,v6.val] i3))))))).2⟩
    have d1 : v8.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_define_props_4_6 v8 v2 v3 v4 v5 v6) v7) := ⟨i1, i2, (@total_spec_call_object_define_props_4_6 v8 v2 v3 v4 v5 v6 d1 (Witness.total v2 rfl) (Witness.total v3 rfl) (first (inputs "::" [v4.val,v5.val] (first (rest (rest (inputs "spec_call_object_define_props_3" [v2.val,v3.val,(@F.sym47 .t_string v4 v5).val,v6.val] i3)))))) (first (rest (inputs "::" [v4.val,v5.val] (first (rest (rest (inputs "spec_call_object_define_props_3" [v2.val,v3.val,(@F.sym47 .t_string v4 v5).val,v6.val] i3))))))) (first (rest (rest (rest (inputs "spec_call_object_define_props_3" [v2.val,v3.val,(@F.sym47 .t_string v4 v5).val,v6.val] i3)))))).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v8 v9 v10 v11 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_props_4_6 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))) v4 v5 v8 v9 v10).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_to_descriptor_1 v3) v11) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] i3)))), i2, (@total_spec_to_descriptor_1 v3 (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] i3)))))))))).2⟩
    have d1 : v11.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_call_object_define_props_5_6 v4 v5 v8 v9 v10 v11) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] i3)))), i2, (@total_spec_call_object_define_props_5_6 v4 v5 v8 v9 v10 v11 (Witness.total v4 rfl) (Witness.total v5 rfl) (first (rest (rest (rest (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] i3))))))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_props_5_6 v4 v5 v7 v8 v9 (@F.ret_2 .t_descriptor v0 v3)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v2 (F.spec_call_object_define_props_3_4 v4 v5 v8 (F.sym38 v9 (F.sym42 v7 v3))) v6) := ⟨(first (inputs "ret" [v0.val,v3.val] (first (rest (rest (rest (rest (rest (inputs "spec_call_object_define_props_5" [v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val] i3))))))))), i2, (@total_spec_call_object_define_props_3_4 v4 v5 v8 (@F.sym38 (.pair .t_string .t_descriptor) v9 (@F.sym42 .t_string .t_descriptor v7 v3)) (Witness.total v4 rfl) (Witness.total v5 rfl) (first (rest (rest (rest (inputs "spec_call_object_define_props_5" [v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val] i3))))) (@total_sym38 (.pair .t_string .t_descriptor) v9 (@F.sym42 .t_string .t_descriptor v7 v3) (first (rest (rest (rest (rest (inputs "spec_call_object_define_props_5" [v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val] i3)))))) (@total_sym42 .t_string .t_descriptor v7 v3 (first (rest (rest (inputs "spec_call_object_define_props_5" [v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val] i3)))) (first (rest (inputs "ret" [v0.val,v3.val] (first (rest (rest (rest (rest (rest (inputs "spec_call_object_define_props_5" [v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val] i3))))))))))).2).2).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_props_6_2 v2 (@F.sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_4 v2 v3 v4 (F.throw_true_0)) v6) := ⟨i1, i2, (@total_spec_object_define_own_prop_4 v2 v3 v4 (@F.throw_true_0) (Witness.total v2 rfl) (first (inputs "," [v3.val,v4.val] (first (inputs "::" [(@F.sym42 .t_string .t_descriptor v3 v4).val,v5.val] (first (rest (inputs "spec_call_object_define_props_6" [v2.val,(@F.sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5).val] i3))))))) (first (rest (inputs "," [v3.val,v4.val] (first (inputs "::" [(@F.sym42 .t_string .t_descriptor v3 v4).val,v5.val] (first (rest (inputs "spec_call_object_define_props_6" [v2.val,(@F.sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5).val] i3)))))))) (@total_throw_true_0).2).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_define_props_7_3 v6 v2 v5) v7) := ⟨i1, i2, (@total_spec_call_object_define_props_7_3 v6 v2 v5 d1 (Witness.total v2 rfl) (first (rest (inputs "::" [(@F.sym42 .t_string .t_descriptor v3 v4).val,v5.val] (first (rest (inputs "spec_call_object_define_props_6" [v2.val,(@F.sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5).val] i3))))))).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_props_7_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))) v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_call_object_define_props_6_2 v3 v4) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] (first (inputs "spec_call_object_define_props_7" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v3.val,v4.val] i3)))), i2, (@total_spec_call_object_define_props_6_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_call_object_define_props_7" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v3.val,v4.val] i3))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) (@total_resvalue_value_1 (@F.value_object_1 v2) (@total_value_object_1 v2 (Witness.total v2 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 _v4 v5 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_seal_1_1 v2) v3) := ⟨i1, i2, (@total_spec_call_object_seal_1_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 v3 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_seal_2_2 v2 v3) v4) := ⟨(first (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1))), i2, (@total_spec_call_object_seal_2_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1)))))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_seal_2_2 v2 (@F.sym47 .t_string v4 v3)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := ⟨i1, i2, (@total_spec_object_get_own_prop_2 v2 v4 (Witness.total v2 rfl) (first (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_seal_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3)))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_seal_3_4 v2 v4 v3 v6) v5) := ⟨i1, i2, (@total_spec_call_object_seal_3_4 v2 v4 v3 v6 (Witness.total v2 rfl) (first (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_seal_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3))))) (first (rest (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_seal_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3)))))) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_seal_3_4 v3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v6))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 v5 (F.descriptor_of_attributes_1 v7) (F.throw_true_0)) v8) := ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3))))))), i2, (@total_spec_object_define_own_prop_4 v3 v5 (@F.descriptor_of_attributes_1 v7) (@F.throw_true_0) (Witness.total v3 rfl) (first (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3))) (SiteModel.Rep.clean (description v7 (Stored.attrFits v7 (transfer g1 (alternatives (holds (F.attributes_configurable_1 v6)) (@F.attributes_with_configurable_2 v6 (@F.false_0)) v6 (by obtain ⟨w_0_0, w_0_1⟩ := shapeAttr v6 (Stored.attrFits v6 (first (inputs "full_descriptor_some" [v6.val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3))))))))))); exact (@total_attributes_with_configurable_2 v6 (@F.false_0) (first (inputs "full_descriptor_some" [v6.val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3)))))))))) (@total_false_0).2 w_0_0 w_0_1).2) (first (inputs "full_descriptor_some" [v6.val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3))))))))))))))) (@total_throw_true_0).2).2⟩
    have d2 : v8.val.ok = true := head prior h2
    have h3 : Inputs (.expr v1 v2 (F.spec_call_object_seal_4_3 v3 v4 v8) v9) := ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3))))))), i2, (@total_spec_call_object_seal_4_3 v3 v4 v8 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3)))) d2).2⟩
    have d3 : v9.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  step

theorem transferFamily26 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family26 cfg g xs) : Transfer g xs :=
  Execution.Family26.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_seal_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_call_object_seal_2_2 v3 v4) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] (first (rest (rest (inputs "spec_call_object_seal_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] i3)))))), i2, (@total_spec_call_object_seal_2_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "spec_call_object_seal_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] i3)))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 _v2 v3 g1 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (rest (rest (rest (inputs "object_heap_set_extensible" [(@F.false_0).val,v0.val,v3.val,v1.val] (positive g1)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 _v4 v5 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_freeze_1_1 v2) v3) := ⟨i1, i2, (@total_spec_call_object_freeze_1_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 v3 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_freeze_2_2 v2 v3) v4) := ⟨(first (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1))), i2, (@total_spec_call_object_freeze_2_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1)))))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_freeze_2_2 v2 (@F.sym47 .t_string v4 v3)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := ⟨i1, i2, (@total_spec_object_get_own_prop_2 v2 v4 (Witness.total v2 rfl) (first (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_freeze_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3)))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_freeze_3_4 v2 v4 v3 v6) v5) := ⟨i1, i2, (@total_spec_call_object_freeze_3_4 v2 v4 v3 v6 (Witness.total v2 rfl) (first (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_freeze_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3))))) (first (rest (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_freeze_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3)))))) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_freeze_3_4 v6 v7 v5 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_call_object_freeze_4_4 v6 v7 v5 v4) v8) := ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (rest (inputs "spec_call_object_freeze_3" [v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3))))))), i2, (@total_spec_call_object_freeze_4_4 v6 v7 v5 (@F.full_descriptor_some_1 v4) (Witness.total v6 rfl) (first (rest (inputs "spec_call_object_freeze_3" [v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3))) (first (rest (rest (inputs "spec_call_object_freeze_3" [v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))) (@total_full_descriptor_some_1 v4 (freezeFields v3 v4 (first (inputs "full_descriptor_some" [v3.val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (rest (inputs "spec_call_object_freeze_3" [v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))))))) g1)).2).2⟩
    have d2 : v8.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_freeze_4_4 v5 v6 v4 (@F.full_descriptor_some_1 v2)).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_4 v5 v6 (F.descriptor_of_attributes_1 v3) (F.throw_true_0)) v7) := ⟨i1, i2, (@total_spec_object_define_own_prop_4 v5 v6 (@F.descriptor_of_attributes_1 v3) (@F.throw_true_0) (Witness.total v5 rfl) (first (rest (inputs "spec_call_object_freeze_4" [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] i3))) (SiteModel.Rep.clean (description v3 (Stored.attrFits v3 (transfer g1 (alternatives (holds (F.attributes_configurable_1 v2)) (@F.attributes_with_configurable_2 v2 (@F.false_0)) v2 (by obtain ⟨w_0_0, w_0_1⟩ := shapeAttr v2 (Stored.attrFits v2 (first (inputs "full_descriptor_some" [v2.val] (first (rest (rest (rest (inputs "spec_call_object_freeze_4" [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] i3)))))))); exact (@total_attributes_with_configurable_2 v2 (@F.false_0) (first (inputs "full_descriptor_some" [v2.val] (first (rest (rest (rest (inputs "spec_call_object_freeze_4" [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] i3))))))) (@total_false_0).2 w_0_0 w_0_1).2) (first (inputs "full_descriptor_some" [v2.val] (first (rest (rest (rest (inputs "spec_call_object_freeze_4" [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] i3)))))))))))) (@total_throw_true_0).2).2⟩
    have d2 : v7.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v1 (F.spec_call_object_freeze_5_3 v5 v4 v7) v8) := ⟨i1, i2, (@total_spec_call_object_freeze_5_3 v5 v4 v7 (Witness.total v5 rfl) (first (rest (rest (inputs "spec_call_object_freeze_4" [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] i3)))) d2).2⟩
    have d3 : v8.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_freeze_5_3 v4 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_call_object_freeze_2_2 v4 v3) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] (first (rest (rest (inputs "spec_call_object_freeze_5" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] i3)))))), i2, (@total_spec_call_object_freeze_2_2 v4 v3 (Witness.total v4 rfl) (first (rest (inputs "spec_call_object_freeze_5" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] i3)))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 _v2 v3 g1 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (rest (rest (rest (inputs "object_heap_set_extensible" [(@F.false_0).val,v0.val,v3.val,v1.val] (positive g1)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 _v4 v5 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_prevent_extensions_1_1 v2) v3) := ⟨i1, i2, (@total_spec_call_object_prevent_extensions_1_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 v3 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 v3 v4 v5 g1 g2 g3 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) (transfer g3 (by exact (@total_object_write_3 v0 v5 v4 (first (inputs "object_binds" [v0.val,v5.val,v3.val] (positive g1))) (Witness.total v5 rfl) (transfer g2 (by exact (@total_object_with_extension_2 v3 (@F.false_0) (first (rest (rest (inputs "object_binds" [v0.val,v5.val,v3.val] (positive g1))))) (@total_false_0).2 (shapeObj v3 (Stored.objectFits v3 (first (rest (rest (inputs "object_binds" [v0.val,v5.val,v3.val] (positive g1)))))))).2)) (by rw [widthState v0 (Stored.stateFits v0 (first (inputs "object_binds" [v0.val,v5.val,v3.val] (positive g1))))]; decide)).2)) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)) (@total_resvalue_value_1 (@F.value_object_1 v5) (@total_value_object_1 v5 (Witness.total v5 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 _v4 v5 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_is_sealed_1_1 v2) v3) := ⟨i1, i2, (@total_spec_call_object_is_sealed_1_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 v3 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_is_sealed_2_2 v2 v3) v4) := ⟨(first (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1))), i2, (@total_spec_call_object_is_sealed_2_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1)))))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_is_sealed_2_2 v2 (@F.sym47 .t_string v4 v3)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := ⟨i1, i2, (@total_spec_object_get_own_prop_2 v2 v4 (Witness.total v2 rfl) (first (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_is_sealed_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3)))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_is_sealed_3_3 v2 v3 v6) v5) := ⟨i1, i2, (@total_spec_call_object_is_sealed_3_3 v2 v3 v6 (Witness.total v2 rfl) (first (rest (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_is_sealed_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3)))))) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 _scope entry _prior => by
    have i3 : (@F.spec_call_object_is_sealed_3_3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (inputs "spec_call_object_is_sealed_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_is_sealed_3_3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_call_object_is_sealed_2_2 v5 v4) v6) := ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (inputs "spec_call_object_is_sealed_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))), i2, (@total_spec_call_object_is_sealed_2_2 v5 v4 (Witness.total v5 rfl) (first (rest (inputs "spec_call_object_is_sealed_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 v3 g1 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))))) (first (inputs "object_extensible" [v0.val,v2.val,v3.val] (positive g1))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))) (@total_value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)) (@total_prim_bool_1 (@F.negb_1 v3) (@total_negb_1 v3 (first (rest (rest (inputs "object_extensible" [v0.val,v2.val,v3.val] (positive g1)))))).2).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 _v4 v5 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_is_frozen_1_1 v2) v3) := ⟨i1, i2, (@total_spec_call_object_is_frozen_1_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 v3 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_is_frozen_2_2 v2 v3) v4) := ⟨(first (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1))), i2, (@total_spec_call_object_is_frozen_2_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1)))))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_is_frozen_2_2 v2 (@F.sym47 .t_string v4 v3)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := ⟨i1, i2, (@total_spec_object_get_own_prop_2 v2 v4 (Witness.total v2 rfl) (first (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_is_frozen_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3)))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_is_frozen_3_3 v2 v3 v6) v5) := ⟨i1, i2, (@total_spec_call_object_is_frozen_3_3 v2 v3 v6 (Witness.total v2 rfl) (first (rest (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_is_frozen_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3)))))) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  step

theorem transferFamily27 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family27 cfg g xs) : Transfer g xs :=
  Execution.Family27.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_is_frozen_3_3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_call_object_is_frozen_4_3 v5 v4 v3) v6) := ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))), i2, (@total_spec_call_object_is_frozen_4_3 v5 v4 (@F.full_descriptor_some_1 v3) (Witness.total v5 rfl) (first (rest (inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3))) (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_is_frozen_3_3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_call_object_is_frozen_5_3 v5 v4 v3) v6) := ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))), i2, (@total_spec_call_object_is_frozen_5_3 v5 v4 (@F.full_descriptor_some_1 v3) (Witness.total v5 rfl) (first (rest (inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3))) (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 _v2 _v3 _v4 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_is_frozen_4_3 v4 v3 (@F.full_descriptor_some_1 v2)).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_is_frozen_5_3 v4 v3 v2) v5) := ⟨i1, i2, (@total_spec_call_object_is_frozen_5_3 v4 v3 (@F.full_descriptor_some_1 v2) (Witness.total v4 rfl) (first (rest (inputs "spec_call_object_is_frozen_4" [v4.val,v3.val,(@F.full_descriptor_some_1 v2).val] i3))) (first (rest (rest (inputs "spec_call_object_is_frozen_4" [v4.val,v3.val,(@F.full_descriptor_some_1 v2).val] i3))))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 _v2 _v3 _v4 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_is_frozen_5_3 v4 v3 (@F.full_descriptor_some_1 v2)).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_is_frozen_2_2 v4 v3) v5) := ⟨i1, i2, (@total_spec_call_object_is_frozen_2_2 v4 v3 (Witness.total v4 rfl) (first (rest (inputs "spec_call_object_is_frozen_5" [v4.val,v3.val,(@F.full_descriptor_some_1 v2).val] i3)))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 v3 g1 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))))) (first (inputs "object_extensible" [v0.val,v2.val,v3.val] (positive g1))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))) (@total_value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)) (@total_prim_bool_1 (@F.negb_1 v3) (@total_negb_1 v3 (first (rest (rest (inputs "object_extensible" [v0.val,v2.val,v3.val] (positive g1)))))).2).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 _v4 v5 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_is_extensible_1_1 v2) v3) := ⟨i1, i2, (@total_spec_call_object_is_extensible_1_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 v3 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 v3 g1 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) (first (inputs "object_extensible" [v0.val,v2.val,v3.val] (positive g1))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)) (@total_value_prim_1 (@F.prim_bool_1 v3) (@total_prim_bool_1 v3 (first (rest (rest (inputs "object_extensible" [v0.val,v2.val,v3.val] (positive g1)))))).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_to_string_0) v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_call_object_proto_to_string_1_1 v2) v4) := ⟨i1, i2, (@total_spec_call_object_proto_to_string_1_1 v2 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_to_string_0).val,v2.val,v3.val] i3)))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16)))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16))))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16)))) (@total_value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16))) (@total_prim_string_1 (@F.sym37 (@F.lit16)) (@total_sym37 (@F.lit16) (@total_lit16).2).2).2).2).2).2).2, noneReady⟩)
  (fun v0 _v1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15)))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15))))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15)))) (@total_value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15))) (@total_prim_string_1 (@F.sym37 (@F.lit15)) (@total_sym37 (@F.lit15) (@total_lit15).2).2).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_proto_to_string_1_1 v2).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨i1, i2, (@total_spec_to_object_1 v2 (first (inputs "spec_call_object_proto_to_string_1" [v2.val] i3))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v1 (F.spec_call_object_proto_to_string_2_1 v4) v3) := ⟨i1, i2, (@total_spec_call_object_proto_to_string_2_1 v4 d2).2⟩
    have d3 : v3.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 _v2 v3 v4 v5 g1 g2 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (first (inputs "object_class" [v1.val,v3.val,v5.val] (positive g1))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (SiteModel.Rep.clean (primValue (@F.prim_string_1 v4) (primText v4 (transferRep g2 (joinRep (@F.lit14) (@F.alt3 v5 (@F.lit17)) (literalRep r14 (@total_lit14).2) (joinRep v5 (@F.lit17) (Stored.stringFits v5 (first (rest (rest (inputs "object_class" [v1.val,v3.val,v5.val] (positive g1)))))) (literalRep r17 (@total_lit17).2)))))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_value_of_0) v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨i1, i2, (@total_spec_to_object_1 v2 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_value_of_0).val,v2.val,v3.val] i3)))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_has_own_prop_0) v3 v4).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_to_string_1 v2) v6) := ⟨i1, i2, (@total_spec_to_string_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v4.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v1 (F.spec_call_object_proto_has_own_prop_1_2 v6 v3) v5) := ⟨i1, i2, (@total_spec_call_object_proto_has_own_prop_1_2 v6 v3 d2 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_has_own_prop_0).val,v3.val,v4.val] i3)))).2⟩
    have d3 : v5.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_proto_has_own_prop_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_to_object_1 v3) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_object_proto_has_own_prop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val] i3)))), i2, (@total_spec_to_object_1 v3 (first (rest (inputs "spec_call_object_proto_has_own_prop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val] i3)))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_call_object_proto_has_own_prop_2_2 v6 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_object_proto_has_own_prop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val] i3)))), i2, (@total_spec_call_object_proto_has_own_prop_2_2 v6 v4 d1 (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_object_proto_has_own_prop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val] i3)))))))))))))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_proto_has_own_prop_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_object_get_own_prop_2 v3 v4) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_object_proto_has_own_prop_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))), i2, (@total_spec_object_get_own_prop_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "spec_call_object_proto_has_own_prop_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_call_object_proto_has_own_prop_3_1 v6) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_object_proto_has_own_prop_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))), i2, (@total_spec_call_object_proto_has_own_prop_3_1 v6 d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 _scope entry _prior => by
    have i3 : (@F.spec_call_object_proto_has_own_prop_3_1 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (first (inputs "ret" [v1.val,(@F.full_descriptor_undef_0).val] (first (inputs "spec_call_object_proto_has_own_prop_3" [(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, noneReady⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.spec_call_object_proto_has_own_prop_3_1 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (inputs "spec_call_object_proto_has_own_prop_3" [(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_is_prototype_of_0) v2 v3).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_1_2 v4 v2) v5) := ⟨i1, i2, (@total_spec_call_object_proto_is_prototype_of_2_1_2 v4 v2 (first (inputs "::" [v4.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] (positive g1)))))) (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_is_prototype_of_0).val,v2.val,v3.val] i3)))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 _v2 _v3 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_proto_is_prototype_of_2_1_2 (@F.value_object_1 v2) v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_object_1 v3) v4) := ⟨i1, i2, (@total_spec_to_object_1 v3 (first (rest (inputs "spec_call_object_proto_is_prototype_of_2_1" [(@F.value_object_1 v2).val,v3.val] i3)))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_2_2 v4 v2) v5) := ⟨i1, i2, (@total_spec_call_object_proto_is_prototype_of_2_2_2 v4 v2 d1 (Witness.total v2 rfl)).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  step

end JsProof.JSCert.Typed.Total.Site.Visible
