import JSiteVisible

namespace JsProof.JSCert.Typed.Total.Site.Visible
open Concrete Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily28 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family28 cfg g xs) : Transfer g xs :=
  Execution.Family28.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_proto_is_prototype_of_2_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))) v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_call_object_proto_is_prototype_of_2_3_2 v4 v3) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))).val] (first (inputs "spec_call_object_proto_is_prototype_of_2_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val,v3.val] i3)))), i2, (@total_spec_call_object_proto_is_prototype_of_2_3_2 v4 v3 (Witness.total v4 rfl) (Witness.total v3 rfl)).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_4_2 v3 v4) v5) := ⟨(first (inputs "object_proto" [v0.val,v2.val,v4.val] (positive g1))), i2, (@total_spec_call_object_proto_is_prototype_of_2_4_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (inputs "object_proto" [v0.val,v2.val,v4.val] (positive g1)))))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 _v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, noneReady⟩)
  (fun v0 _v1 _v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_3_2 v2 v3) v4) := ⟨i1, i2, (@total_spec_call_object_proto_is_prototype_of_2_3_2 v2 v3 (Witness.total v2 rfl) (Witness.total v3 rfl)).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_prop_is_enumerable_0) v4 v5).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_proto_prop_is_enumerable_1_2 v2 v4) v3) := ⟨i1, i2, (@total_spec_call_object_proto_prop_is_enumerable_1_2 v2 v4 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1)))))) (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_prop_is_enumerable_0).val,v4.val,v5.val] i3)))).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_proto_prop_is_enumerable_1_2 v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_string_1 v2) v5) := ⟨i1, i2, (@total_spec_to_string_1 v2 (first (inputs "spec_call_object_proto_prop_is_enumerable_1" [v2.val,v3.val] i3))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_object_proto_prop_is_enumerable_2_2 v3 v5) v4) := ⟨i1, i2, (@total_spec_call_object_proto_prop_is_enumerable_2_2 v3 v5 (first (rest (inputs "spec_call_object_proto_prop_is_enumerable_1" [v2.val,v3.val] i3))) d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_proto_prop_is_enumerable_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_to_object_1 v3) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_proto_prop_is_enumerable_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_to_object_1 v3 (first (inputs "spec_call_object_proto_prop_is_enumerable_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_call_object_proto_prop_is_enumerable_3_2 v6 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_proto_prop_is_enumerable_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_call_object_proto_prop_is_enumerable_3_2 v6 v4 d1 (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_proto_prop_is_enumerable_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))))))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_proto_prop_is_enumerable_3_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_object_get_own_prop_2 v3 v4) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_object_proto_prop_is_enumerable_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))), i2, (@total_spec_object_get_own_prop_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "spec_call_object_proto_prop_is_enumerable_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_call_object_proto_prop_is_enumerable_4_1 v6) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_object_proto_prop_is_enumerable_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))), i2, (@total_spec_call_object_proto_prop_is_enumerable_4_1 v6 d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 _v2 _scope entry _prior => by
    have i3 : (@F.spec_call_object_proto_prop_is_enumerable_4_1 (@F.dret_2 v0 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (first (inputs "dret" [v0.val,(@F.full_descriptor_undef_0).val] (first (inputs "spec_call_object_proto_prop_is_enumerable_4" [(@F.dret_2 v0 (@F.full_descriptor_undef_0)).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, noneReady⟩)
  (fun v0 _v1 _v2 v3 v4 g1 _scope entry _prior => by
    have i3 : (@F.spec_call_object_proto_prop_is_enumerable_4_1 (@F.dret_2 v0 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (first (inputs "dret" [v0.val,(@F.full_descriptor_some_1 v3).val] (first (inputs "spec_call_object_proto_prop_is_enumerable_4" [(@F.dret_2 v0 (@F.full_descriptor_some_1 v3)).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) (@total_value_prim_1 (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapeAttr v3 (Stored.attrFits v3 (first (inputs "full_descriptor_some" [v3.val] (first (rest (inputs "dret" [v0.val,(@F.full_descriptor_some_1 v3).val] (first (inputs "spec_call_object_proto_prop_is_enumerable_4" [(@F.dret_2 v0 (@F.full_descriptor_some_1 v3)).val] i3)))))))); exact (@total_attributes_enumerable_1 v3 (first (inputs "full_descriptor_some" [v3.val] (first (rest (inputs "dret" [v0.val,(@F.full_descriptor_some_1 v3).val] (first (inputs "spec_call_object_proto_prop_is_enumerable_4" [(@F.dret_2 v0 (@F.full_descriptor_some_1 v3)).val] i3))))))) w_0_0 w_0_1).2))).2).2).2).2).2, noneReady⟩)
  (fun v0 _v1 _v2 _v3 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_1_4 (@F.builtin_get_function_0) v2 v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_get_1_4 (F.builtin_get_default_0) v2 v3 v4) v5) := ⟨i1, i2, (@total_spec_object_get_1_4 (@F.builtin_get_default_0) v2 v3 v4 (@total_builtin_get_default_0).2 (first (rest (inputs "spec_object_get_1" [(@F.builtin_get_function_0).val,v2.val,v3.val,v4.val] i3))) (Witness.total v3 rfl) (first (rest (rest (rest (inputs "spec_object_get_1" [(@F.builtin_get_function_0).val,v2.val,v3.val,v4.val] i3)))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_function_get_1_3 v3 v4 v5) v6) := ⟨i1, i2, (@total_spec_function_get_1_3 v3 v4 v5 (Witness.total v3 rfl) (first (rest (rest (rest (inputs "spec_object_get_1" [(@F.builtin_get_function_0).val,v2.val,v3.val,v4.val] i3))))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 _v3 v4 v5 v6 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v1 v2 (F.spec_error_1 (F.native_error_type_0)) v6) := ⟨(first (inputs "spec_function_get_error_case" [v1.val,v4.val,v5.val] (positive g1))), i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 _scope entry _prior => by
    have i3 : (@F.spec_function_get_1_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    exact ⟨(first (rest (rest (inputs "spec_function_get_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))), noneReady⟩)
  (fun v0 v1 v2 _v3 _v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v2) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v2.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 _v4 v5 v6 v7 _g1 g2 g3 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have h4 : Inputs (.expr v0 v1 (F.spec_call_3 v3 v6 v7) v2) := ⟨(first (inputs "is_callable" [v0.val,(@F.value_object_1 v3).val] (positive g2))), i2, (@total_spec_call_3 v3 v6 v7 (Witness.total v3 rfl) (first (inputs "," [v6.val,v7.val] (first (rest (inputs "arguments_first_and_rest" [v5.val,(@F.sym42 .t_value (.seq .t_value) v6 v7).val] (positive g3)))))) (first (rest (inputs "," [v6.val,v7.val] (first (rest (inputs "arguments_first_and_rest" [v5.val,(@F.sym42 .t_value (.seq .t_value) v6 v7).val] (positive g3)))))))).2⟩
    have d4 : v2.val.ok = true := head prior h4
    exact ⟨d4, oneReady h4⟩)
  (fun v0 _v1 _v2 _v3 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have h1 : Inputs (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit30)) v0) := ⟨i1, i2, (@total_spec_object_get_2 v3 (@F.lit30) (Witness.total v3 rfl) (@total_lit30).2).2⟩
    have d1 : v0.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_function_has_instance_1_2 v4 v0) v5) := ⟨i1, i2, (@total_spec_function_has_instance_1_2 v4 v0 (Witness.total v4 rfl) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_has_instance_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_error_1 (F.native_error_type_0)) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_function_has_instance_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))), i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_has_instance_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_function_has_instance_2_2 v4 v3) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))).val] (first (rest (inputs "spec_function_has_instance_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] i3))))), i2, (@total_spec_function_has_instance_2_2 v4 v3 (Witness.total v4 rfl) (Witness.total v3 rfl)).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_function_has_instance_3_2 v2 v4) v5) := ⟨(first (inputs "object_proto" [v0.val,v3.val,v4.val] (positive g1))), i2, (@total_spec_function_has_instance_3_2 v2 v4 (Witness.total v2 rfl) (first (rest (rest (inputs "object_proto" [v0.val,v3.val,v4.val] (positive g1)))))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 _v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, noneReady⟩)
  (fun v0 _v1 _v2 _v3 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, noneReady⟩)
  step

theorem transferFamily29 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family29 cfg g xs) : Transfer g xs :=
  Execution.Family29.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_function_has_instance_2_2 v2 v3) v4) := ⟨i1, i2, (@total_spec_function_has_instance_2_2 v2 v3 (Witness.total v2 rfl) (Witness.total v3 rfl)).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 v3 _v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _g2 g3 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have h4 : Inputs (.expr v0 v1 (F.spec_function_proto_apply_3 v4 v6 v7) v3) := ⟨(first (inputs "is_callable" [v0.val,v2.val] (positive g1))), i2, (@total_spec_function_proto_apply_3 v4 v6 v7 (Witness.total v4 rfl) (first (inputs "::" [v6.val,(@F.sym47 .t_value v7 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))).val] (positive g3)))))) (first (inputs "::" [v7.val,(@F.nil_0 .t_value).val] (first (rest (inputs "::" [v6.val,(@F.sym47 .t_value v7 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))).val] (positive g3)))))))))).2⟩
    have d4 : v3.val.ok = true := head prior h4
    exact ⟨d4, oneReady h4⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_apply_3 v2 v3 v4).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_call_3 v2 v3 (F.nil_0)) v5) := ⟨i1, i2, (@total_spec_call_3 v2 v3 (@F.nil_0 .t_value) (Witness.total v2 rfl) (first (rest (inputs "spec_function_proto_apply" [v2.val,v3.val,v4.val] i3))) (@total_nil_0 .t_value).2).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 _v3 _v4 v6 _gextra1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v6) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_apply_3 v2 v3 v4).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_get_2 v5 (F.lit27)) v6) := ⟨i1, i2, (@total_spec_object_get_2 v5 (@F.lit27) (Witness.total v5 rfl) (@total_lit27).2).2⟩
    have d2 : v6.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v1 (F.spec_function_proto_apply_1_4 v2 v3 v5 v6) v7) := ⟨i1, i2, (@total_spec_function_proto_apply_1_4 v2 v3 v5 v6 (Witness.total v2 rfl) (first (rest (inputs "spec_function_proto_apply" [v2.val,v3.val,v4.val] i3))) (Witness.total v5 rfl) d2).2⟩
    have d3 : v7.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_apply_1_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)))).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_to_uint32_1 v6) v7) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))))), i2, (@total_spec_to_uint32_1 v6 (first (inputs "resvalue_value" [v6.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v6).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))))))))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_function_proto_apply_2_4 v3 v4 v5 v7) v8) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))))), i2, (@total_spec_function_proto_apply_2_4 v3 v4 v5 v7 (Witness.total v3 rfl) (first (rest (inputs "spec_function_proto_apply_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))) (Witness.total v5 rfl) d1).2⟩
    have d2 : v8.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_apply_2_4 v3 v4 v5 (@F.ret_2 .t_int v1 v6)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_function_proto_apply_get_args_3 v5 (F.sym44) v6) v7) := ⟨(first (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "spec_function_proto_apply_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_int v1 v6).val] i3))))))), i2, (@total_spec_function_proto_apply_get_args_3 v5 (@F.sym44) v6 (Witness.total v5 rfl) (@total_sym44).2 (first (rest (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "spec_function_proto_apply_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_int v1 v6).val] i3))))))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_function_proto_apply_3_3 v3 v4 v7) v8) := ⟨(first (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "spec_function_proto_apply_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_int v1 v6).val] i3))))))), i2, (@total_spec_function_proto_apply_3_3 v3 v4 v7 (Witness.total v3 rfl) (first (rest (inputs "spec_function_proto_apply_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_int v1 v6).val] i3))) d1).2⟩
    have d2 : v8.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_apply_3_3 v3 v4 (@F.ret_2 (.seq .t_value) v1 v5)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_call_3 v3 v4 v5) v6) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_function_proto_apply_3" [v3.val,v4.val,(@F.ret_2 (.seq .t_value) v1 v5).val] i3)))))), i2, (@total_spec_call_3 v3 v4 v5 (Witness.total v3 rfl) (first (rest (inputs "spec_function_proto_apply_3" [v3.val,v4.val,(@F.ret_2 (.seq .t_value) v1 v5).val] i3))) (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_function_proto_apply_3" [v3.val,v4.val,(@F.ret_2 (.seq .t_value) v1 v5).val] i3)))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 _v2 v3 _v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _g2 g3 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have h4 : Inputs (.expr v0 v1 (F.spec_function_proto_bind_1_3 v3 v4 v5) v6) := ⟨(first (inputs "is_callable" [v0.val,v2.val] (positive g1))), i2, (@total_spec_function_proto_bind_1_3 v3 v4 v5 (Witness.total v3 rfl) (first (inputs "," [v4.val,v5.val] (first (rest (inputs "arguments_first_and_rest" [v7.val,(@F.sym42 .t_value (.seq .t_value) v4 v5).val] (positive g3)))))) (first (rest (inputs "," [v4.val,v5.val] (first (rest (inputs "arguments_first_and_rest" [v7.val,(@F.sym42 .t_value (.seq .t_value) v4 v5).val] (positive g3)))))))).2⟩
    have d4 : v6.val.ok = true := head prior h4
    exact ⟨d4, oneReady h4⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 g1 g2 g3 g4 g5 g6 g7 g8 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_bind_1_3 v4 v5 v6).val.ok = true := entry.2.2
    have h9 : Inputs (.expr v1 v2 (F.spec_function_proto_bind_2_3 v3 v4 v6) v14) := ⟨(first (rest (inputs "," [v3.val,v1.val] (transfer g8 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v13 i1 (transfer g7 (SiteModel.Rep.clean (extensibleRep v12 (@F.true_0) (transferRep g6 (invokableRep v11 (@F.Some_1 .t_construct (@F.construct_after_bind_0)) (@F.Some_1 .t_call (@F.call_after_bind_0)) (@F.Some_1 .t_builtin_has_instance (@F.builtin_has_instance_after_bind_0)) (transferRep g5 (prototypeRep v10 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_function_proto_0))) (transferRep g4 (classRep v9 (@F.lit10) (transferRep g3 (detailsRep v8 (@F.None_0 (.seq .t_env_loc)) (@F.None_0 (.seq .t_string)) (@F.None_0 .t_funcbody) (@F.Some_1 .t_object_loc v4) (@F.Some_1 .t_value v5) (@F.Some_1 (.seq .t_value) v6) (@F.None_0 .t_object_loc) (transferRep g2 (getRep v7 (@F.builtin_get_function_0) (transferRep g1 (newRep (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0))) (@F.lit12) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0)) (@total_prealloc_object_proto_0).2).2 (@total_lit12).2)) (@total_builtin_get_function_0).2)) (@total_None_0 (.seq .t_env_loc)).2 (@total_None_0 (.seq .t_string)).2 (@total_None_0 .t_funcbody).2 (@total_Some_1 .t_object_loc v4 (Witness.total v4 rfl)).2 (@total_Some_1 .t_value v5 (first (rest (inputs "spec_function_proto_bind_1" [v4.val,v5.val,v6.val] i3)))).2 (@total_Some_1 (.seq .t_value) v6 (first (rest (rest (inputs "spec_function_proto_bind_1" [v4.val,v5.val,v6.val] i3))))).2 (@total_None_0 .t_object_loc).2)) (@total_lit10).2)) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_function_proto_0)) (@total_prealloc_function_proto_0).2).2)) (@total_Some_1 .t_construct (@F.construct_after_bind_0) (@total_construct_after_bind_0).2).2 (@total_Some_1 .t_call (@F.call_after_bind_0) (@total_call_after_bind_0).2).2 (@total_Some_1 .t_builtin_has_instance (@F.builtin_has_instance_after_bind_0) (@total_builtin_has_instance_after_bind_0).2).2)) (@total_true_0).2))) w_0_0 w_0_1 w_0_2 w_0_3).2))))), i2, (@total_spec_function_proto_bind_2_3 v3 (@F.value_object_1 v4) v6 (Witness.total v3 rfl) (@total_value_object_1 v4 (Witness.total v4 rfl)).2 (first (rest (rest (inputs "spec_function_proto_bind_1" [v4.val,v5.val,v6.val] i3))))).2⟩
    have d9 : v14.val.ok = true := head prior h9
    exact ⟨d9, oneReady h9⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_bind_2_3 v2 (@F.value_object_1 v3) v4).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_function_proto_bind_length_2 v3 v4) v5) := ⟨i1, i2, (@total_spec_function_proto_bind_length_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_function_proto_bind_2" [v2.val,(@F.value_object_1 v3).val,v4.val] i3))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_function_proto_bind_3_2 v2 v5) v6) := ⟨i1, i2, (@total_spec_function_proto_bind_3_2 v2 v5 (Witness.total v2 rfl) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_bind_3_2 v3 (@F.ret_2 .t_int v1 v4)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_function_proto_bind_4_2 v3 v4) v5) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_function_proto_bind_3" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3))))), i2, (@total_spec_function_proto_bind_4_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_function_proto_bind_3" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3))))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 _v4 v5 v6 _g1 g2 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have h3 : Inputs (.expr v1 v2 (F.spec_function_proto_bind_5_1 v3) v6) := ⟨(first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.lit27).val,v5.val,v1.val] (positive g2))))))), i2, (@total_spec_function_proto_bind_5_1 v3 (Witness.total v3 rfl)).2⟩
    have d3 : v6.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 g2 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h3 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_4 v2 (F.lit21) v6 (F.false_0)) v4) := ⟨i1, i2, (@total_spec_object_define_own_prop_4 v2 (@F.lit21) (@F.descriptor_of_attributes_1 v6) (@F.false_0) (Witness.total v2 rfl) (@total_lit21).2 (SiteModel.Rep.clean (description v6 (transferRep g2 (strictField v5 g1)))) (@total_false_0).2).2⟩
    have d3 : v4.val.ok = true := head prior h3
    have h4 : Inputs (.expr v0 v1 (F.spec_function_proto_bind_6_2 v2 v4) v3) := ⟨i1, i2, (@total_spec_function_proto_bind_6_2 v2 v4 (Witness.total v2 rfl) d3).2⟩
    have d4 : v3.val.ok = true := second prior h4
    exact ⟨d4, twoReady h3 h4⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 g2 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_bind_6_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)))))).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 (F.lit19) v7 (F.false_0)) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)))).val] (first (rest (inputs "spec_function_proto_bind_6" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8))))).val] i3))))), i2, (@total_spec_object_define_own_prop_4 v3 (@F.lit19) (@F.descriptor_of_attributes_1 v7) (@F.false_0) (Witness.total v3 rfl) (@total_lit19).2 (SiteModel.Rep.clean (description v7 (transferRep g2 (strictField v6 g1)))) (@total_false_0).2).2⟩
    have d3 : v5.val.ok = true := head prior h3
    have h4 : Inputs (.expr v1 v2 (F.spec_function_proto_bind_7_2 v3 v5) v4) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)))).val] (first (rest (inputs "spec_function_proto_bind_6" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8))))).val] i3))))), i2, (@total_spec_function_proto_bind_7_2 v3 v5 (Witness.total v3 rfl) d3).2⟩
    have d4 : v4.val.ok = true := second prior h4
    exact ⟨d4, twoReady h3 h4⟩)
  (fun _v0 v1 _v2 v3 v4 _scope entry _prior => by
    have i3 : (@F.spec_function_proto_bind_7_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val] (first (rest (inputs "spec_function_proto_bind_7" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 g2 _g3 g4 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_1_4 (@F.call_after_bind_0) v2 v3 v4).val.ok = true := entry.2.2
    have h5 : Inputs (.expr v0 v1 (F.spec_call_3 v8 v7 v9) v5) := ⟨(first (rest (inputs "object_method" [(@F.object_bound_this__0).val,v0.val,v2.val,(@F.Some_1 .t_value v7).val] (positive g2)))), i2, (@total_spec_call_3 v8 v7 v9 (Witness.total v8 rfl) (first (inputs "Some" [v7.val] (first (rest (rest (rest (inputs "object_method" [(@F.object_bound_this__0).val,v0.val,v2.val,(@F.Some_1 .t_value v7).val] (positive g2)))))))) (transfer g4 (Stored.appendValues v6 v4 (first (inputs "Some" [v6.val] (first (rest (rest (rest (inputs "object_method" [(@F.object_bound_args__0).val,v0.val,v2.val,(@F.Some_1 (.seq .t_value) v6).val] (positive g1)))))))) (first (rest (rest (rest (inputs "spec_call_1" [(@F.call_after_bind_0).val,v2.val,v3.val,v4.val] i3)))))).2)).2⟩
    have d5 : v5.val.ok = true := head prior h5
    exact ⟨d5, oneReady h5⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_1_3 (@F.construct_after_bind_0) v2 v3).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_construct_1_after_bind_3 v2 v3 v5) v4) := ⟨(first (rest (inputs "object_method" [(@F.object_target_function__0).val,v0.val,v2.val,(@F.Some_1 .t_object_loc v5).val] (positive g1)))), i2, (@total_spec_construct_1_after_bind_3 v2 v3 v5 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_construct_1" [(@F.construct_after_bind_0).val,v2.val,v3.val] i3)))) (Witness.total v5 rfl)).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 g2 g3 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_1_after_bind_3 v2 v3 v6).val.ok = true := entry.2.2
    have h4 : Inputs (.expr v0 v1 (F.spec_construct_1_3 v4 v6 v8) v5) := ⟨(first (rest (inputs "object_method" [(@F.object_construct__0).val,v0.val,v6.val,(@F.Some_1 .t_construct v4).val] (positive g1)))), i2, (@total_spec_construct_1_3 v4 v6 v8 (Witness.total v4 rfl) (Witness.total v6 rfl) (transfer g3 (Stored.appendValues v7 v3 (first (inputs "Some" [v7.val] (first (rest (rest (rest (inputs "object_method" [(@F.object_bound_args__0).val,v0.val,v2.val,(@F.Some_1 (.seq .t_value) v7).val] (positive g2)))))))) (first (rest (inputs "spec_construct_1_after_bind" [v2.val,v3.val,v6.val] i3)))).2)).2⟩
    have d4 : v5.val.ok = true := head prior h4
    exact ⟨d4, oneReady h4⟩)
  (fun v0 v1 _v2 _v3 v4 v5 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v5) := ⟨(first (rest (inputs "object_method" [(@F.object_construct__0).val,v0.val,v4.val,(@F.None_0 .t_construct).val] (positive g1)))), i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_has_instance_1_3 (@F.builtin_has_instance_after_bind_0) v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_function_has_instance_after_bind_1_2 v2 v3) v4) := ⟨i1, i2, (@total_spec_function_has_instance_after_bind_1_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_has_instance_1" [(@F.builtin_has_instance_after_bind_0).val,v2.val,v3.val] i3))))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  step

theorem transferFamily30 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family30 cfg g xs) : Transfer g xs :=
  Execution.Family30.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_has_instance_after_bind_1_2 v2 v4).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_function_has_instance_after_bind_2_2 v3 v4) v5) := ⟨(first (rest (inputs "object_method" [(@F.object_target_function__0).val,v0.val,v2.val,(@F.Some_1 .t_object_loc v3).val] (positive g1)))), i2, (@total_spec_function_has_instance_after_bind_2_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "spec_function_has_instance_after_bind_1" [v2.val,v4.val] i3)))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 _v3 v4 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨(first (rest (inputs "object_method" [(@F.object_has_instance__0).val,v0.val,v2.val,(@F.None_0 .t_builtin_has_instance).val] (positive g1)))), i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_has_instance_after_bind_2_2 v3 v4).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_has_instance_1_3 v2 v3 v4) v5) := ⟨(first (rest (inputs "object_method" [(@F.object_has_instance__0).val,v0.val,v3.val,(@F.Some_1 .t_builtin_has_instance v2).val] (positive g1)))), i2, (@total_spec_object_has_instance_1_3 v2 v3 v4 (Witness.total v2 rfl) (Witness.total v3 rfl) (first (rest (inputs "spec_function_has_instance_after_bind_2" [v3.val,v4.val] i3)))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_array_0) v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_array_0) v3) v4) := ⟨i1, i2, (@total_spec_construct_prealloc_2 (@F.prealloc_array_0) v3 (@total_prealloc_array_0).2 (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_0).val,v2.val,v3.val] i3))))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_array_new_1_1 v2) v3) := ⟨i1, i2, (@total_spec_call_array_new_1_1 v2 (transfer g1 (@total_nil_0 .t_value).2)).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 _v3 _v4 _v5 v6 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_array_0) v2).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_call_array_new_1_1 v2) v6) := ⟨i1, i2, (@total_spec_call_array_new_1_1 v2 (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_array_0).val,v2.val] i3)))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 g2 g3 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_new_1_1 v3).val.ok = true := entry.2.2
    have h4 : Inputs (.expr v1 v2 (F.spec_call_array_new_2_2 v6 v3) v7) := ⟨(first (rest (inputs "," [v6.val,v1.val] (transfer g3 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v4 i1 (transfer g2 (by exact (@total_object_for_array_2 v5 (@F.builtin_define_own_prop_array_0) (transfer g1 (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2).2) (@total_builtin_define_own_prop_array_0).2 (shapeObj v5 (transferRep g1 (newRep (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2)))).2)) w_0_0 w_0_1 w_0_2 w_0_3).2))))), i2, (@total_spec_call_array_new_2_2 v6 v3 (Witness.total v6 rfl) (first (inputs "spec_call_array_new_1" [v3.val] i3))).2⟩
    have d4 : v7.val.ok = true := head prior h4
    exact ⟨d4, oneReady h4⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v1 v2 (F.spec_call_array_new_3_3 v3 v4 (F.sym44)) v5) := ⟨(first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0))).val,v1.val] (positive g1))))))), i2, (@total_spec_call_array_new_3_3 v3 v4 (@F.sym44) (Witness.total v3 rfl) (first (inputs "length" [v4.val] (first (inputs "JsNumber.of_int" [(@F.length_1 .t_value v4).val] (first (inputs "prim_number" [(@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)).val] (first (inputs "value_prim" [(@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4))).val] (first (inputs "attributes_data_intro" [(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))).val,(@F.true_0).val,(@F.false_0).val,(@F.false_0).val] (first (inputs "attributes_data_of" [(@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0)).val] (first (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0))).val,v1.val] (positive g1)))))))))))))))))) (@total_sym44).2).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_new_3_3 v3 (@F.sym47 .t_value v4 v5) v6).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_call_array_new_3_3 v3 v5 (F.sym40 v6 (F.sym45))) v7) := ⟨(first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.JsNumber_to_string_1 (@F.JsNumber_of_int_1 v6)).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0))).val,v1.val] (positive g1))))))), i2, (@total_spec_call_array_new_3_3 v3 v5 (@F.sym40 v6 (@F.sym45)) (Witness.total v3 rfl) (first (rest (inputs "::" [v4.val,v5.val] (first (rest (inputs "spec_call_array_new_3" [v3.val,(@F.sym47 .t_value v4 v5).val,v6.val] i3)))))) (SiteModel.Rep.clean (plusRep v6 (@F.sym45) (Stored.integerFits v6 (first (rest (rest (inputs "spec_call_array_new_3" [v3.val,(@F.sym47 .t_value v4 v5).val,v6.val] i3))))) (oneRep)))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 _v3 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) (@total_resvalue_value_1 (@F.value_object_1 v2) (@total_value_object_1 v2 (Witness.total v2 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_array_0) v2).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_call_array_new_single_1_1 v3) v4) := ⟨i1, i2, (@total_spec_call_array_new_single_1_1 v3 (first (inputs "::" [v3.val,(@F.nil_0 .t_value).val] (transfer g1.symm (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_array_0).val,v2.val] i3))))))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 g2 g3 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_new_single_1_1 v3).val.ok = true := entry.2.2
    have h4 : Inputs (.expr v1 v2 (F.spec_call_array_new_single_2_2 v6 v3) v7) := ⟨(first (rest (inputs "," [v6.val,v1.val] (transfer g3 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v4 i1 (transfer g2 (by exact (@total_object_for_array_2 v5 (@F.builtin_define_own_prop_array_0) (transfer g1 (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2).2) (@total_builtin_define_own_prop_array_0).2 (shapeObj v5 (transferRep g1 (newRep (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2)))).2)) w_0_0 w_0_1 w_0_2 w_0_3).2))))), i2, (@total_spec_call_array_new_single_2_2 v6 v3 (Witness.total v6 rfl) (first (inputs "spec_call_array_new_single_1" [v3.val] i3))).2⟩
    have d4 : v7.val.ok = true := head prior h4
    exact ⟨d4, oneReady h4⟩)
  (fun _v0 v1 v2 _v3 v4 _v5 _gextra1 _g2 g3 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) (first (rest (rest (rest (rest (inputs "object_set_property" [v1.val,v4.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0))).val,v2.val] (positive g3))))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)) (@total_resvalue_value_1 (@F.value_object_1 v4) (@total_value_object_1 v4 (Witness.total v4 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_new_single_2_2 v2 v3).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v0 v1 (F.spec_to_uint32_1 v5) v6) := ⟨i1, i2, (@total_spec_to_uint32_1 (@F.value_prim_1 (@F.prim_number_1 v5)) (transfer g1.symm (first (rest (inputs "spec_call_array_new_single_2" [v2.val,v3.val] i3))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v1 (F.spec_call_array_new_single_3_3 v2 v5 v6) v4) := ⟨i1, i2, (@total_spec_call_array_new_single_3_3 v2 v5 v6 (Witness.total v2 rfl) (first (inputs "prim_number" [v5.val] (first (inputs "value_prim" [(@F.prim_number_1 v5).val] (transfer g1.symm (first (rest (inputs "spec_call_array_new_single_2" [v2.val,v3.val] i3)))))))) d2).2⟩
    have d3 : v4.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _gextra1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_new_single_3_3 v3 v4 (@F.ret_2 .t_int v1 v5)).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_call_array_new_single_4_2 v3 v5) v6) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_call_array_new_single_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))), i2, (@total_spec_call_array_new_single_4_2 v3 v5 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_call_array_new_single_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 v3 v4 g1 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0))).val,v1.val] (positive g1))))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2, noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _gextra1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_new_single_3_3 v3 v4 (@F.ret_2 .t_int v1 v5)).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_error_1 (F.native_error_range_0)) v6) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_call_array_new_single_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))), i2, (@total_spec_error_1 (@F.native_error_range_0) (@total_native_error_range_0).2).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 v3 v4 v5 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_array_is_array_1_1 v5) v3) := ⟨i1, i2, (@total_spec_call_array_is_array_1_1 v5 (first (inputs "::" [v5.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v4.val,(@F.sym47 .t_value v5 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 _v2 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, noneReady⟩)
  (fun v0 v1 _v2 v3 v4 v5 _g1 g2 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have h3 : Inputs (.expr v0 v1 (F.spec_call_array_is_array_2_3_1 v4) v5) := ⟨(first (rest (inputs "object_method" [(@F.object_class__0).val,v0.val,v3.val,v4.val] (positive g2)))), i2, (@total_spec_call_array_is_array_2_3_1 v4 (first (rest (rest (rest (inputs "object_method" [(@F.object_class__0).val,v0.val,v3.val,v4.val] (positive g2))))))).2⟩
    have d3 : v5.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 _v1 _v2 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, noneReady⟩)
  (fun v0 _v1 _v2 _gextra1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_array_proto_to_string_0) v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨i1, i2, (@total_spec_to_object_1 v2 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_to_string_0).val,v2.val,v3.val] i3)))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_array_proto_to_string_1 v4) v5) := ⟨i1, i2, (@total_spec_call_array_proto_to_string_1 v4 d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_to_string_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit26)) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_to_string" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))), i2, (@total_spec_object_get_2 v3 (@F.lit26) (Witness.total v3 rfl) (@total_lit26).2).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_call_array_proto_to_string_1_2 v3 v5) v4) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_to_string" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))), i2, (@total_spec_call_array_proto_to_string_1_2 v3 v5 (Witness.total v3 rfl) d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  step

theorem transferFamily31 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family31 cfg g xs) : Transfer g xs :=
  Execution.Family31.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_to_string_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_call_prealloc_3 (F.prealloc_object_proto_to_string_0) v3 (F.nil_0)) v4) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (inputs "spec_call_array_proto_to_string_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))), i2, (@total_spec_call_prealloc_3 (@F.prealloc_object_proto_to_string_0) (@F.value_object_1 v3) (@F.nil_0 .t_value) (@total_prealloc_object_proto_to_string_0).2 (@total_value_object_1 v3 (Witness.total v3 rfl)).2 (@total_nil_0 .t_value).2).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 _g2 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have h3 : Inputs (.expr v1 v2 (F.spec_call_3 v6 v3 (F.nil_0)) v4) := ⟨(first (inputs "is_callable" [v1.val,v5.val] (positive g1))), i2, (@total_spec_call_3 v6 (@F.value_object_1 v3) (@F.nil_0 .t_value) (Witness.total v6 rfl) (@total_value_object_1 v3 (Witness.total v3 rfl)).2 (@total_nil_0 .t_value).2).2⟩
    have d3 : v4.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_array_proto_join_0) v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨i1, i2, (@total_spec_to_object_1 v2 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_join_0).val,v2.val,v3.val] i3)))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_array_proto_join_2 v4 v3) v5) := ⟨i1, i2, (@total_spec_call_array_proto_join_2 v4 v3 d1 (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_join_0).val,v2.val,v3.val] i3))))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v6).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_join" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v6.val] i3)))), i2, (@total_spec_object_get_2 v3 (@F.lit27) (Witness.total v3 rfl) (@total_lit27).2).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_call_array_proto_join_1_3 v3 v5 v6) v4) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_join" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v6.val] i3)))), i2, (@total_spec_call_array_proto_join_1_3 v3 v5 v6 (Witness.total v3 rfl) d1 (first (rest (inputs "spec_call_array_proto_join" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v6.val] i3)))).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_1_3 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v7).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_to_uint32_1 v4) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val] i3))))), i2, (@total_spec_to_uint32_1 v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val] i3))))))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_call_array_proto_join_2_3 v3 v6 v7) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val] i3))))), i2, (@total_spec_call_array_proto_join_2_3 v3 v6 v7 (Witness.total v3 rfl) d1 (first (rest (rest (inputs "spec_call_array_proto_join_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val] i3))))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_2_3 v3 (@F.ret_2 .t_int v1 v4) v6).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_call_array_proto_join_3_3 v3 v4 v7) v5) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_join_2" [v3.val,(@F.ret_2 .t_int v1 v4).val,v6.val] i3))))), i2, (@total_spec_call_array_proto_join_3_3 v3 v4 v7 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_join_2" [v3.val,(@F.ret_2 .t_int v1 v4).val,v6.val] i3)))))) (first (inputs "::" [v7.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v7 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_3_3 v3 v4 v7).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v2 (F.spec_to_string_1 (F.lit2)) v6) := ⟨i1, i2, (@total_spec_to_string_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit2))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit2)) (@total_prim_string_1 (@F.lit2) (@total_lit2).2).2).2).2⟩
    have d2 : v6.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v2 (F.spec_call_array_proto_join_4_3 v3 v4 v6) v5) := ⟨i1, i2, (@total_spec_call_array_proto_join_4_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "spec_call_array_proto_join_3" [v3.val,v4.val,v7.val] i3))) d2).2⟩
    have d3 : v5.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun v0 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_3_3 v3 v4 v7).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v2 (F.spec_to_string_1 v7) v6) := ⟨i1, i2, (@total_spec_to_string_1 v7 (first (rest (rest (inputs "spec_call_array_proto_join_3" [v3.val,v4.val,v7.val] i3))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v2 (F.spec_call_array_proto_join_4_3 v3 v4 v6) v5) := ⟨i1, i2, (@total_spec_call_array_proto_join_4_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "spec_call_array_proto_join_3" [v3.val,v4.val,v7.val] i3))) d2).2⟩
    have d3 : v5.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 _scope entry _prior => by
    have i3 : (@F.spec_call_array_proto_join_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit1)) (@total_prim_string_1 (@F.lit1) (@total_lit1).2).2).2).2).2).2, noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v1 v2 (F.spec_call_array_proto_join_vtsfj_2 v3 (F.sym36 (F.sym44))) v7) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))), i2, (@total_spec_call_array_proto_join_vtsfj_2 v3 (@F.sym36 (@F.sym44)) (Witness.total v3 rfl) (@total_sym36 (@F.sym44) (@total_sym44).2).2).2⟩
    have d2 : v7.val.ok = true := head prior h2
    have h3 : Inputs (.expr v1 v2 (F.spec_call_array_proto_join_5_4 v3 v4 v5 v7) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))), i2, (@total_spec_call_array_proto_join_5_4 v3 v4 v5 v7 (Witness.total v3 rfl) (first (rest (inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))) (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))))))))))))) d2).2⟩
    have d3 : v6.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_5_4 v3 v4 v5 (@F.ret_2 .t_string v1 v6)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_call_array_proto_join_elements_5 v3 (F.sym36 (F.sym45)) v4 v5 v6) v7) := ⟨(first (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "spec_call_array_proto_join_5" [v3.val,v4.val,v5.val,(@F.ret_2 .t_string v1 v6).val] i3))))))), i2, (@total_spec_call_array_proto_join_elements_5 v3 (@F.sym36 (@F.sym45)) v4 v5 v6 (Witness.total v3 rfl) (@total_sym36 (@F.sym45) (@total_sym45).2).2 (first (rest (inputs "spec_call_array_proto_join_5" [v3.val,v4.val,v5.val,(@F.ret_2 .t_string v1 v6).val] i3))) (first (rest (rest (inputs "spec_call_array_proto_join_5" [v3.val,v4.val,v5.val,(@F.ret_2 .t_string v1 v6).val] i3)))) (first (rest (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "spec_call_array_proto_join_5" [v3.val,v4.val,v5.val,(@F.ret_2 .t_string v1 v6).val] i3))))))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_call_array_proto_join_elements_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)) (@total_value_prim_1 (@F.prim_string_1 v6) (@total_prim_string_1 v6 (first (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 g2 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_elements_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v0 v1 (F.spec_call_array_proto_join_elements_1_5 v2 v3 v4 v5 v7) v8) := ⟨i1, i2, (@total_spec_call_array_proto_join_elements_1_5 v2 v3 v4 v5 v7 (Witness.total v2 rfl) (first (inputs "<" [v3.val,v4.val] (positive g1))) (first (rest (inputs "<" [v3.val,v4.val] (positive g1)))) (first (rest (rest (rest (inputs "spec_call_array_proto_join_elements" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (transfer g2 (SiteModel.Rep.clean (joinRep v6 v5 (Stored.stringFits v6 (first (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))) (Stored.stringFits v5 (first (rest (rest (rest (inputs "spec_call_array_proto_join_elements" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))))))).2⟩
    have d3 : v8.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_elements_1_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_call_array_proto_join_vtsfj_2 v2 v3) v7) := ⟨i1, i2, (@total_spec_call_array_proto_join_vtsfj_2 v2 v3 (Witness.total v2 rfl) (first (rest (inputs "spec_call_array_proto_join_elements_1" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_array_proto_join_elements_2_6 v2 v3 v4 v5 v6 v7) v8) := ⟨i1, i2, (@total_spec_call_array_proto_join_elements_2_6 v2 v3 v4 v5 v6 v7 (Witness.total v2 rfl) (first (rest (inputs "spec_call_array_proto_join_elements_1" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_call_array_proto_join_elements_1" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "spec_call_array_proto_join_elements_1" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements_1" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))) d1).2⟩
    have d2 : v8.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_elements_2_6 v3 v4 v5 v6 v7 (@F.ret_2 .t_string v1 v8)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_call_array_proto_join_elements_5 v3 (F.sym40 v4 (F.sym45)) v5 v6 (F.alt3 v7 v8)) v9) := ⟨(first (inputs "ret" [v1.val,v8.val] (first (rest (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] i3))))))))), i2, (@total_spec_call_array_proto_join_elements_5 v3 (@F.sym40 v4 (@F.sym45)) v5 v6 (@F.alt3 v7 v8) (Witness.total v3 rfl) (SiteModel.Rep.clean (plusRep v4 (@F.sym45) (Stored.integerFits v4 (first (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] i3)))) (oneRep))) (first (rest (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] i3)))) (first (rest (rest (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] i3))))) (SiteModel.Rep.clean (joinRep v7 v8 (Stored.stringFits v7 (first (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] i3))))))) (Stored.stringFits v8 (first (rest (inputs "ret" [v1.val,v8.val] (first (rest (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] i3)))))))))))))).2⟩
    have d1 : v9.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_array_proto_pop_0) v2 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨i1, i2, (@total_spec_to_object_1 v2 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_pop_0).val,v2.val,v5.val] i3)))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_array_proto_pop_1_1 v4) v3) := ⟨i1, i2, (@total_spec_call_array_proto_pop_1_1 v4 d1).2⟩
    have d2 : v3.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_pop_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_pop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))), i2, (@total_spec_object_get_2 v3 (@F.lit27) (Witness.total v3 rfl) (@total_lit27).2).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_call_array_proto_pop_2_2 v3 v5) v4) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_pop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))), i2, (@total_spec_call_array_proto_pop_2_2 v3 v5 (Witness.total v3 rfl) d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_pop_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_to_uint32_1 v4) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_pop_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))), i2, (@total_spec_to_uint32_1 v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_pop_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_call_array_proto_pop_3_2 v3 v6) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_pop_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))), i2, (@total_spec_call_array_proto_pop_3_2 v3 v6 (Witness.total v3 rfl) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_pop_3_2 v3 (@F.ret_2 .t_int v1 (show E .t_int from (F.sym44)))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_call_array_proto_pop_3_empty_1_1 v3) v4) := ⟨(first (inputs "ret" [v1.val,(show E .t_int from (F.sym44)).val] (first (rest (inputs "spec_call_array_proto_pop_3" [v3.val,(@F.ret_2 .t_int v1 (show E .t_int from (F.sym44))).val] i3))))), i2, (@total_spec_call_array_proto_pop_3_empty_1_1 v3 (Witness.total v3 rfl)).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h1 : Inputs (.expr v0 v1 (F.spec_object_put_4 v2 (F.lit27) (F.JsNumber_zero_0) (F.throw_true_0)) v4) := ⟨i1, i2, (@total_spec_object_put_4 v2 (@F.lit27) (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))) (@F.throw_true_0) (Witness.total v2 rfl) (@total_lit27).2 (@total_value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)) (@total_prim_number_1 (@F.JsNumber_zero_0) (@total_JsNumber_zero_0).2).2).2 (@total_throw_true_0).2).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_array_proto_pop_3_empty_2_1 v4) v3) := ⟨i1, i2, (@total_spec_call_array_proto_pop_3_empty_2_1 v4 d1).2⟩
    have d2 : v3.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 _gextra1 _scope entry _prior => by
    have i3 : (@F.spec_call_array_proto_pop_3_empty_2_1 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) (first (inputs "out_ter" [v1.val,v3.val] (first (inputs "spec_call_array_proto_pop_3_empty_2" [(@F.out_ter_2 v1 v3).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2).2, noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_pop_3_2 v3 (@F.ret_2 .t_int v1 v4)).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_1_2 v3 v4) v5) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_pop_3" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3))))), i2, (@total_spec_call_array_proto_pop_3_nonempty_1_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_pop_3" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3))))))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_pop_3_nonempty_1_2 v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_string_1 (F.sym36 (F.sym43 v3 (F.sym45)))) v5) := ⟨i1, i2, (@total_spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym36 (@F.sym43 v3 (@F.sym45)))))) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym36 (@F.sym43 v3 (@F.sym45))))) (primNumber (@F.JsNumber_of_int_1 (@F.sym36 (@F.sym43 v3 (@F.sym45)))) (numberOfInt (@F.sym36 (@F.sym43 v3 (@F.sym45))) (keepInt (@F.sym43 v3 (@F.sym45)) (minusRep v3 (@F.sym45) (Stored.integerFits v3 (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_1" [v2.val,v3.val] i3)))) (oneRep)))))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_array_proto_pop_3_nonempty_2_2 v2 v5) v4) := ⟨i1, i2, (@total_spec_call_array_proto_pop_3_nonempty_2_2 v2 v5 (Witness.total v2 rfl) d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_pop_3_nonempty_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_get_2 v3 v4) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_object_get_2 v3 v4 (Witness.total v3 rfl) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_3_3 v3 v4 v6) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_call_array_proto_pop_3_nonempty_3_3 v3 (@F.value_prim_1 (@F.prim_string_1 v4)) v6 (Witness.total v3 rfl) (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  step

end JsProof.JSCert.Typed.Total.Site.Visible
