import JSiteVisible

namespace JsProof.JSCert.Typed.Total.Site.Visible
open Concrete Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily12 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family12 cfg g xs) : Transfer g xs :=
  Execution.Family12.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 _v1 v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) (@total_resvalue_value_1 (@F.value_object_1 v2) (@total_value_object_1 v2 (Witness.total v2 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 v1 _v2 v3 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 _v2 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_void_1 v0 i1).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_2 v2 v3).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_get_1_4 v4 v2 v2 v3) v5) := ⟨(first (rest (inputs "object_method" [(@F.object_get__0).val,v0.val,v2.val,v4.val] (positive g1)))), i2, (@total_spec_object_get_1_4 v4 (@F.value_object_1 v2) v2 v3 (Witness.total v4 rfl) (@total_value_object_1 v2 (Witness.total v2 rfl)).2 (Witness.total v2 rfl) (first (rest (inputs "spec_object_get" [v2.val,v3.val] i3)))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_4 v2 v3 v4 v5).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_put_1_6 v6 v2 v2 v3 v4 v5) v7) := ⟨(first (rest (inputs "object_method" [(@F.object_put__0).val,v0.val,v2.val,v6.val] (positive g1)))), i2, (@total_spec_object_put_1_6 v6 (@F.value_object_1 v2) v2 v3 v4 v5 (Witness.total v6 rfl) (@total_value_object_1 v2 (Witness.total v2 rfl)).2 (Witness.total v2 rfl) (first (rest (inputs "spec_object_put" [v2.val,v3.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "spec_object_put" [v2.val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "spec_object_put" [v2.val,v3.val,v4.val,v5.val] i3)))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_can_put_2 v2 v3).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_can_put_1_3 v4 v2 v3) v5) := ⟨(first (rest (inputs "object_method" [(@F.object_can_put__0).val,v0.val,v2.val,v4.val] (positive g1)))), i2, (@total_spec_object_can_put_1_3 v4 v2 v3 (Witness.total v4 rfl) (Witness.total v2 rfl) (first (rest (inputs "spec_object_can_put" [v2.val,v3.val] i3)))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_has_prop_2 v2 v3).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_has_prop_1_3 v4 v2 v3) v5) := ⟨(first (rest (inputs "object_method" [(@F.object_has_prop__0).val,v0.val,v2.val,v4.val] (positive g1)))), i2, (@total_spec_object_has_prop_1_3 v4 v2 v3 (Witness.total v4 rfl) (Witness.total v2 rfl) (first (rest (inputs "spec_object_has_prop" [v2.val,v3.val] i3)))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_delete_3 v2 v3 v4).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_delete_1_4 v5 v2 v3 v4) v6) := ⟨(first (rest (inputs "object_method" [(@F.object_delete__0).val,v0.val,v2.val,v5.val] (positive g1)))), i2, (@total_spec_object_delete_1_4 v5 v2 v3 v4 (Witness.total v5 rfl) (Witness.total v2 rfl) (first (rest (inputs "spec_object_delete" [v2.val,v3.val,v4.val] i3))) (first (rest (rest (inputs "spec_object_delete" [v2.val,v3.val,v4.val] i3))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_object_default_value_1_3 v4 v2 v3) v5) := ⟨(first (rest (inputs "object_method" [(@F.object_default_value__0).val,v0.val,v2.val,v4.val] (positive g1)))), i2, (@total_spec_object_default_value_1_3 v4 v2 v3 (Witness.total v4 rfl) (Witness.total v2 rfl) (Witness.total v3 rfl)).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_4 v2 v3 v4 v5).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_1_5 v6 v2 v3 v4 v5) v7) := ⟨(first (rest (inputs "object_method" [(@F.object_define_own_prop__0).val,v0.val,v2.val,v6.val] (positive g1)))), i2, (@total_spec_object_define_own_prop_1_5 v6 v2 v3 v4 v5 (Witness.total v6 rfl) (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop" [v2.val,v3.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop" [v2.val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop" [v2.val,v3.val,v4.val,v5.val] i3)))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_has_instance_2 v2 v3).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_has_instance_1_3 v4 v2 v3) v5) := ⟨(first (rest (inputs "object_method" [(@F.object_has_instance__0).val,v0.val,v2.val,(@F.Some_1 .t_builtin_has_instance v4).val] (positive g1)))), i2, (@total_spec_object_has_instance_1_3 v4 v2 v3 (Witness.total v4 rfl) (Witness.total v2 rfl) (first (rest (inputs "spec_object_has_instance" [v2.val,v3.val] i3)))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_3 v2 v4 v5).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_call_1_4 v3 v2 v4 v5) v6) := ⟨(first (rest (inputs "object_method" [(@F.object_call__0).val,v0.val,v2.val,(@F.Some_1 .t_call v3).val] (positive g1)))), i2, (@total_spec_call_1_4 v3 v2 v4 v5 (Witness.total v3 rfl) (Witness.total v2 rfl) (first (rest (inputs "spec_call" [v2.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "spec_call" [v2.val,v4.val,v5.val] i3))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_2 v2 v4).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_construct_1_3 v3 v2 v4) v5) := ⟨(first (rest (inputs "object_method" [(@F.object_construct__0).val,v0.val,v2.val,(@F.Some_1 .t_construct v3).val] (positive g1)))), i2, (@total_spec_construct_1_3 v3 v2 v4 (Witness.total v3 rfl) (Witness.total v2 rfl) (first (rest (inputs "spec_construct" [v2.val,v4.val] i3)))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_1_4 (@F.call_prealloc_1 v2) v3 v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_call_prealloc_3 v2 v4 v5) v6) := ⟨i1, i2, (@total_spec_call_prealloc_3 v2 v4 v5 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_call_1" [(@F.call_prealloc_1 v2).val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "spec_call_1" [(@F.call_prealloc_1 v2).val,v3.val,v4.val,v5.val] i3)))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_1_3 (@F.construct_prealloc_1 v2) v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_construct_prealloc_2 v2 v4) v5) := ⟨i1, i2, (@total_spec_construct_prealloc_2 v2 v4 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_construct_1" [(@F.construct_prealloc_1 v2).val,v3.val,v4.val] i3))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_1_4 (@F.builtin_get_default_0) v2 v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_object_get_prop_2 v3 v4) v5) := ⟨i1, i2, (@total_spec_object_get_prop_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (rest (inputs "spec_object_get_1" [(@F.builtin_get_default_0).val,v2.val,v3.val,v4.val] i3)))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_object_get_2_2 v2 v5) v6) := ⟨i1, i2, (@total_spec_object_get_2_2 v2 v5 (first (rest (inputs "spec_object_get_1" [(@F.builtin_get_default_0).val,v2.val,v3.val,v4.val] i3))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.spec_object_get_2_2 v3 (@F.dret_2 v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) (first (inputs "dret" [v1.val,(@F.full_descriptor_undef_0).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_undef_0)).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2).2, noneReady⟩)
  (fun _v0 v1 _v2 v3 v4 v5 g1 _scope entry _prior => by
    have i3 : (@F.spec_object_get_2_2 v3 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 v5) (@total_resvalue_value_1 v5 (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeData v4 (Stored.dataFits v4 (first (inputs "attributes_data_of" [v4.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v4).val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3))))))))))); exact (@total_attributes_data_value_1 v4 (first (inputs "attributes_data_of" [v4.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v4).val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3)))))))))) w_0_0 w_0_1 w_0_2 w_0_3 w_0_4).2))).2).2).2, noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_2_2 v3 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_get_3_2 v3 (F.attributes_accessor_get_1 v4)) v5) := ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] i3))))), i2, (@total_spec_object_get_3_2 v3 (@F.attributes_accessor_get_1 v4) (first (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] i3)) (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeAccess v4 (Stored.accessorFits v4 (first (inputs "attributes_accessor_of" [v4.val] (first (inputs "full_descriptor_some" [(@F.attributes_accessor_of_1 v4).val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] i3))))))))))); exact (@total_attributes_accessor_get_1 v4 (first (inputs "attributes_accessor_of" [v4.val] (first (inputs "full_descriptor_some" [(@F.attributes_accessor_of_1 v4).val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] i3)))))))))) w_0_0 w_0_1 w_0_2 w_0_3 w_0_4).2)).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 _v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_3_2 v2 (@F.value_object_1 v3)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_call_3 v3 v2 (F.nil_0)) v4) := ⟨i1, i2, (@total_spec_call_3 v3 v2 (@F.nil_0 .t_value) (Witness.total v3 rfl) (first (inputs "spec_object_get_3" [v2.val,(@F.value_object_1 v3).val] i3)) (@total_nil_0 .t_value).2).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_can_put_1_3 (@F.builtin_can_put_default_0) v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v5) := ⟨i1, i2, (@total_spec_object_get_own_prop_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_can_put_1" [(@F.builtin_can_put_default_0).val,v2.val,v3.val] i3))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_object_can_put_2_3 v2 v3 v5) v4) := ⟨i1, i2, (@total_spec_object_can_put_2_3 v2 v3 v5 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_can_put_1" [(@F.builtin_can_put_default_0).val,v2.val,v3.val] i3)))) d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 _v2 v3 v4 v5 v6 g1 _scope entry _prior => by
    have i3 : (@F.spec_object_can_put_2_3 v3 v4 (@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v5)))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))) (first (inputs "dret" [v0.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v5)).val] (first (rest (rest (inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v5))).val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)) (@total_value_prim_1 (@F.prim_bool_1 v6) (@total_prim_bool_1 v6 (transfer g1 (alternatives ((F.attributes_accessor_set_1 v5) = (F.undef_0)) (@F.false_0) (@F.true_0) (@total_false_0).2 (@total_true_0).2))).2).2).2).2).2, noneReady⟩)
  (fun v0 _v1 _v2 v3 v4 v5 v6 g1 _scope entry _prior => by
    have i3 : (@F.spec_object_can_put_2_3 v3 v4 (@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5)))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))) (first (inputs "dret" [v0.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5)).val] (first (rest (rest (inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5))).val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)) (@total_value_prim_1 (@F.prim_bool_1 v6) (@total_prim_bool_1 v6 (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeData v5 (Stored.dataFits v5 (first (inputs "attributes_data_of" [v5.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v5).val] (first (rest (inputs "dret" [v0.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5)).val] (first (rest (rest (inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5))).val] i3)))))))))))); exact (@total_attributes_data_writable_1 v5 (first (inputs "attributes_data_of" [v5.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v5).val] (first (rest (inputs "dret" [v0.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5)).val] (first (rest (rest (inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5))).val] i3))))))))))) w_0_0 w_0_1 w_0_2 w_0_3 w_0_4).2))).2).2).2).2).2, noneReady⟩)
  step

theorem transferFamily13 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family13 cfg g xs) : Transfer g xs :=
  Execution.Family13.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_can_put_2_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_object_can_put_4_3 v3 v4 v6) v5) := ⟨(first (inputs "object_proto" [v1.val,v3.val,v6.val] (positive g1))), i2, (@total_spec_object_can_put_4_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3))) (first (rest (rest (inputs "object_proto" [v1.val,v3.val,v6.val] (positive g1)))))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 _v3 v4 g1 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (first (inputs "object_extensible" [v0.val,v2.val,v4.val] (positive g1))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) (@total_value_prim_1 (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 (first (rest (rest (inputs "object_extensible" [v0.val,v2.val,v4.val] (positive g1)))))).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_can_put_4_3 v2 v3 (@F.value_object_1 v4)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_object_get_prop_2 v4 v3) v5) := ⟨i1, i2, (@total_spec_object_get_prop_2 v4 v3 (Witness.total v4 rfl) (first (rest (inputs "spec_object_can_put_4" [v2.val,v3.val,(@F.value_object_1 v4).val] i3)))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_object_can_put_5_2 v2 v5) v6) := ⟨i1, i2, (@total_spec_object_can_put_5_2 v2 v5 (Witness.total v2 rfl) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 g1 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (first (inputs "object_extensible" [v1.val,v3.val,v4.val] (positive g1))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) (@total_value_prim_1 (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 (first (rest (rest (inputs "object_extensible" [v1.val,v3.val,v4.val] (positive g1)))))).2).2).2).2).2, noneReady⟩)
  (fun _v0 v1 _v2 v3 v4 v5 g1 _scope entry _prior => by
    have i3 : (@F.spec_object_can_put_5_2 v3 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) (first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)).val] (first (rest (inputs "spec_object_can_put_5" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)) (@total_value_prim_1 (@F.prim_bool_1 v5) (@total_prim_bool_1 v5 (transfer g1 (alternatives ((F.attributes_accessor_set_1 v4) = (F.undef_0)) (@F.false_0) (@F.true_0) (@total_false_0).2 (@total_true_0).2))).2).2).2).2).2, noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_can_put_5_2 v3 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_object_can_put_6_2 v4 v5) v6) := ⟨(first (inputs "object_extensible" [v1.val,v3.val,v5.val] (positive g1))), i2, (@total_spec_object_can_put_6_2 v4 v5 (first (inputs "attributes_data_of" [v4.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v4).val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)).val] (first (rest (inputs "spec_object_can_put_5" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3)))))))))) (first (rest (rest (inputs "object_extensible" [v1.val,v3.val,v5.val] (positive g1)))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 _v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, noneReady⟩)
  (fun v0 _v1 v2 v3 g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_object_can_put_6_2 v2 (@F.true_0)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)) (@total_value_prim_1 (@F.prim_bool_1 v3) (@total_prim_bool_1 v3 (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeData v2 (Stored.dataFits v2 (first (inputs "spec_object_can_put_6" [v2.val,(@F.true_0).val] i3))); exact (@total_attributes_data_writable_1 v2 (first (inputs "spec_object_can_put_6" [v2.val,(@F.true_0).val] i3)) w_0_0 w_0_1 w_0_2 w_0_3 w_0_4).2))).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_1_6 (@F.builtin_put_default_0) v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_can_put_2 v3 v4) v7) := ⟨i1, i2, (@total_spec_object_can_put_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (rest (inputs "spec_object_put_1" [(@F.builtin_put_default_0).val,v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_object_put_2_6 v2 v3 v4 v5 v6 v7) v8) := ⟨i1, i2, (@total_spec_object_put_2_6 v2 v3 v4 v5 v6 v7 (first (rest (inputs "spec_object_put_1" [(@F.builtin_put_default_0).val,v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (Witness.total v3 rfl) (first (rest (rest (rest (inputs "spec_object_put_1" [(@F.builtin_put_default_0).val,v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_put_1" [(@F.builtin_put_default_0).val,v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_put_1" [(@F.builtin_put_default_0).val,v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))) d1).2⟩
    have d2 : v8.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_2_6 v3 v4 v5 v6 v7 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_error_or_void_2 v7 (F.native_error_type_0)) v8) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))))), i2, (@total_spec_error_or_void_2 v7 (@F.native_error_type_0) (first (rest (rest (rest (rest (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))) (@total_native_error_type_0).2).2⟩
    have d1 : v8.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_2_6 v3 v4 v5 v6 v7 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_object_get_own_prop_2 v4 v5) v9) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))))), i2, (@total_spec_object_get_own_prop_2 v4 v5 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))).2⟩
    have d1 : v9.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_object_put_3_6 v3 v4 v5 v6 v7 v9) v8) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))))), i2, (@total_spec_object_put_3_6 v3 v4 v5 v6 v7 v9 (first (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)) (Witness.total v4 rfl) (first (rest (rest (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))) (first (rest (rest (rest (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))) d1).2⟩
    have d2 : v8.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_3_6 (@F.value_object_1 v3) v4 v5 v6 v7 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_4 v4 v5 v9 v7) v10) := ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_3" [(@F.value_object_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))))))), i2, (@total_spec_object_define_own_prop_4 v4 v5 v9 v7 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_object_put_3" [(@F.value_object_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))) (transfer g1 (onlyValue v6 (first (rest (rest (rest (inputs "spec_object_put_3" [(@F.value_object_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))))).2) (first (rest (rest (rest (rest (inputs "spec_object_put_3" [(@F.value_object_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))))).2⟩
    have d2 : v10.val.ok = true := head prior h2
    have h3 : Inputs (.expr v1 v2 (F.spec_object_put_5_1 v10) v11) := ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_3" [(@F.value_object_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))))))), i2, (@total_spec_object_put_5_1 v10 d2).2⟩
    have d3 : v11.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_3_6 (@F.value_prim_1 v3) v4 v5 v6 v7 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_error_or_void_2 v7 (F.native_error_type_0)) v9) := ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_3" [(@F.value_prim_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))))))), i2, (@total_spec_error_or_void_2 v7 (@F.native_error_type_0) (first (rest (rest (rest (rest (inputs "spec_object_put_3" [(@F.value_prim_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))))) (@total_native_error_type_0).2).2⟩
    have d1 : v9.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _v8 v9 v10 v11 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_3_6 v3 v4 v5 v6 v7 (@F.ret_2 .t_full_descriptor v1 v11)).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v1 v2 (F.spec_object_get_prop_2 v4 v5) v9) := ⟨(first (inputs "ret" [v1.val,v11.val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val] i3))))))))), i2, (@total_spec_object_get_prop_2 v4 v5 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_object_put_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val] i3))))).2⟩
    have d2 : v9.val.ok = true := head prior h2
    have h3 : Inputs (.expr v1 v2 (F.spec_object_put_4_6 v3 v4 v5 v6 v7 v9) v10) := ⟨(first (inputs "ret" [v1.val,v11.val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val] i3))))))))), i2, (@total_spec_object_put_4_6 v3 v4 v5 v6 v7 v9 (first (inputs "spec_object_put_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val] i3)) (Witness.total v4 rfl) (first (rest (rest (inputs "spec_object_put_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val] i3)))) (first (rest (rest (rest (inputs "spec_object_put_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_put_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val] i3)))))) d2).2⟩
    have d3 : v10.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 _v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _g1 _g2 _g3 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_4_6 v5 v6 v7 v8 v9 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10)))).val.ok = true := entry.2.2
    have h4 : Inputs (.expr v1 v2 (F.spec_call_3 v4 v5 (F.sym47 v8 (F.nil_0))) v11) := ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10)).val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_4" [v5.val,v6.val,v7.val,v8.val,v9.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10))).val] i3))))))))), i2, (@total_spec_call_3 v4 v5 (@F.sym47 .t_value v8 (@F.nil_0 .t_value)) (Witness.total v4 rfl) (first (inputs "spec_object_put_4" [v5.val,v6.val,v7.val,v8.val,v9.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10))).val] i3)) (@total_sym47 .t_value v8 (@F.nil_0 .t_value) (first (rest (rest (rest (inputs "spec_object_put_4" [v5.val,v6.val,v7.val,v8.val,v9.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10))).val] i3))))) (@total_nil_0 .t_value).2).2).2⟩
    have d4 : v11.val.ok = true := head prior h4
    have h5 : Inputs (.expr v1 v2 (F.spec_object_put_5_1 v11) v12) := ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10)).val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_4" [v5.val,v6.val,v7.val,v8.val,v9.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10))).val] i3))))))))), i2, (@total_spec_object_put_5_1 v11 d4).2⟩
    have d5 : v12.val.ok = true := second prior h5
    exact ⟨d5, twoReady h4 h5⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _v9 v10 v11 v12 _g1 g2 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_4_6 (@F.value_object_1 v4) v5 v6 v7 v8 (@F.dret_2 v1 v3)).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 v6 v10 v8) v11) := ⟨(first (inputs "dret" [v1.val,v3.val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_4" [(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val] i3))))))))), i2, (@total_spec_object_define_own_prop_4 v5 v6 v10 v8 (Witness.total v5 rfl) (first (rest (rest (inputs "spec_object_put_4" [(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val] i3)))) (transfer g2 (by obtain ⟨w_0_0, w_0_1⟩ := shapeValue v7 (Stored.valueFits v7 (first (rest (rest (rest (inputs "spec_object_put_4" [(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val] i3)))))); exact (@total_descriptor_intro_data_4 v7 (@F.true_0) (@F.true_0) (@F.true_0) (first (rest (rest (rest (inputs "spec_object_put_4" [(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val] i3))))) (@total_true_0).2 (@total_true_0).2 (@total_true_0).2 w_0_0 w_0_1).2)) (first (rest (rest (rest (rest (inputs "spec_object_put_4" [(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val] i3))))))).2⟩
    have d3 : v11.val.ok = true := head prior h3
    have h4 : Inputs (.expr v1 v2 (F.spec_object_put_5_1 v11) v12) := ⟨(first (inputs "dret" [v1.val,v3.val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_4" [(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val] i3))))))))), i2, (@total_spec_object_put_5_1 v11 d3).2⟩
    have d4 : v12.val.ok = true := second prior h4
    exact ⟨d4, twoReady h3 h4⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _v9 v10 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_4_6 (@F.value_prim_1 v3) v5 v6 v7 v8 (@F.dret_2 v1 v4)).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_error_or_void_2 v8 (F.native_error_type_0)) v10) := ⟨(first (inputs "dret" [v1.val,v4.val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_4" [(@F.value_prim_1 v3).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v4).val] i3))))))))), i2, (@total_spec_error_or_void_2 v8 (@F.native_error_type_0) (first (rest (rest (rest (rest (inputs "spec_object_put_4" [(@F.value_prim_1 v3).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v4).val] i3)))))) (@total_native_error_type_0).2).2⟩
    have d2 : v10.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.spec_object_put_5_1 (@F.out_ter_2 v1 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    exact ⟨(@total_out_void_1 v1 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "spec_object_put_5" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))))).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_has_prop_1_3 (@F.builtin_has_prop_default_0) v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_object_get_prop_2 v2 v3) v4) := ⟨i1, i2, (@total_spec_object_get_prop_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_has_prop_1" [(@F.builtin_has_prop_default_0).val,v2.val,v3.val] i3))))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_object_has_prop_2_1 v4) v5) := ⟨i1, i2, (@total_spec_object_has_prop_2_1 v4 d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 g1 _scope entry _prior => by
    have i3 : (@F.spec_object_has_prop_2_1 (@F.ret_2 .t_full_descriptor v1 v3)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (first (inputs "ret" [v1.val,v3.val] (first (inputs "spec_object_has_prop_2" [(@F.ret_2 .t_full_descriptor v1 v3).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) (@total_value_prim_1 (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 (transfer g1 (alternatives (v3 = (F.full_descriptor_undef_0)) (@F.false_0) (@F.true_0) (@total_false_0).2 (@total_true_0).2))).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_delete_1_4 (@F.builtin_delete_default_0) v2 v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v6) := ⟨i1, i2, (@total_spec_object_get_own_prop_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_delete_1" [(@F.builtin_delete_default_0).val,v2.val,v3.val,v4.val] i3))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_object_delete_2_4 v2 v3 v4 v6) v5) := ⟨i1, i2, (@total_spec_object_delete_2_4 v2 v3 v4 v6 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_delete_1" [(@F.builtin_delete_default_0).val,v2.val,v3.val,v4.val] i3)))) (first (rest (rest (rest (inputs "spec_object_delete_1" [(@F.builtin_delete_default_0).val,v2.val,v3.val,v4.val] i3))))) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _scope entry _prior => by
    have i3 : (@F.spec_object_delete_2_4 v3 v4 v5 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (inputs "ret" [v1.val,(@F.full_descriptor_undef_0).val] (first (rest (rest (rest (inputs "spec_object_delete_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3))))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, noneReady⟩)
  (fun _v0 v1 _v2 v3 v4 _v5 _v6 v7 _g1 g2 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (rest (rest (rest (inputs "object_rem_property" [v1.val,v3.val,v4.val,v7.val] (positive g2)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_delete_2_4 v3 v4 v5 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_error_or_cst_3 v5 (F.native_error_type_0) (F.false_0)) v7) := ⟨(first (inputs "ret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_object_delete_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6)).val] i3))))))), i2, (@total_spec_error_or_cst_3 v5 (@F.native_error_type_0) (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (first (rest (rest (inputs "spec_object_delete_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6)).val] i3)))) (@total_native_error_type_0).2 (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  step

theorem transferFamily14 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family14 cfg g xs) : Transfer g xs :=
  Execution.Family14.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 _v3 v4 v5 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_object_default_value_2_3 v2 v4 (F.other_preftypes_1 v4)) v5) := ⟨i1, i2, (@total_spec_object_default_value_2_3 v2 v4 (@F.other_preftypes_1 v4) (Witness.total v2 rfl) (Witness.total v4 rfl) (@total_other_preftypes_1 v4 (Witness.total v4 rfl)).2).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h1 : Inputs (.expr v0 v1 (F.spec_object_default_value_sub_1_3 v2 (F.method_of_preftype_1 v3) (F.spec_object_default_value_3_2 v2 v4)) v5) := ⟨i1, i2, (@total_spec_object_default_value_sub_1_3 v2 (@F.method_of_preftype_1 v3) (@F.spec_object_default_value_3_2 v2 v4) (Witness.total v2 rfl) (@total_method_of_preftype_1 v3 (Witness.total v3 rfl)).2 (@total_spec_object_default_value_3_2 v2 v4 (Witness.total v2 rfl) (Witness.total v4 rfl)).2).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h1 : Inputs (.expr v0 v1 (F.spec_object_default_value_sub_1_3 v2 (F.method_of_preftype_1 v3) (F.spec_object_default_value_4_0)) v4) := ⟨i1, i2, (@total_spec_object_default_value_sub_1_3 v2 (@F.method_of_preftype_1 v3) (@F.spec_object_default_value_4_0) (Witness.total v2 rfl) (@total_method_of_preftype_1 v3 (Witness.total v3 rfl)).2 (@total_spec_object_default_value_4_0).2).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h1 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v2) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d1 : v2.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_default_value_sub_1_3 v3 v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_get_2 v3 v4) v0) := ⟨i1, i2, (@total_spec_object_get_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "spec_object_default_value_sub_1" [v3.val,v4.val,v5.val] i3)))).2⟩
    have d1 : v0.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_object_default_value_sub_2_3 v3 v0 v5) v6) := ⟨i1, i2, (@total_spec_object_default_value_sub_2_3 v3 v0 v5 (Witness.total v3 rfl) d1 (first (rest (rest (inputs "spec_object_default_value_sub_1" [v3.val,v4.val,v5.val] i3))))).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_default_value_sub_2_3 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v5).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 v5 v6) := ⟨(first (inputs "callable" [v1.val,v4.val,(@F.None_0 .t_call).val] (positive g1))), i2, (first (rest (rest (inputs "spec_object_default_value_sub_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v5.val] i3))))⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 _g2 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_default_value_sub_2_3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))) v6).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v1 v2 (F.spec_call_3 v3 v4 (F.nil_0)) v9) := ⟨(first (inputs "callable" [v1.val,v5.val,(@F.Some_1 .t_call v8).val] (positive g1))), i2, (@total_spec_call_3 v3 (@F.value_object_1 v4) (@F.nil_0 .t_value) (Witness.total v3 rfl) (@total_value_object_1 v4 (Witness.total v4 rfl)).2 (@total_nil_0 .t_value).2).2⟩
    have d3 : v9.val.ok = true := head prior h3
    have h4 : Inputs (.expr v1 v2 (F.spec_object_default_value_sub_3_2 v9 v6) v7) := ⟨(first (inputs "callable" [v1.val,v5.val,(@F.Some_1 .t_call v8).val] (positive g1))), i2, (@total_spec_object_default_value_sub_3_2 v9 v6 d3 (first (rest (rest (inputs "spec_object_default_value_sub_2" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val,v6.val] i3))))).2⟩
    have d4 : v7.val.ok = true := second prior h4
    exact ⟨d4, twoReady h3 h4⟩)
  (fun _v0 v1 _v2 v3 v4 _scope entry _prior => by
    have i3 : (@F.spec_object_default_value_sub_3_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v4)))) v3).val.ok = true := entry.2.2
    exact ⟨(first (inputs "spec_object_default_value_sub_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v4)))).val,v3.val] i3)), noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_default_value_sub_3_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 v4 v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_object_default_value_sub_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))), i2, (first (rest (inputs "spec_object_default_value_sub_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 v3 v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v7) := ⟨i1, i2, (@total_spec_object_get_own_prop_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_define_own_prop_1" [(@F.builtin_define_own_prop_default_0).val,v2.val,v3.val,v4.val,v5.val] i3))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_2_5 v2 v3 v4 v5 v7) v6) := ⟨i1, i2, (@total_spec_object_define_own_prop_2_5 v2 v3 v4 v5 v7 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_define_own_prop_1" [(@F.builtin_define_own_prop_default_0).val,v2.val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_1" [(@F.builtin_define_own_prop_default_0).val,v2.val,v3.val,v4.val,v5.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_1" [(@F.builtin_define_own_prop_default_0).val,v2.val,v3.val,v4.val,v5.val] i3)))))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_2_5 v3 v4 v5 v6 (@F.ret_2 .t_full_descriptor v1 v7)).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_3_6 v3 v4 v5 v6 v7 v8) v9) := ⟨(first (inputs "object_extensible" [v1.val,v3.val,v8.val] (positive g1))), i2, (@total_spec_object_define_own_prop_3_6 v3 v4 v5 v6 v7 v8 (Witness.total v3 rfl) (first (rest (inputs "spec_object_define_own_prop_2" [v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v1 v7).val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_2" [v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v1 v7).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_2" [v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v1 v7).val] i3))))) (first (rest (inputs "ret" [v1.val,v7.val] (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_2" [v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v1 v7).val] i3))))))))) (first (rest (rest (inputs "object_extensible" [v1.val,v3.val,v8.val] (positive g1)))))).2⟩
    have d2 : v9.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_3_6 v2 v3 v4 v5 (@F.full_descriptor_undef_0) (@F.false_0)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v5) v6) := ⟨i1, i2, (@total_spec_object_define_own_prop_reject_1 v5 (first (rest (rest (rest (inputs "spec_object_define_own_prop_3" [v2.val,v3.val,v4.val,v5.val,(@F.full_descriptor_undef_0).val,(@F.false_0).val] i3)))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 v2 v3 _v4 _v5 v6 v7 _g1 g2 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v2.val,v3.val,v6.val,v7.val] (positive g2))))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, noneReady⟩)
  (fun v0 _v1 _v2 _v3 _v4 _v5 _v6 _v7 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_3_6 v2 v3 v5 v6 (@F.full_descriptor_some_1 v4) v8).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_4_5 v2 v3 v4 v5 v6) v7) := ⟨i1, i2, (@total_spec_object_define_own_prop_4_5 v2 v3 v4 v5 v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_3" [v2.val,v3.val,v5.val,v6.val,(@F.full_descriptor_some_1 v4).val,v8.val] i3))) (first (inputs "full_descriptor_some" [v4.val] (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_3" [v2.val,v3.val,v5.val,v6.val,(@F.full_descriptor_some_1 v4).val,v8.val] i3)))))))) (first (rest (rest (inputs "spec_object_define_own_prop_3" [v2.val,v3.val,v5.val,v6.val,(@F.full_descriptor_some_1 v4).val,v8.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_3" [v2.val,v3.val,v5.val,v6.val,(@F.full_descriptor_some_1 v4).val,v8.val] i3)))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_4_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := ⟨i1, i2, (@total_spec_object_define_own_prop_reject_1 v6 (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_4_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_5_5 v2 v3 v4 v5 v6) v7) := ⟨i1, i2, (@total_spec_object_define_own_prop_5_5 v2 v3 v4 v5 v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_5_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6) v7) := ⟨i1, i2, (@total_spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (inputs "descriptor_is_generic" [v5.val] (positive g1))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _gextra1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_5_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_6a_5 v2 v3 v4 v5 v6) v7) := ⟨i1, i2, (@total_spec_object_define_own_prop_6a_5 v2 v3 v4 v5 v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_6a_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := ⟨i1, i2, (@total_spec_object_define_own_prop_reject_1 v6 (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_6a" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 _g2 g3 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_6a_5 v3 v4 v5 v7 v8).val.ok = true := entry.2.2
    have h4 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_write_5 v3 v4 v6 v7 v8) v9) := ⟨(first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,v4.val,v6.val,v1.val] (positive g3))))))), i2, (@total_spec_object_define_own_prop_write_5 v3 v4 v6 v7 v8 (Witness.total v3 rfl) (first (rest (rest (inputs "object_set_property" [v0.val,v3.val,v4.val,v6.val,v1.val] (positive g3))))) (first (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,v4.val,v6.val,v1.val] (positive g3)))))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_6a" [v3.val,v4.val,v5.val,v7.val,v8.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_6a" [v3.val,v4.val,v5.val,v7.val,v8.val] i3))))))).2⟩
    have d4 : v9.val.ok = true := head prior h4
    exact ⟨d4, oneReady h4⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_5_5 v2 v3 (@F.attributes_data_of_1 v4) v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_6b_5 v2 v3 v4 v5 v6) v7) := ⟨i1, i2, (@total_spec_object_define_own_prop_6b_5 v2 v3 (@F.attributes_data_of_1 v4) v5 v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val] i3)))) (first (inputs "descriptor_is_data" [v5.val] (positive g1))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_6b_5 v2 v3 (@F.attributes_data_of_1 v4) v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := ⟨i1, i2, (@total_spec_object_define_own_prop_reject_1 v6 (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_6b" [v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_6b_5 v2 v3 (@F.attributes_data_of_1 v4) v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6) v7) := ⟨i1, i2, (@total_spec_object_define_own_prop_write_5 v2 v3 (@F.attributes_data_of_1 v4) v5 v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_6b" [v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_6b" [v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_6b" [v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_6b" [v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  step

theorem transferFamily15 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family15 cfg g xs) : Transfer g xs :=
  Execution.Family15.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_5_5 v2 v3 (@F.attributes_accessor_of_1 v4) v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_6c_5 v2 v3 v4 v5 v6) v7) := ⟨i1, i2, (@total_spec_object_define_own_prop_6c_5 v2 v3 (@F.attributes_accessor_of_1 v4) v5 v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val] i3)))) (first (inputs "descriptor_is_accessor" [v5.val] (positive g1))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_6c_5 v2 v3 (@F.attributes_accessor_of_1 v4) v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := ⟨i1, i2, (@total_spec_object_define_own_prop_reject_1 v6 (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_6c" [v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_6c_5 v2 v3 (@F.attributes_accessor_of_1 v4) v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6) v7) := ⟨i1, i2, (@total_spec_object_define_own_prop_write_5 v2 v3 (@F.attributes_accessor_of_1 v4) v5 v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_6c" [v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_6c" [v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_6c" [v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_6c" [v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 v3 v4 _v5 _v6 _v7 v8 _g1 g2 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,v4.val,v8.val,v1.val] (positive g2))))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_reject_1 v2).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_error_or_cst_3 v2 (F.native_error_type_0) (F.false_0)) v3) := ⟨i1, i2, (@total_spec_error_or_cst_3 v2 (@F.native_error_type_0) (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (first (inputs "spec_object_define_own_prop_reject" [v2.val] i3)) (@total_native_error_type_0).2 (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2⟩
    have d1 : v3.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_array_0) v2 v4 v3 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 (F.lit27)) v7) := ⟨i1, i2, (@total_spec_object_get_own_prop_2 v2 (@F.lit27) (Witness.total v2 rfl) (@total_lit27).2).2⟩
    have d1 : v7.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_array_2_5 v2 v4 v3 v5 v7) v6) := ⟨i1, i2, (@total_spec_object_define_own_prop_array_2_5 v2 v4 v3 v5 v7 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_define_own_prop_1" [(@F.builtin_define_own_prop_array_0).val,v2.val,v4.val,v3.val,v5.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_1" [(@F.builtin_define_own_prop_array_0).val,v2.val,v4.val,v3.val,v5.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_1" [(@F.builtin_define_own_prop_array_0).val,v2.val,v4.val,v3.val,v5.val] i3)))))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_2_5 v3 v5 v4 v6 (@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_array_2_1_6 v3 v5 v4 v6 v8 v9) v7) := ⟨(first (inputs "specret_val" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))))))), i2, (@total_spec_object_define_own_prop_array_2_1_6 v3 v5 v4 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9 (Witness.total v3 rfl) (first (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))) (SiteModel.Rep.clean (description (@F.attributes_data_of_1 v8) (Stored.attrFits (@F.attributes_data_of_1 v8) (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v8).val] (first (rest (inputs "specret_val" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))))))))))))) (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeData v8 (Stored.dataFits v8 (first (inputs "attributes_data_of" [v8.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v8).val] (first (rest (inputs "specret_val" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))))))))))))); exact (@total_attributes_data_value_1 v8 (first (inputs "attributes_data_of" [v8.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v8).val] (first (rest (inputs "specret_val" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))))))))))) w_0_0 w_0_1 w_0_2 w_0_3 w_0_4).2))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _v7 v8 v9 v10 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_2_1_6 v2 v4 v3 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)) v6).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v0 v1 (F.spec_to_uint32_1 v6) v8) := ⟨i1, i2, (@total_spec_to_uint32_1 v6 (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_2_1" [v2.val,v4.val,v3.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v6.val] i3)))))))).2⟩
    have d2 : v8.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_3_4_6 v2 v4 v3 v5 v10 v8) v9) := ⟨i1, i2, (@total_spec_object_define_own_prop_array_branch_3_4_6 v2 v4 v3 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)) v8 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_array_2_1" [v2.val,v4.val,v3.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v6.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_2_1" [v2.val,v4.val,v3.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v6.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_2_1" [v2.val,v4.val,v3.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_2_1" [v2.val,v4.val,v3.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v6.val] i3)))))) d2).2⟩
    have d3 : v9.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_branch_3_4_6 v2 (@F.lit27) v3 v4 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) (@F.ret_2 .t_int v0 v5)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_array_3_5 v2 v3 v4 v7 v5) v6) := ⟨i1, i2, (@total_spec_object_define_own_prop_array_3_5 v2 v3 v4 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) v5 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,(@F.lit27).val,v3.val,v4.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,(@F.ret_2 .t_int v0 v5).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,(@F.lit27).val,v3.val,v4.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,(@F.ret_2 .t_int v0 v5).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,(@F.lit27).val,v3.val,v4.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,(@F.ret_2 .t_int v0 v5).val] i3)))))) (first (rest (inputs "ret" [v0.val,v5.val] (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,(@F.lit27).val,v3.val,v4.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,(@F.ret_2 .t_int v0 v5).val] i3))))))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_branch_3_4_6 v2 v3 v4 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) (@F.ret_2 .t_int v0 v6)).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_4_5_6 v2 v3 v4 v5 v8 v6) v7) := ⟨i1, i2, (@total_spec_object_define_own_prop_array_branch_4_5_6 v2 v3 v4 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.ret_2 .t_int v0 v6).val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.ret_2 .t_int v0 v6).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.ret_2 .t_int v0 v6).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.ret_2 .t_int v0 v6).val] i3)))))) (first (rest (inputs "ret" [v0.val,v6.val] (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.ret_2 .t_int v0 v6).val] i3))))))))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_branch_4_5_6 v2 v3 v4 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) v6).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_to_uint32_1 v3) v9) := ⟨i1, i2, (@total_spec_to_uint32_1 (@F.value_prim_1 (@F.prim_string_1 v3)) (@total_value_prim_1 (@F.prim_string_1 v3) (@total_prim_string_1 v3 (first (rest (inputs "spec_object_define_own_prop_array_branch_4_5" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v6.val] i3)))).2).2).2⟩
    have d1 : v9.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_4_5_a_7 v2 v3 v9 v4 v5 v7 v6) v8) := ⟨i1, i2, (@total_spec_object_define_own_prop_array_branch_4_5_a_7 v2 v3 v9 v4 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_array_branch_4_5" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v6.val] i3))) d1 (first (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v6.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v6.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v6.val] i3)))))))).2⟩
    have d2 : v8.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_branch_4_5_a_7 v3 v4 (@F.ret_2 .t_int v1 v5) v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)) v9).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_to_string_1 (F.JsNumber_of_int_1 v5)) v6) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3)))))), i2, (@total_spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v5))) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v5)) (primNumber (@F.JsNumber_of_int_1 v5) (numberOfInt v5 (Stored.integerFits v5 (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3))))))))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_array_branch_4_5_b_8 v3 v4 v5 v6 v7 v8 v10 v9) v11) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3)))))), i2, (@total_spec_object_define_own_prop_array_branch_4_5_b_8 v3 v4 v5 v6 v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)) v9 (Witness.total v3 rfl) (first (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3))) (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3))))))) d1 (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3))))))) (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3))))))))).2⟩
    have d2 : v11.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_branch_4_5_b_8 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))) v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)) v10).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_array_4a_6 v3 v4 v7 v8 v9 v10) v11) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3))))))), i2, (@total_spec_object_define_own_prop_array_4a_6 v3 v4 v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)) v10 (Witness.total v3 rfl) (first (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3))))))) (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3)))))))) (first (rest (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3)))))))))).2⟩
    have d2 : v11.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_branch_4_5_b_8 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))) v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)) v10).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_array_5_4 v3 v4 v7 v8) v11) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3))))))), i2, (@total_spec_object_define_own_prop_array_5_4 v3 v4 v7 v8 (Witness.total v3 rfl) (first (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3)))))))).2⟩
    have d2 : v11.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_4a_6 v2 v3 v4 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)) v7).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_to_uint32_1 v3) v8) := ⟨i1, i2, (@total_spec_to_uint32_1 (@F.value_prim_1 (@F.prim_string_1 v3)) (@total_value_prim_1 (@F.prim_string_1 v3) (@total_prim_string_1 v3 (first (rest (inputs "spec_object_define_own_prop_array_4a" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)).val,v7.val] i3)))).2).2).2⟩
    have d1 : v8.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_array_4b_7 v2 v3 v8 v4 v5 v6 v7) v9) := ⟨i1, i2, (@total_spec_object_define_own_prop_array_4b_7 v2 v3 v8 v4 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)) v7 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_array_4a" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)).val,v7.val] i3))) d1 (first (rest (rest (inputs "spec_object_define_own_prop_array_4a" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)).val,v7.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_4a" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)).val,v7.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4a" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)).val,v7.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4a" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)).val,v7.val] i3)))))))).2⟩
    have d2 : v9.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_4b_7 v3 v4 (@F.ret_2 .t_int v1 v5) v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_reject_1 v7) v10) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))), i2, (@total_spec_object_define_own_prop_reject_1 v7 (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))))).2⟩
    have d2 : v10.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_4b_7 v3 v4 (@F.ret_2 .t_int v1 v5) v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v3 v4 v6 (F.false_0)) v10) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))), i2, (@total_spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v3 v4 v6 (@F.false_0) (@total_builtin_define_own_prop_default_0).2 (Witness.total v3 rfl) (first (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))) (@total_false_0).2).2⟩
    have d2 : v10.val.ok = true := head prior h2
    have h3 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_array_4c_7 v3 v5 v6 v7 v9 v8 v10) v11) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))), i2, (@total_spec_object_define_own_prop_array_4c_7 v3 v5 v6 v7 v9 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v10 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))) (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))))) d2).2⟩
    have d3 : v11.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_4c_7 v3 v4 v5 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_reject_1 v6) v9) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4c" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))))), i2, (@total_spec_object_define_own_prop_reject_1 v6 (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_4c" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))).2⟩
    have d1 : v9.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 g1 g2 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_4c_7 v3 v4 v5 v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v3 (F.lit27) v6 (F.false_0)) v10) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4c" [v3.val,v4.val,v5.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))))), i2, (@total_spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v3 (@F.lit27) v6 (@F.false_0) (@total_builtin_define_own_prop_default_0).2 (Witness.total v3 rfl) (@total_lit27).2 (transfer g2 (updateValue (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)) (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v4 (@F.sym45))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4c" [v3.val,v4.val,v5.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v4 (@F.sym45)))) (primNumber (@F.JsNumber_of_int_1 (@F.sym40 v4 (@F.sym45))) (numberOfInt (@F.sym40 v4 (@F.sym45)) (plusRep v4 (@F.sym45) (Stored.integerFits v4 (first (rest (inputs "<=" [v8.val,v4.val] (positive g1))))) (oneRep)))))).2) (@total_false_0).2).2⟩
    have d3 : v10.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 v7 v8 _g1 _scope entry _prior => by
    have i3 : (@F.spec_object_define_own_prop_array_4c_7 v3 v4 v5 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    exact ⟨(first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4c" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))), noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_5_4 v2 v3 v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 v3 v4 v5) v6) := ⟨i1, i2, (@total_spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 v3 v4 v5 (@total_builtin_define_own_prop_default_0).2 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_array_5" [v2.val,v3.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_5" [v2.val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_5" [v2.val,v3.val,v4.val,v5.val] i3)))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3_5 v2 v3 v4 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) v5).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v3 v4) v6) := ⟨i1, i2, (@total_spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 (@F.lit27) v3 v4 (@total_builtin_define_own_prop_default_0).2 (Witness.total v2 rfl) (@total_lit27).2 (first (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v3.val,v4.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v5.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v3.val,v4.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v5.val] i3))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3_5 v2 v5 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) v8).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v0 v1 (F.spec_to_uint32_1 v3) v4) := ⟨i1, i2, (@total_spec_to_uint32_1 v3 (first (inputs "Some" [v3.val] (transfer g1.symm (by obtain ⟨w_0_0, w_0_1⟩ := shapeDesc v5 (Stored.fieldsFits v5 (first (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3)))); exact (@total_descriptor_value_1 v5 (first (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3))) w_0_0 w_0_1).2))))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_array_3c_7 v2 v3 v4 v5 v6 v7 v8) v9) := ⟨i1, i2, (@total_spec_object_define_own_prop_array_3c_7 v2 v3 v4 v5 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) v8 (Witness.total v2 rfl) (first (inputs "Some" [v3.val] (transfer g1.symm (by obtain ⟨w_0_0, w_0_1⟩ := shapeDesc v5 (Stored.fieldsFits v5 (first (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3)))); exact (@total_descriptor_value_1 v5 (first (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3))) w_0_0 w_0_1).2)))) d2 (first (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3))))))).2⟩
    have d3 : v9.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3c_7 v3 v4 (@F.ret_2 .t_int v1 v5) v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_to_number_1 v4) v11) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_3c" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))), i2, (@total_spec_to_number_1 v4 (first (rest (inputs "spec_object_define_own_prop_array_3c" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))).2⟩
    have d1 : v11.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_array_3d_e_7 v3 v11 v5 v6 v7 v8 v9) v10) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_3c" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))), i2, (@total_spec_object_define_own_prop_array_3d_e_7 v3 v11 v5 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9 (Witness.total v3 rfl) d1 (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_3c" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3c" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3c" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3c" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))))) (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3c" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))))))).2⟩
    have d2 : v10.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  step

end JsProof.JSCert.Typed.Total.Site.Visible
