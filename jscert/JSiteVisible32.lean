import JSiteVisible

namespace JsProof.JSCert.Typed.Total.Site.Visible
open Concrete Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily32 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family32 cfg g xs) : Transfer g xs :=
  Execution.Family32.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_pop_3_nonempty_3_3 v3 (@F.value_prim_1 (@F.prim_string_1 v4)) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_delete_1_4 (F.builtin_delete_default_0) v3 v4 (F.throw_true_0)) v7) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))), i2, (@total_spec_object_delete_1_4 (@F.builtin_delete_default_0) v3 v4 (@F.throw_true_0) (@total_builtin_delete_default_0).2 (Witness.total v3 rfl) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))))) (@total_throw_true_0).2).2⟩
    have d1 : v7.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_4_4 v3 v4 v5 v7) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))), i2, (@total_spec_call_array_proto_pop_3_nonempty_4_4 v3 (@F.value_prim_1 (@F.prim_string_1 v4)) v5 v7 (Witness.total v3 rfl) (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))) (first (inputs "resvalue_value" [v5.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v5).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))))))))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _gextra1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_pop_3_nonempty_4_4 v3 v4 v5 (@F.out_ter_2 v1 v8)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_put_4 v3 (F.lit27) v4 (F.throw_true_0)) v7) := ⟨(first (inputs "out_ter" [v1.val,v8.val] (first (rest (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_4" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 v8).val] i3))))))), i2, (@total_spec_object_put_4 v3 (@F.lit27) v4 (@F.throw_true_0) (Witness.total v3 rfl) (@total_lit27).2 (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_4" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 v8).val] i3))) (@total_throw_true_0).2).2⟩
    have d1 : v7.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_5_2 v5 v7) v6) := ⟨(first (inputs "out_ter" [v1.val,v8.val] (first (rest (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_4" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 v8).val] i3))))))), i2, (@total_spec_call_array_proto_pop_3_nonempty_5_2 v5 v7 (first (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_4" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 v8).val] i3)))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _gextra1 _scope entry _prior => by
    have i3 : (@F.spec_call_array_proto_pop_3_nonempty_5_2 v3 (@F.out_ter_2 v1 v4)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "out_ter" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_5" [v3.val,(@F.out_ter_2 v1 v4).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (inputs "spec_call_array_proto_pop_3_nonempty_5" [v3.val,(@F.out_ter_2 v1 v4).val] i3))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_array_proto_push_0) v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_object_1 v2) v5) := ⟨i1, i2, (@total_spec_to_object_1 v2 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_push_0).val,v2.val,v3.val] i3)))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_array_proto_push_1_2 v5 v3) v4) := ⟨i1, i2, (@total_spec_call_array_proto_push_1_2 v5 v3 d1 (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_push_0).val,v2.val,v3.val] i3))))).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_push_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_push_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))), i2, (@total_spec_object_get_2 v3 (@F.lit27) (Witness.total v3 rfl) (@total_lit27).2).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_call_array_proto_push_2_3 v3 v4 v6) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_push_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))), i2, (@total_spec_call_array_proto_push_2_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "spec_call_array_proto_push_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3))) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_push_2_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_to_uint32_1 v5) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_push_2" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))), i2, (@total_spec_to_uint32_1 v5 (first (inputs "resvalue_value" [v5.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v5).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_push_2" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_call_array_proto_push_3_3 v3 v4 v6) v7) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_push_2" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))), i2, (@total_spec_call_array_proto_push_3_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "spec_call_array_proto_push_2" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))) d1).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_push_3_3 v3 v4 (@F.ret_2 .t_int v1 v5)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_call_array_proto_push_4_3 v3 v4 v5) v6) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_call_array_proto_push_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))), i2, (@total_spec_call_array_proto_push_4_3 v3 v4 v5 (Witness.total v3 rfl) (first (rest (inputs "spec_call_array_proto_push_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3))) (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_call_array_proto_push_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_push_4_3 v2 (@F.nil_0 .t_value) v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_call_array_proto_push_5_2 v2 (F.JsNumber_of_int_1 v3)) v4) := ⟨i1, i2, (@total_spec_call_array_proto_push_5_2 v2 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3))) (Witness.total v2 rfl) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v3)) (primNumber (@F.JsNumber_of_int_1 v3) (numberOfInt v3 (Stored.integerFits v3 (first (rest (rest (inputs "spec_call_array_proto_push_4" [v2.val,(@F.nil_0 .t_value).val,v3.val] i3)))))))))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_push_4_3 v2 (@F.sym47 .t_value v3 v4) v5).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_call_array_proto_push_4_nonempty_1_4 v2 v4 v5 v3) v6) := ⟨i1, i2, (@total_spec_call_array_proto_push_4_nonempty_1_4 v2 v4 v5 v3 (Witness.total v2 rfl) (first (rest (inputs "::" [v3.val,v4.val] (first (rest (inputs "spec_call_array_proto_push_4" [v2.val,(@F.sym47 .t_value v3 v4).val,v5.val] i3)))))) (first (rest (rest (inputs "spec_call_array_proto_push_4" [v2.val,(@F.sym47 .t_value v3 v4).val,v5.val] i3)))) (first (inputs "::" [v3.val,v4.val] (first (rest (inputs "spec_call_array_proto_push_4" [v2.val,(@F.sym47 .t_value v3 v4).val,v5.val] i3)))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_push_4_nonempty_1_4 v2 v4 v5 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_string_1 (F.JsNumber_of_int_1 v5)) v7) := ⟨i1, i2, (@total_spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v5))) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v5)) (primNumber (@F.JsNumber_of_int_1 v5) (numberOfInt v5 (Stored.integerFits v5 (first (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_1" [v2.val,v4.val,v5.val,v3.val] i3)))))))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_array_proto_push_4_nonempty_2_5 v2 v4 v5 v3 v7) v6) := ⟨i1, i2, (@total_spec_call_array_proto_push_4_nonempty_2_5 v2 v4 v5 v3 v7 (Witness.total v2 rfl) (first (rest (inputs "spec_call_array_proto_push_4_nonempty_1" [v2.val,v4.val,v5.val,v3.val] i3))) (first (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_1" [v2.val,v4.val,v5.val,v3.val] i3)))) (first (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_1" [v2.val,v4.val,v5.val,v3.val] i3))))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_push_4_nonempty_2_5 v3 v6 v7 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_put_4 v3 v4 v5 (F.throw_true_0)) v9) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))), i2, (@total_spec_object_put_4 v3 v4 v5 (@F.throw_true_0) (Witness.total v3 rfl) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))))))))) (first (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))) (@total_throw_true_0).2).2⟩
    have d1 : v9.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_call_array_proto_push_4_nonempty_3_5 v3 v6 v7 v5 v9) v8) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))), i2, (@total_spec_call_array_proto_push_4_nonempty_3_5 v3 v6 v7 v5 v9 (Witness.total v3 rfl) (first (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))) (first (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))) (first (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))) d1).2⟩
    have d2 : v8.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _gextra1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_push_4_nonempty_3_5 v3 v5 v6 v4 (@F.out_ter_2 v1 v8)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_call_array_proto_push_4_3 v3 v5 (F.sym40 v6 (F.sym45))) v7) := ⟨(first (inputs "out_ter" [v1.val,v8.val] (first (rest (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_3" [v3.val,v5.val,v6.val,v4.val,(@F.out_ter_2 v1 v8).val] i3)))))))), i2, (@total_spec_call_array_proto_push_4_3 v3 v5 (@F.sym40 v6 (@F.sym45)) (Witness.total v3 rfl) (first (rest (inputs "spec_call_array_proto_push_4_nonempty_3" [v3.val,v5.val,v6.val,v4.val,(@F.out_ter_2 v1 v8).val] i3))) (SiteModel.Rep.clean (plusRep v6 (@F.sym45) (Stored.integerFits v6 (first (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_3" [v3.val,v5.val,v6.val,v4.val,(@F.out_ter_2 v1 v8).val] i3))))) (oneRep)))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_push_5_2 v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_put_4 v2 (F.lit27) v3 (F.throw_true_0)) v5) := ⟨i1, i2, (@total_spec_object_put_4 v2 (@F.lit27) v3 (@F.throw_true_0) (Witness.total v2 rfl) (@total_lit27).2 (first (rest (inputs "spec_call_array_proto_push_5" [v2.val,v3.val] i3))) (@total_throw_true_0).2).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_array_proto_push_6_2 v3 v5) v4) := ⟨i1, i2, (@total_spec_call_array_proto_push_6_2 v3 v5 (first (rest (inputs "spec_call_array_proto_push_5" [v2.val,v3.val] i3))) d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _gextra1 _scope entry _prior => by
    have i3 : (@F.spec_call_array_proto_push_6_2 v3 (@F.out_ter_2 v1 v4)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "out_ter" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_push_6" [v3.val,(@F.out_ter_2 v1 v4).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (inputs "spec_call_array_proto_push_6" [v3.val,(@F.out_ter_2 v1 v4).val] i3))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _v6 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_to_string_1 v5) v4) := ⟨i1, i2, (@total_spec_to_string_1 v5 (first (inputs "::" [v5.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v2.val,(@F.sym47 .t_value v5 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v1 (F.spec_call_string_non_empty_1 v4) v3) := ⟨i1, i2, (@total_spec_call_string_non_empty_1 v4 d2).2⟩
    have d3 : v3.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.spec_call_string_non_empty_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))))).val.ok = true := entry.2.2
    exact ⟨(first (inputs "spec_call_string_non_empty" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))))).val] i3)), noneReady⟩)
  (fun v0 _v1 _v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit1)) (@total_prim_string_1 (@F.lit1) (@total_lit1).2).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _g1 g2 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h3 : Inputs (.expr v0 v1 (F.spec_construct_string_1_1 v2) v4) := ⟨i1, i2, (@total_spec_construct_string_1_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v3.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g2))))))).2⟩
    have d3 : v4.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 v2 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h1 : Inputs (.expr v0 v1 (F.spec_construct_string_2_1 (F.out_ter_2 v0 (F.lit1))) v2) := ⟨i1, i2, (@total_spec_construct_string_2_1 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))) (@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit1)) (@total_prim_string_1 (@F.lit1) (@total_lit1).2).2).2).2).2).2).2⟩
    have d1 : v2.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_string_1_1 v2).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_string_1 v2) v3) := ⟨i1, i2, (@total_spec_to_string_1 v2 (first (inputs "spec_construct_string_1" [v2.val] i3))).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_construct_string_2_1 v3) v4) := ⟨i1, i2, (@total_spec_construct_string_2_1 v3 d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 _v1 v2 v3 _v4 v5 v6 _v7 _g1 _g2 _g3 _g4 _g5 _g6 g7 _gextra1 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) (first (rest (rest (rest (rest (inputs "object_set_property" [v2.val,v5.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))))).val,v3.val] (positive g7))))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)) (@total_resvalue_value_1 (@F.value_object_1 v5) (@total_value_object_1 v5 (Witness.total v5 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_string_proto_to_string_0) v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_string_proto_value_of_0) v2 v3) v4) := ⟨i1, i2, (@total_spec_call_prealloc_3 (@F.prealloc_string_proto_value_of_0) v2 v3 (@total_prealloc_string_proto_value_of_0).2 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_string_proto_to_string_0).val,v2.val,v3.val] i3))) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_string_proto_to_string_0).val,v2.val,v3.val] i3))))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 v2 _v3 g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v2)) i1 (@total_res_normal_1 (@F.resvalue_value_1 v2) (@total_resvalue_value_1 v2 (first (inputs "type_of" [v2.val] (transfer g1 (@total_type_string_0).2)))).2).2).2, noneReady⟩)
  (fun v0 _v1 v2 v3 _v4 _g1 g2 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "object_prim_value" [v0.val,v2.val,v3.val] (positive g2))) (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (rest (rest (inputs "object_prim_value" [v0.val,v2.val,v3.val] (positive g2)))))).2).2).2, noneReady⟩)
  step

theorem transferFamily33 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family33 cfg g xs) : Transfer g xs :=
  Execution.Family33.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 _v2 _v3 v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _g2 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h3 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d3 : v4.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 v2 v3 _v4 v5 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_to_boolean_1 v2) v3) := ⟨i1, i2, (@total_spec_to_boolean_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_to_boolean_1 v2) v4) := ⟨i1, i2, (@total_spec_to_boolean_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v1 (F.spec_construct_bool_1_1 v4) v3) := ⟨i1, i2, (@total_spec_construct_bool_1_1 v4 d2).2⟩
    have d3 : v3.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 _v5 _v6 g1 _scope entry _prior => by
    have i3 : (@F.spec_construct_bool_1_1 (@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v1))) (first (rest (inputs "," [v1.val,v3.val] (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v4 (Stored.stateFits v4 (first (inputs "out_ter" [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3))))); exact (@total_object_alloc_2 v4 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2))) (first (inputs "out_ter" [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3)))) (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2).2 (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v2)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))).val] (first (rest (inputs "out_ter" [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3))))))))) (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v1)) (@total_resvalue_value_1 (@F.value_object_1 v1) (@total_value_object_1 v1 (Witness.total v1 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 _v1 v2 _v3 v4 v6 g1 g2 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (first (rest (inputs "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 v6).val] (positive g1)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 (transfer g2 (by obtain ⟨w_0_0, w_0_1⟩ := shapeBool v6 (Stored.boolFits v6 (first (inputs "prim_bool" [v6.val] (first (rest (rest (rest (inputs "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 v6).val] (positive g1))))))))); exact (@total_convert_bool_to_string_1 v6 (first (inputs "prim_bool" [v6.val] (first (rest (rest (rest (inputs "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 v6).val] (positive g1)))))))) w_0_0 w_0_1).2))).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 _v3 v4 g1 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (first (rest (inputs "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 v4).val] (positive g1)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) (@total_value_prim_1 (@F.prim_bool_1 v4) (first (rest (rest (rest (inputs "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 v4).val] (positive g1))))))).2).2).2).2, noneReady⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 _v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))) (@total_value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)) (@total_prim_number_1 (@F.JsNumber_zero_0) (@total_JsNumber_zero_0).2).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 _v4 v5 _g1 g2 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h3 : Inputs (.expr v0 v1 (F.spec_to_number_1 v2) v3) := ⟨i1, i2, (@total_spec_to_number_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g2))))))).2⟩
    have d3 : v3.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 v2 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h1 : Inputs (.expr v0 v1 (F.spec_construct_number_1_1 (F.out_ter_2 v0 (F.JsNumber_zero_0))) v2) := ⟨i1, i2, (@total_spec_construct_number_1_1 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)))))) (@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))) (@total_value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)) (@total_prim_number_1 (@F.JsNumber_zero_0) (@total_JsNumber_zero_0).2).2).2).2).2).2).2⟩
    have d1 : v2.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 g2 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h3 : Inputs (.expr v0 v1 (F.spec_to_number_1 v2) v4) := ⟨i1, i2, (@total_spec_to_number_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g2))))))).2⟩
    have d3 : v4.val.ok = true := head prior h3
    have h4 : Inputs (.expr v0 v1 (F.spec_construct_number_1_1 v4) v3) := ⟨i1, i2, (@total_spec_construct_number_1_1 v4 d3).2⟩
    have d4 : v3.val.ok = true := second prior h4
    exact ⟨d4, twoReady h3 h4⟩)
  (fun _v0 v1 _v2 v3 _v4 v5 v6 g1 _scope entry _prior => by
    have i3 : (@F.spec_construct_number_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) (first (rest (inputs "," [v5.val,v3.val] (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v1 (Stored.stateFits v1 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))))); exact (@total_object_alloc_2 v1 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v6))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3)))) (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v6)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2).2 (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v6)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))))))))) (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)) (@total_resvalue_value_1 (@F.value_object_1 v5) (@total_value_object_1 v5 (Witness.total v5 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 _v1 v2 _v3 v4 g1 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) (first (rest (inputs "value_viewable_as" [(@F.lit11).val,v0.val,v2.val,(@F.prim_number_1 v4).val] (positive g1)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)) (@total_value_prim_1 (@F.prim_number_1 v4) (first (rest (rest (rest (inputs "value_viewable_as" [(@F.lit11).val,v0.val,v2.val,(@F.prim_number_1 v4).val] (positive g1))))))).2).2).2).2, noneReady⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h1 : Inputs (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_native_error_proto_1 v2) (F.undef_0)) v3) := ⟨i1, i2, (@total_spec_build_error_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v2))) (@F.value_prim_1 (@F.undef_0)) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v2)) (Stored.safeErrorProto v2 (Witness.total v2 rfl)).2).2 (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1_1 v3) v4) := ⟨i1, i2, (@total_spec_error_1_1 v3 d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.spec_error_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_throw_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_error_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))) (@total_res_throw_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 _v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h1 : Inputs (.expr v0 v1 (F.spec_error_1 v2) v4) := ⟨i1, i2, (@total_spec_error_1 v2 (Witness.total v2 rfl)).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 v2 v3 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_error_or_cst_3 (@F.false_0) v2 v3).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) i1 (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (rest (rest (inputs "spec_error_or_cst" [(@F.false_0).val,v2.val,v3.val] i3))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h1 : Inputs (.expr v0 v1 (F.spec_error_1 v2) v3) := ⟨i1, i2, (@total_spec_error_1 v2 (Witness.total v2 rfl)).2⟩
    have d1 : v3.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 _v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_void_1 v0 i1).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 g2 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_build_error_2 v3 v4).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v6 v1 (F.spec_build_error_1_2 v5 v4) v7) := ⟨(first (rest (inputs "," [v5.val,v6.val] (transfer g2 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v2 i1 (transfer g1 (@total_object_new_2 v3 (@F.lit9) (first (inputs "spec_build_error" [v3.val,v4.val] i3)) (@total_lit9).2).2) w_0_0 w_0_1 w_0_2 w_0_3).2))))), i2, (@total_spec_build_error_1_2 v5 v4 (Witness.total v5 rfl) (first (rest (inputs "spec_build_error" [v3.val,v4.val] i3)))).2⟩
    have d3 : v7.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 _v1 v2 _v3 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) (@total_resvalue_value_1 (@F.value_object_1 v2) (@total_value_object_1 v2 (Witness.total v2 rfl)).2).2).2).2, noneReady⟩)
  step

theorem transferFamily34 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family34 cfg g xs) : Transfer g xs :=
  Execution.Family34.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_build_error_1_2 v2 v3).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_to_string_1 v3) v4) := ⟨i1, i2, (@total_spec_to_string_1 v3 (first (rest (inputs "spec_build_error_1" [v2.val,v3.val] i3)))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v1 (F.spec_build_error_2_2 v2 v4) v5) := ⟨i1, i2, (@total_spec_build_error_2_2 v2 v4 (Witness.total v2 rfl) d2).2⟩
    have d3 : v5.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 _v3 v4 v5 g1 _scope _entry _prior => by
    exact ⟨(@total_out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) (first (rest (rest (rest (rest (inputs "object_set_property" [v1.val,v4.val,(@F.lit28).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0))).val,v2.val] (positive g1))))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)) (@total_resvalue_value_1 (@F.value_object_1 v4) (@total_value_object_1 v4 (Witness.total v4 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 _v4 v5 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_error_proto_0) v2) v3) := ⟨i1, i2, (@total_spec_build_error_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0))) v2 (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0)) (@total_prealloc_error_proto_0).2).2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_error_proto_0) v2) v3) := ⟨i1, i2, (@total_spec_build_error_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0))) v2 (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0)) (@total_prealloc_error_proto_0).2).2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v4.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_error_proto_to_string_0) v3 v2).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_call_error_proto_to_string_1_1 v3) v4) := ⟨i1, i2, (@total_spec_call_error_proto_to_string_1_1 v3 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_error_proto_to_string_0).val,v3.val,v2.val] i3)))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 _v2 v3 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h1 : Inputs (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit29)) v3) := ⟨i1, i2, (@total_spec_object_get_2 v2 (@F.lit29) (Witness.total v2 rfl) (@total_lit29).2).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.spec_call_error_proto_to_string_2_2 v2 v3) v4) := ⟨i1, i2, (@total_spec_call_error_proto_to_string_2_2 v2 v3 (Witness.total v2 rfl) d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_error_proto_to_string_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_call_error_proto_to_string_3_2 v3 (F.out_ter_2 v1 (F.lit9))) v4) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val] (first (rest (inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3))))), i2, (@total_spec_call_error_proto_to_string_3_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9)))))) (Witness.total v3 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9))))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val] (first (rest (inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit9)) (@total_prim_string_1 (@F.lit9) (@total_lit9).2).2).2).2).2).2).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_error_proto_to_string_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_to_string_1 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))), i2, (@total_spec_to_string_1 v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))))))))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    have h3 : Inputs (.expr v1 v2 (F.spec_call_error_proto_to_string_3_2 v3 v5) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))), i2, (@total_spec_call_error_proto_to_string_3_2 v3 v5 (Witness.total v3 rfl) d2).2⟩
    have d3 : v6.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_error_proto_to_string_3_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit28)) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_error_proto_to_string_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_object_get_2 v3 (@F.lit28) (Witness.total v3 rfl) (@total_lit28).2).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.spec_call_error_proto_to_string_4_3 v3 v4 v5) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_error_proto_to_string_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_call_error_proto_to_string_4_3 v3 v4 v5 (Witness.total v3 rfl) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_error_proto_to_string_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))))))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_error_proto_to_string_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_call_error_proto_to_string_5_3 v3 v4 (F.out_ter_2 v1 (F.lit1))) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3)))))), i2, (@total_spec_call_error_proto_to_string_5_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))) (Witness.total v3 rfl) (first (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit1)) (@total_prim_string_1 (@F.lit1) (@total_lit1).2).2).2).2).2).2).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_error_proto_to_string_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_to_string_1 v5) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))), i2, (@total_spec_to_string_1 v5 (first (inputs "resvalue_value" [v5.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v5).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))))))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    have h3 : Inputs (.expr v1 v2 (F.spec_call_error_proto_to_string_5_3 v3 v4 v6) v7) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))), i2, (@total_spec_call_error_proto_to_string_5_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))) d2).2⟩
    have d3 : v7.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_error_proto_to_string_5_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_call_error_proto_to_string_6_3 v3 v4 (F.out_ter_2 v1 (F.lit1))) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3)))))), i2, (@total_spec_call_error_proto_to_string_6_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))) (Witness.total v3 rfl) (first (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit1)) (@total_prim_string_1 (@F.lit1) (@total_lit1).2).2).2).2).2).2).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_error_proto_to_string_5_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_to_string_1 v5) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))), i2, (@total_spec_to_string_1 v5 (first (inputs "resvalue_value" [v5.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v5).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))))))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    have h3 : Inputs (.expr v1 v2 (F.spec_call_error_proto_to_string_6_3 v3 v4 v6) v7) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))), i2, (@total_spec_call_error_proto_to_string_6_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))) d2).2⟩
    have d3 : v7.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 g1 _scope entry _prior => by
    have i3 : (@F.spec_call_error_proto_to_string_6_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)) (@total_value_prim_1 (@F.prim_string_1 v6) (@total_prim_string_1 v6 (transfer g1 (alternatives (v4 = (F.lit1)) v5 (choose (v5 = (F.lit1)) v4 (F.string_concat_2 (F.string_concat_2 v4 (F.lit4)) v5)) (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))))))))))))) (alternatives (v5 = (F.lit1)) v4 (@F.string_concat_2 (@F.string_concat_2 v4 (@F.lit4)) v5) (first (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))) (by obtain ⟨w_0_0, w_0_1⟩ := shapeString (@F.string_concat_2 v4 (@F.lit4)) (Stored.stringFits (@F.string_concat_2 v4 (@F.lit4)) (by obtain ⟨w_0_0, w_0_1⟩ := shapeString v4 (Stored.stringFits v4 (first (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))); obtain ⟨w_1_0, w_1_1⟩ := shapeString (@F.lit4) (literalRep r4 (@total_lit4).2); exact (@total_string_concat_2 v4 (@F.lit4) (first (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))) (@total_lit4).2 w_0_0 w_0_1 w_1_0 w_1_1).2)); obtain ⟨w_1_0, w_1_1⟩ := shapeString v5 (Stored.stringFits v5 (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))))))))))))); exact (@total_string_concat_2 (@F.string_concat_2 v4 (@F.lit4)) v5 (by obtain ⟨w_0_0, w_0_1⟩ := shapeString v4 (Stored.stringFits v4 (first (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))); obtain ⟨w_1_0, w_1_1⟩ := shapeString (@F.lit4) (literalRep r4 (@total_lit4).2); exact (@total_string_concat_2 v4 (@F.lit4) (first (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))) (@total_lit4).2 w_0_0 w_0_1 w_1_0 w_1_1).2) (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))))))))))))) w_0_0 w_0_1 w_1_0 w_1_1).2))))).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _v5 v6 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_native_error_proto_1 v4) v2) v3) := ⟨i1, i2, (@total_spec_build_error_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v4))) v2 (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v4)) (Stored.safeErrorProto v4 (Witness.total v4 rfl)).2).2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_native_error_proto_1 v4) v2) v3) := ⟨i1, i2, (@total_spec_build_error_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v4))) v2 (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v4)) (Stored.safeErrorProto v4 (Witness.total v4 rfl)).2).2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun _v0 _v1 v2 _v3 _v4 g1 _scope _entry _prior => by
    exact ⟨False.elim (disabled v2 g1), noneReady⟩)
  (fun _v0 _v1 v2 _v3 _v4 _v5 g1 _scope _entry _prior => by
    exact ⟨False.elim (disabled v2 g1), noneReady⟩)
  (fun α _v0 _v1 v2 v4 g1 _g2 _g3 _scope _entry _prior => by
    exact ⟨abort_reply α v2 v4 g1, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_int32_1 v2).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_number_1 v2) v3) := ⟨i1, i2, (@total_spec_to_number_1 v2 (first (inputs "spec_to_int32" [v2.val] i3))).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.spec v0 v1 (F.spec_to_int32_1_1 v3) v4) := ⟨i1, i2, (@total_spec_to_int32_1_1 v3 d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.spec_to_int32_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))))).val.ok = true := entry.2.2
    exact ⟨(@total_ret_2 .t_int v1 (@F.JsNumber_to_int32_1 v3) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_int32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))) (by obtain ⟨w_0_0, w_0_1⟩ := shapeNumber v3 (Stored.numberFits v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_int32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))))))))))))); exact (@total_JsNumber_to_int32_1 v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_int32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3))))))))))))) w_0_0 w_0_1).2)).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_uint32_1 v2).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_number_1 v2) v3) := ⟨i1, i2, (@total_spec_to_number_1 v2 (first (inputs "spec_to_uint32" [v2.val] i3))).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.spec v0 v1 (F.spec_to_uint32_1_1 v3) v4) := ⟨i1, i2, (@total_spec_to_uint32_1_1 v3 d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.spec_to_uint32_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))))).val.ok = true := entry.2.2
    exact ⟨(@total_ret_2 .t_int v1 (@F.JsNumber_to_uint32_1 v3) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_uint32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))) (by obtain ⟨w_0_0, w_0_1⟩ := shapeNumber v3 (Stored.numberFits v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_uint32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))))))))))))); exact (@total_JsNumber_to_uint32_1 v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_uint32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3))))))))))))) w_0_0 w_0_1).2)).2, noneReady⟩)
  step

theorem transferFamily35 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family35 cfg g xs) : Transfer g xs :=
  Execution.Family35.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_convert_twice_2 v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 v2 v4) := ⟨i1, i2, (first (inputs "spec_convert_twice" [v2.val,v3.val] i3))⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.spec v0 v1 (F.spec_convert_twice_1_2 v4 v3) v5) := ⟨i1, i2, (@total_spec_convert_twice_1_2 v4 v3 d1 (first (rest (inputs "spec_convert_twice" [v2.val,v3.val] i3)))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_convert_twice_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))) v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 v4 v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_convert_twice_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val] i3)))), i2, (first (rest (inputs "spec_convert_twice_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val] i3)))⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.spec v1 v2 (F.spec_convert_twice_2_2 v3 v5) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_convert_twice_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val] i3)))), i2, (@total_spec_convert_twice_2_2 v3 v5 (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_convert_twice_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val] i3))))))))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _scope entry _prior => by
    have i3 : (@F.spec_convert_twice_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    exact ⟨(@total_ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_convert_twice_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))) (@total_sym42 .t_value .t_value v3 v4 (first (inputs "spec_convert_twice_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)) (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_convert_twice_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))))))))).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_expr_get_value_conv_2 v3 v2).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_1 v2) v5) := ⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (rest (inputs "spec_expr_get_value_conv" [v3.val,v2.val] i3)))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.spec v0 v1 (F.spec_expr_get_value_conv_1_2 v3 v5) v4) := ⟨i1, i2, (@total_spec_expr_get_value_conv_1_2 v3 v5 (Witness.total v3 rfl) d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_expr_get_value_conv_1_2 v3 (@F.ret_2 .t_value v1 v4)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.alt0 v3 v4) v5) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_expr_get_value_conv_1" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))))), i2, (convertRequest v3 v4 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_expr_get_value_conv_1" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.spec v0 v2 (F.spec_expr_get_value_conv_2_1 v5) v6) := ⟨i1, i2, (@total_spec_expr_get_value_conv_2_1 v5 d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.spec_expr_get_value_conv_2_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))).val.ok = true := entry.2.2
    exact ⟨(@total_vret_2 v1 v3 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_expr_get_value_conv_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))) (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_expr_get_value_conv_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))))))))).2, noneReady⟩)
  (fun v0 v1 v2 v3 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_list_expr_1 v2).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_list_expr_1_2 (F.nil_0) v2) v3) := ⟨i1, i2, (@total_spec_list_expr_1_2 (@F.nil_0 .t_value) v2 (@total_nil_0 .t_value).2 (first (inputs "spec_list_expr" [v2.val] i3))).2⟩
    have d1 : v3.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_list_expr_1_2 v2 (@F.nil_0 .t_expr)).val.ok = true := entry.2.2
    exact ⟨(@total_ret_2 (.seq .t_value) v0 v2 i1 (first (inputs "spec_list_expr_1" [v2.val,(@F.nil_0 .t_expr).val] i3))).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_list_expr_1_2 v2 (@F.sym47 .t_expr v4 v3)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_1 v4) v5) := ⟨i1, i2, (@total_spec_expr_get_value_1 v4 (first (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_list_expr_1" [v2.val,(@F.sym47 .t_expr v4 v3).val] i3)))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.spec v0 v1 (F.spec_list_expr_2_3 v2 v5 v3) v6) := ⟨i1, i2, (@total_spec_list_expr_2_3 v2 v5 v3 (first (inputs "spec_list_expr_1" [v2.val,(@F.sym47 .t_expr v4 v3).val] i3)) d1 (first (rest (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_list_expr_1" [v2.val,(@F.sym47 .t_expr v4 v3).val] i3))))))).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_list_expr_2_3 v4 (@F.ret_2 .t_value v1 v3) v5).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_list_expr_1_2 (F.sym38 v4 v3) v5) v6) := ⟨(first (inputs "ret" [v1.val,v3.val] (first (rest (inputs "spec_list_expr_2" [v4.val,(@F.ret_2 .t_value v1 v3).val,v5.val] i3))))), i2, (@total_spec_list_expr_1_2 (@F.sym38 .t_value v4 v3) v5 (@total_sym38 .t_value v4 v3 (first (inputs "spec_list_expr_2" [v4.val,(@F.ret_2 .t_value v1 v3).val,v5.val] i3)) (first (rest (inputs "ret" [v1.val,v3.val] (first (rest (inputs "spec_list_expr_2" [v4.val,(@F.ret_2 .t_value v1 v3).val,v5.val] i3))))))).2 (first (rest (rest (inputs "spec_list_expr_2" [v4.val,(@F.ret_2 .t_value v1 v3).val,v5.val] i3))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 _v2 v3 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.spec v0 v1 (F.spec_error_spec_1 (F.native_error_type_0)) v3) := ⟨i1, i2, (@total_spec_error_spec_1 .t_descriptor (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.spec v0 v1 (F.spec_to_descriptor_1a_2 v2 v3) v4) := ⟨i1, i2, (@total_spec_to_descriptor_1a_2 v2 v3 (Witness.total v2 rfl) (transfer g1 (@total_descriptor_intro_empty_0).2)).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_1a_2 v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit24)) v2) := ⟨i1, i2, (@total_spec_object_has_prop_2 v3 (@F.lit24) (Witness.total v3 rfl) (@total_lit24).2).2⟩
    have d1 : v2.val.ok = true := head prior h1
    have h2 : Inputs (.spec v0 v1 (F.spec_to_descriptor_1b_3 v2 v3 v4) v5) := ⟨i1, i2, (@total_spec_to_descriptor_1b_3 v2 v3 v4 d1 (Witness.total v3 rfl) (first (rest (inputs "spec_to_descriptor_1a" [v3.val,v4.val] i3)))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_1b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_to_descriptor_2a_2 v3 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)))), i2, (@total_spec_to_descriptor_2a_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_1b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit24)) v3) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_object_get_2 v4 (@F.lit24) (Witness.total v4 rfl) (@total_lit24).2).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.spec v1 v2 (F.spec_to_descriptor_1c_3 v3 v4 v5) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_to_descriptor_1c_3 v3 v4 v5 d1 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3))))).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 g2 scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_1c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v6).val.ok = true := entry.2.2
    have h3 : Inputs (.spec v1 v2 (F.spec_to_descriptor_2a_2 v3 v7) v8) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_1c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)))), i2, (@total_spec_to_descriptor_2a_2 v3 v7 (Witness.total v3 rfl) (transfer g2 (updateEnumerable v6 v5 (first (rest (rest (inputs "spec_to_descriptor_1c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)))) (transferRep g1 (convert v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_1c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3))))))))) (scope i3 rfl v1 v4 v3 v6 (.inl rfl))))).2)).2⟩
    have d3 : v8.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_2a_2 v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit22)) v2) := ⟨i1, i2, (@total_spec_object_has_prop_2 v3 (@F.lit22) (Witness.total v3 rfl) (@total_lit22).2).2⟩
    have d1 : v2.val.ok = true := head prior h1
    have h2 : Inputs (.spec v0 v1 (F.spec_to_descriptor_2b_3 v2 v3 v4) v5) := ⟨i1, i2, (@total_spec_to_descriptor_2b_3 v2 v3 v4 d1 (Witness.total v3 rfl) (first (rest (inputs "spec_to_descriptor_2a" [v3.val,v4.val] i3)))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_2b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_to_descriptor_3a_2 v3 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)))), i2, (@total_spec_to_descriptor_3a_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_2b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit22)) v3) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_object_get_2 v4 (@F.lit22) (Witness.total v4 rfl) (@total_lit22).2).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.spec v1 v2 (F.spec_to_descriptor_2c_3 v3 v4 v5) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_to_descriptor_2c_3 v3 v4 v5 d1 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3))))).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 g2 scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_2c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v6).val.ok = true := entry.2.2
    have h3 : Inputs (.spec v1 v2 (F.spec_to_descriptor_3a_2 v3 v7) v8) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_2c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)))), i2, (@total_spec_to_descriptor_3a_2 v3 v7 (Witness.total v3 rfl) (transfer g2 (updateConfigurable v6 v5 (first (rest (rest (inputs "spec_to_descriptor_2c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)))) (transferRep g1 (convert v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_2c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3))))))))) (scope i3 rfl v1 v4 v3 v6 (.inr (.inl rfl)))))).2)).2⟩
    have d3 : v8.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_3a_2 v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit34)) v2) := ⟨i1, i2, (@total_spec_object_has_prop_2 v3 (@F.lit34) (Witness.total v3 rfl) (@total_lit34).2).2⟩
    have d1 : v2.val.ok = true := head prior h1
    have h2 : Inputs (.spec v0 v1 (F.spec_to_descriptor_3b_3 v2 v3 v4) v5) := ⟨i1, i2, (@total_spec_to_descriptor_3b_3 v2 v3 v4 d1 (Witness.total v3 rfl) (first (rest (inputs "spec_to_descriptor_3a" [v3.val,v4.val] i3)))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_3b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_to_descriptor_4a_2 v3 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)))), i2, (@total_spec_to_descriptor_4a_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_3b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit34)) v3) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_object_get_2 v4 (@F.lit34) (Witness.total v4 rfl) (@total_lit34).2).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.spec v1 v2 (F.spec_to_descriptor_3c_3 v3 v4 v5) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_to_descriptor_3c_3 v3 v4 v5 d1 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3))))).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_3c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v1 v2 (F.spec_to_descriptor_4a_2 v3 v6) v7) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_3c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))), i2, (@total_spec_to_descriptor_4a_2 v3 v6 (Witness.total v3 rfl) (transfer g1 (updateValue v5 v4 (first (rest (rest (inputs "spec_to_descriptor_3c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))) (Stored.valueFits v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_3c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3))))))))))).2)).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  step

end JsProof.JSCert.Typed.Total.Site.Visible
