import JSiteVisible

namespace JsProof.JSCert.Typed.Total.Site.Visible
open Concrete Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily36 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family36 cfg g xs) : Transfer g xs :=
  Execution.Family36.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_4a_2 v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit35)) v2) := ⟨i1, i2, (@total_spec_object_has_prop_2 v3 (@F.lit35) (Witness.total v3 rfl) (@total_lit35).2).2⟩
    have d1 : v2.val.ok = true := head prior h1
    have h2 : Inputs (.spec v0 v1 (F.spec_to_descriptor_4b_3 v2 v3 v4) v5) := ⟨i1, i2, (@total_spec_to_descriptor_4b_3 v2 v3 v4 d1 (Witness.total v3 rfl) (first (rest (inputs "spec_to_descriptor_4a" [v3.val,v4.val] i3)))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_4b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_to_descriptor_5a_2 v3 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)))), i2, (@total_spec_to_descriptor_5a_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_4b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit35)) v3) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_object_get_2 v4 (@F.lit35) (Witness.total v4 rfl) (@total_lit35).2).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.spec v1 v2 (F.spec_to_descriptor_4c_3 v3 v4 v5) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_to_descriptor_4c_3 v3 v4 v5 d1 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3))))).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 g2 scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_4c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v6).val.ok = true := entry.2.2
    have h3 : Inputs (.spec v1 v2 (F.spec_to_descriptor_5a_2 v3 v7) v8) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_4c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)))), i2, (@total_spec_to_descriptor_5a_2 v3 v7 (Witness.total v3 rfl) (transfer g2 (updateWritable v6 v5 (first (rest (rest (inputs "spec_to_descriptor_4c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)))) (transferRep g1 (convert v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_4c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3))))))))) (scope i3 rfl v1 v4 v3 v6 (.inr (.inr rfl)))))).2)).2⟩
    have d3 : v8.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_5a_2 v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit25)) v2) := ⟨i1, i2, (@total_spec_object_has_prop_2 v3 (@F.lit25) (Witness.total v3 rfl) (@total_lit25).2).2⟩
    have d1 : v2.val.ok = true := head prior h1
    have h2 : Inputs (.spec v0 v1 (F.spec_to_descriptor_5b_3 v2 v3 v4) v5) := ⟨i1, i2, (@total_spec_to_descriptor_5b_3 v2 v3 v4 d1 (Witness.total v3 rfl) (first (rest (inputs "spec_to_descriptor_5a" [v3.val,v4.val] i3)))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_5b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_to_descriptor_6a_2 v3 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)))), i2, (@total_spec_to_descriptor_6a_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_5b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit25)) v3) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_object_get_2 v4 (@F.lit25) (Witness.total v4 rfl) (@total_lit25).2).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.spec v1 v2 (F.spec_to_descriptor_5c_3 v3 v4 v5) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_to_descriptor_5c_3 v3 v4 v5 d1 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3))))).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 _v3 v4 _v5 v6 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have h2 : Inputs (.spec v1 v2 (F.spec_error_spec_1 (F.native_error_type_0)) v6) := ⟨(first (inputs "is_callable" [v1.val,v4.val] (transfer g1.1 (@total_false_0).2))), i2, (@total_spec_error_spec_1 .t_descriptor (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 g1 g2 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_5c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5).val.ok = true := entry.2.2
    have h3 : Inputs (.spec v1 v2 (F.spec_to_descriptor_6a_2 v3 v6) v7) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))), i2, (@total_spec_to_descriptor_6a_2 v3 v6 (Witness.total v3 rfl) (transfer g2 (updateGet v1 v4 v5 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))) (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3))))))))) (first (rest (rest (inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))) g1).2)).2⟩
    have d3 : v7.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_6a_2 v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit32)) v2) := ⟨i1, i2, (@total_spec_object_has_prop_2 v3 (@F.lit32) (Witness.total v3 rfl) (@total_lit32).2).2⟩
    have d1 : v2.val.ok = true := head prior h1
    have h2 : Inputs (.spec v0 v1 (F.spec_to_descriptor_6b_3 v2 v3 v4) v5) := ⟨i1, i2, (@total_spec_to_descriptor_6b_3 v2 v3 v4 d1 (Witness.total v3 rfl) (first (rest (inputs "spec_to_descriptor_6a" [v3.val,v4.val] i3)))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_6b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_to_descriptor_7_2 v3 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)))), i2, (@total_spec_to_descriptor_7_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_6b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit32)) v3) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_object_get_2 v4 (@F.lit32) (Witness.total v4 rfl) (@total_lit32).2).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.spec v1 v2 (F.spec_to_descriptor_6c_3 v3 v4 v5) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_to_descriptor_6c_3 v3 v4 v5 d1 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3))))).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 _v3 v4 _v5 v6 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have h2 : Inputs (.spec v1 v2 (F.spec_error_spec_1 (F.native_error_type_0)) v6) := ⟨(first (inputs "is_callable" [v1.val,v4.val] (transfer g1.1 (@total_false_0).2))), i2, (@total_spec_error_spec_1 .t_descriptor (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 g1 g2 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_6c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5).val.ok = true := entry.2.2
    have h3 : Inputs (.spec v1 v2 (F.spec_to_descriptor_7_2 v3 v6) v7) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))), i2, (@total_spec_to_descriptor_7_2 v3 v6 (Witness.total v3 rfl) (transfer g2 (updateSet v1 v4 v5 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))) (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3))))))))) (first (rest (rest (inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))) g1).2)).2⟩
    have d3 : v7.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.spec v0 v1 (F.spec_error_spec_1 (F.native_error_type_0)) v4) := ⟨i1, i2, (@total_spec_error_spec_1 .t_descriptor (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 v3 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_to_descriptor_7_2 v2 v3).val.ok = true := entry.2.2
    exact ⟨(@total_ret_2 .t_descriptor v0 v3 i1 (first (rest (inputs "spec_to_descriptor_7" [v2.val,v3.val] i3)))).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_own_prop_2 v2 v3).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v0 v1 (F.spec_object_get_own_prop_1_3 v4 v2 v3) v5) := ⟨(first (rest (inputs "object_method" [(@F.object_get_own_prop__0).val,v0.val,v2.val,v4.val] (positive g1)))), i2, (@total_spec_object_get_own_prop_1_3 v4 v2 v3 (first (rest (rest (rest (inputs "object_method" [(@F.object_get_own_prop__0).val,v0.val,v2.val,v4.val] (positive g1)))))) (Witness.total v2 rfl) (first (rest (inputs "spec_object_get_own_prop" [v2.val,v3.val] i3)))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.spec v0 v1 (F.spec_object_get_own_prop_2_3 v2 v3 v4) v5) := ⟨(first (inputs "object_property" [v0.val,v2.val,v3.val,v4.val] (positive g1))), i2, (@total_spec_object_get_own_prop_2_3 v2 v3 v4 (Witness.total v2 rfl) (first (rest (rest (inputs "object_property" [v0.val,v2.val,v3.val,v4.val] (positive g1))))) (first (rest (rest (rest (inputs "object_property" [v0.val,v2.val,v3.val,v4.val] (positive g1))))))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 _v2 _v3 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_dret_2 v0 (@F.full_descriptor_undef_0) i1 (@total_full_descriptor_undef_0).2).2, noneReady⟩)
  (fun v0 _v1 v2 v3 v4 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_object_get_own_prop_2_3 v2 v3 (@F.Some_1 .t_attributes v4)).val.ok = true := entry.2.2
    exact ⟨(@total_ret_2 .t_full_descriptor v0 (@F.full_descriptor_some_1 v4) i1 (@total_full_descriptor_some_1 v4 (first (inputs "Some" [v4.val] (first (rest (rest (inputs "spec_object_get_own_prop_2" [v2.val,v3.val,(@F.Some_1 .t_attributes v4).val] i3))))))).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_args_obj_0) v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_object_get_own_prop_1_3 (F.builtin_get_own_prop_default_0) v2 v3) v5) := ⟨i1, i2, (@total_spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_default_0) v2 v3 (@total_builtin_get_own_prop_default_0).2 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_get_own_prop_1" [(@F.builtin_get_own_prop_args_obj_0).val,v2.val,v3.val] i3))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.spec v0 v1 (F.spec_args_obj_get_own_prop_1_3 v2 v3 v5) v4) := ⟨i1, i2, (@total_spec_args_obj_get_own_prop_1_3 v2 v3 v5 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_get_own_prop_1" [(@F.builtin_get_own_prop_args_obj_0).val,v2.val,v3.val] i3)))) d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _scope entry _prior => by
    have i3 : (@F.spec_args_obj_get_own_prop_1_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    exact ⟨(first (rest (rest (inputs "spec_args_obj_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))), noneReady⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 g1 _scope entry prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.spec_args_obj_get_own_prop_1_3 v4 v5 (@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6))).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v2 v3 (F.spec_object_get_own_prop_2 v0 v5) v8) := ⟨(first (rest (inputs "object_method" [(@F.object_parameter_map__0).val,v2.val,v4.val,(@F.Some_1 .t_object_loc v0).val] (positive g1)))), i2, (@total_spec_object_get_own_prop_2 v0 v5 (Witness.total v0 rfl) (first (rest (inputs "spec_args_obj_get_own_prop_1" [v4.val,v5.val,(@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6)).val] i3)))).2⟩
    have d2 : v8.val.ok = true := head prior h2
    have h3 : Inputs (.spec v2 v3 (F.spec_args_obj_get_own_prop_2_5 v4 v5 v0 v6 v8) v7) := ⟨(first (rest (inputs "object_method" [(@F.object_parameter_map__0).val,v2.val,v4.val,(@F.Some_1 .t_object_loc v0).val] (positive g1)))), i2, (@total_spec_args_obj_get_own_prop_2_5 v4 v5 v0 (@F.full_descriptor_some_1 v6) v8 (Witness.total v4 rfl) (first (rest (inputs "spec_args_obj_get_own_prop_1" [v4.val,v5.val,(@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6)).val] i3))) (Witness.total v0 rfl) (first (rest (inputs "ret" [v2.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (inputs "spec_args_obj_get_own_prop_1" [v4.val,v5.val,(@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6)).val] i3))))))) d2).2⟩
    have d3 : v7.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.spec_args_obj_get_own_prop_2_5 v4 v5 v6 (@F.full_descriptor_some_1 v7) (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v3 (F.spec_object_get_2 v6 v5) v0) := ⟨(first (inputs "ret" [v1.val,(@F.full_descriptor_some_1 v8).val] (first (rest (rest (rest (rest (inputs "spec_args_obj_get_own_prop_2" [v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3)))))))), i2, (@total_spec_object_get_2 v6 v5 (Witness.total v6 rfl) (first (rest (inputs "spec_args_obj_get_own_prop_2" [v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3)))).2⟩
    have d1 : v0.val.ok = true := head prior h1
    have h2 : Inputs (.spec v1 v3 (F.spec_args_obj_get_own_prop_3_2 v7 v0) v9) := ⟨(first (inputs "ret" [v1.val,(@F.full_descriptor_some_1 v8).val] (first (rest (rest (rest (rest (inputs "spec_args_obj_get_own_prop_2" [v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3)))))))), i2, (@total_spec_args_obj_get_own_prop_3_2 (@F.full_descriptor_some_1 v7) v0 (first (rest (rest (rest (inputs "spec_args_obj_get_own_prop_2" [v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3))))) d1).2⟩
    have d2 : v9.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  step

theorem transferFamily37 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family37 cfg g xs) : Transfer g xs :=
  Execution.Family37.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_args_obj_get_own_prop_3_2 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)) (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v3 v1 (F.spec_args_obj_get_own_prop_4_1 (F.attributes_data_with_value_2 v2 v4)) v5) := ⟨(first (inputs "out_ter" [v3.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))), i2, (@total_spec_args_obj_get_own_prop_4_1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 (@F.attributes_data_with_value_2 v2 v4))) (@total_full_descriptor_some_1 (@F.attributes_data_of_1 (@F.attributes_data_with_value_2 v2 v4)) (@total_attributes_data_of_1 (@F.attributes_data_with_value_2 v2 v4) (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeData v2 (Stored.dataFits v2 (first (inputs "attributes_data_of" [v2.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v2).val] (first (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))))); obtain ⟨w_1_0, w_1_1⟩ := shapeValue v4 (Stored.valueFits v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v3.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))))))))); exact (@total_attributes_data_with_value_2 v2 v4 (first (inputs "attributes_data_of" [v2.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v2).val] (first (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))) (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v3.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))))))) w_0_0 w_0_1 w_0_2 w_0_3 w_0_4 w_1_0 w_1_1).2)).2).2).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_args_obj_get_own_prop_2_5 v3 v4 v5 (@F.full_descriptor_some_1 v6) (@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v2 (F.spec_args_obj_get_own_prop_4_1 v6) v7) := ⟨(first (inputs "ret" [v0.val,(@F.full_descriptor_undef_0).val] (first (rest (rest (rest (rest (inputs "spec_args_obj_get_own_prop_2" [v3.val,v4.val,v5.val,(@F.full_descriptor_some_1 v6).val,(@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0)).val] i3)))))))), i2, (@total_spec_args_obj_get_own_prop_4_1 (@F.full_descriptor_some_1 v6) (first (rest (rest (rest (inputs "spec_args_obj_get_own_prop_2" [v3.val,v4.val,v5.val,(@F.full_descriptor_some_1 v6).val,(@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0)).val] i3)))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_args_obj_get_own_prop_4_1 (@F.full_descriptor_some_1 v2)).val.ok = true := entry.2.2
    exact ⟨(@total_ret_2 .t_full_descriptor v0 (@F.full_descriptor_some_1 v2) i1 (first (inputs "spec_args_obj_get_own_prop_4" [(@F.full_descriptor_some_1 v2).val] i3))).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_string_0) v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_object_get_own_prop_1_3 (F.builtin_get_own_prop_default_0) v2 v3) v5) := ⟨i1, i2, (@total_spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_default_0) v2 v3 (@total_builtin_get_own_prop_default_0).2 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_get_own_prop_1" [(@F.builtin_get_own_prop_string_0).val,v2.val,v3.val] i3))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.spec v0 v1 (F.spec_string_get_own_prop_1_3 v2 v3 v5) v4) := ⟨i1, i2, (@total_spec_string_get_own_prop_1_3 v2 v3 v5 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_get_own_prop_1" [(@F.builtin_get_own_prop_string_0).val,v2.val,v3.val] i3)))) d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _scope entry _prior => by
    have i3 : (@F.spec_string_get_own_prop_1_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5))).val.ok = true := entry.2.2
    exact ⟨(first (rest (rest (inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val] i3)))), noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_string_get_own_prop_1_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_to_int32_1 v4) v5) := ⟨(first (inputs "ret" [v1.val,(@F.full_descriptor_undef_0).val] (first (rest (rest (inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))))), i2, (@total_spec_to_int32_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 (first (rest (inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))).2).2).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.spec v1 v2 (F.spec_string_get_own_prop_2_3 v3 v4 v5) v6) := ⟨(first (inputs "ret" [v1.val,(@F.full_descriptor_undef_0).val] (first (rest (rest (inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))))), i2, (@total_spec_string_get_own_prop_2_3 v3 v4 v5 (Witness.total v3 rfl) (first (rest (inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_string_get_own_prop_2_3 v3 v4 (@F.ret_2 .t_int v1 v5)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_to_string_1 (F.abs_1 v5)) v6) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_string_get_own_prop_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))), i2, (@total_spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.abs_1 v5)))) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.abs_1 v5))) (primNumber (@F.JsNumber_of_int_1 (@F.abs_1 v5)) (numberOfInt (@F.abs_1 v5) (Stored.integerFits (@F.abs_1 v5) (by obtain ⟨w_0_0, w_0_1⟩ := shapeInt v5 (Stored.integerFits v5 (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_string_get_own_prop_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))))); exact (@total_abs_1 v5 (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_string_get_own_prop_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3))))))) w_0_0 w_0_1).2))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.spec v1 v2 (F.spec_string_get_own_prop_3_3 v3 v4 v6) v7) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_string_get_own_prop_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))), i2, (@total_spec_string_get_own_prop_3_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "spec_string_get_own_prop_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3))) d1).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 _scope entry _prior => by
    have i3 : (@F.spec_string_get_own_prop_3_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))).val.ok = true := entry.2.2
    exact ⟨(@total_ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_string_get_own_prop_3" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))) (@total_full_descriptor_undef_0).2).2, noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_string_get_own_prop_3_3 v3 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v1 v2 (F.spec_string_get_own_prop_4_2 v5 v4) v6) := ⟨(first (inputs "object_prim_value" [v1.val,v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val] (positive g1))), i2, (@total_spec_string_get_own_prop_4_2 v5 v4 (first (rest (inputs "spec_string_get_own_prop_3" [v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (rest (rest (inputs "object_prim_value" [v1.val,v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val] (positive g1)))))))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_string_get_own_prop_4_2 v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_to_int32_1 v2) v4) := ⟨i1, i2, (@total_spec_to_int32_1 (@F.value_prim_1 (@F.prim_string_1 v2)) (@total_value_prim_1 (@F.prim_string_1 v2) (@total_prim_string_1 v2 (first (inputs "spec_string_get_own_prop_4" [v2.val,v3.val] i3))).2).2).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.spec v0 v1 (F.spec_string_get_own_prop_5_2 v3 v4) v5) := ⟨i1, i2, (@total_spec_string_get_own_prop_5_2 v3 v4 (first (rest (inputs "spec_string_get_own_prop_4" [v2.val,v3.val] i3))) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_string_get_own_prop_5_2 v3 (@F.ret_2 .t_int v1 v4)).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v1 v2 (F.spec_string_get_own_prop_6_3 v3 v4 v5) v6) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_string_get_own_prop_5" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3))))), i2, (@total_spec_string_get_own_prop_6_3 v3 v4 v5 (first (inputs "spec_string_get_own_prop_5" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3)) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_string_get_own_prop_5" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3)))))) (transfer g1 (SiteModel.Rep.clean (sizeRep v3 (Stored.stringFits v3 (first (inputs "spec_string_get_own_prop_5" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3))))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 _v2 _v3 _v4 _g1 _gextra1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0) i1 (@total_full_descriptor_undef_0).2).2, noneReady⟩)
  (fun v0 _v1 v2 v3 v4 g1 _gextra1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_string_get_own_prop_6_3 v2 v3 v4).val.ok = true := entry.2.2
    exact ⟨(@total_ret_2 .t_full_descriptor v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)))) (@F.false_0) (@F.true_0) (@F.false_0)))) i1 (@total_full_descriptor_some_1 (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)))) (@F.false_0) (@F.true_0) (@F.false_0))) (SiteModel.Rep.clean (dataField (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)))) (@F.false_0) (@F.true_0) (@F.false_0)) (dataIntro (@F.value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)))) (@F.false_0) (@F.true_0) (@F.false_0) (primValue (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45))) (primText (@F.string_sub_3 v2 v3 (@F.sym45)) (Stored.stringFits (@F.string_sub_3 v2 v3 (@F.sym45)) (by obtain ⟨w_0_0, w_0_1⟩ := shapeString v2 (Stored.stringFits v2 (first (inputs "spec_string_get_own_prop_6" [v2.val,v3.val,v4.val] i3))); obtain ⟨w_1_0, w_1_1⟩ := shapeInt v3 (Stored.integerFits v3 (first (rest (inputs ">" [v4.val,v3.val] (positive g1))))); obtain ⟨w_2_0, w_2_1⟩ := shapeInt (@F.sym45) (oneRep); exact (@total_string_sub_3 v2 v3 (@F.sym45) (first (inputs "spec_string_get_own_prop_6" [v2.val,v3.val,v4.val] i3)) (first (rest (inputs ">" [v4.val,v3.val] (positive g1)))) (@total_sym45).2 w_0_0 w_0_1 w_1_0 w_1_1 w_2_0 w_2_1).2)))) (@total_false_0).2 (@total_true_0).2 (@total_false_0).2)))).2).2, noneReady⟩)
  (fun v0 _v1 v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_get_value_1 (@F.resvalue_value_1 v2)).val.ok = true := entry.2.2
    exact ⟨(@total_ret_2 .t_value v0 v2 i1 (first (inputs "resvalue_value" [v2.val] (first (inputs "spec_get_value" [(@F.resvalue_value_1 v2).val] i3))))).2, noneReady⟩)
  (fun v0 v1 _v2 v3 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.spec v0 v1 (F.spec_error_spec_1 (F.native_error_ref_0)) v3) := ⟨i1, i2, (@total_spec_error_spec_1 .t_value (@F.native_error_ref_0) (@total_native_error_ref_0).2).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 g2 _g3 _scope entry prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have h4 : Inputs (.expr v1 v2 (F.spec_prim_value_get_2 v0 (F.ref_name_1 v3)) v4) := ⟨i1, i2, (@total_spec_prim_value_get_2 v0 (@F.ref_name_1 v3) (first (inputs "ref_base_type_value" [v0.val] (transfer g2.symm (by exact (@total_ref_base_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)))) (by exact (@total_ref_name_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)).2⟩
    have d4 : v4.val.ok = true := head prior h4
    have h5 : Inputs (.spec v1 v2 (F.spec_get_value_ref_b_1_1 v4) v5) := ⟨i1, i2, (@total_spec_get_value_ref_b_1_1 v4 d4).2⟩
    have d5 : v5.val.ok = true := second prior h5
    exact ⟨d5, twoReady h4 h5⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _g2 _g3 _scope entry prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have h4 : Inputs (.expr v1 v2 (F.spec_object_get_2 v0 (F.ref_name_1 v3)) v4) := ⟨i1, i2, (@total_spec_object_get_2 v0 (@F.ref_name_1 v3) (Witness.total v0 rfl) (by exact (@total_ref_name_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)).2⟩
    have d4 : v4.val.ok = true := head prior h4
    have h5 : Inputs (.spec v1 v2 (F.spec_get_value_ref_b_1_1 v4) v5) := ⟨i1, i2, (@total_spec_get_value_ref_b_1_1 v4 d4).2⟩
    have d5 : v5.val.ok = true := second prior h5
    exact ⟨d5, twoReady h4 h5⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.spec_get_value_ref_b_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))).val.ok = true := entry.2.2
    exact ⟨(@total_ret_2 .t_value v1 v3 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_get_value_ref_b_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))) (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_get_value_ref_b_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))))))))).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v1 v2 (F.spec_env_record_get_binding_value_3 v0 (F.ref_name_1 v3) (F.ref_strict_1 v3)) v4) := ⟨i1, i2, (@total_spec_env_record_get_binding_value_3 v0 (@F.ref_name_1 v3) (@F.ref_strict_1 v3) (Witness.total v0 rfl) (by exact (@total_ref_name_1 v3 (first (inputs "ref_base" [v3.val] (transfer g1 (@total_ref_base_type_env_loc_1 v0 (Witness.total v0 rfl)).2))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_base" [v3.val] (transfer g1 (@total_ref_base_type_env_loc_1 v0 (Witness.total v0 rfl)).2))))]; decide)).2) (by exact (@total_ref_strict_1 v3 (first (inputs "ref_base" [v3.val] (transfer g1 (@total_ref_base_type_env_loc_1 v0 (Witness.total v0 rfl)).2))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_base" [v3.val] (transfer g1 (@total_ref_base_type_env_loc_1 v0 (Witness.total v0 rfl)).2))))]; decide)).2)).2⟩
    have d2 : v4.val.ok = true := head prior h2
    have h3 : Inputs (.spec v1 v2 (F.spec_get_value_ref_c_1_1 v4) v5) := ⟨i1, i2, (@total_spec_get_value_ref_c_1_1 v4 d2).2⟩
    have d3 : v5.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.spec_get_value_ref_c_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))).val.ok = true := entry.2.2
    exact ⟨(@total_ret_2 .t_value v1 v3 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_get_value_ref_c_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))) (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_get_value_ref_c_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))))))))).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_expr_get_value_1 v2).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 v2 v3) := ⟨i1, i2, (first (inputs "spec_expr_get_value" [v2.val] i3))⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.spec v0 v1 (F.spec_expr_get_value_1_1 v3) v4) := ⟨i1, i2, (@total_spec_expr_get_value_1_1 v3 d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_expr_get_value_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_get_value_1 v3) v4) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "spec_expr_get_value_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3)))), i2, (@total_spec_get_value_1 v3 (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "spec_expr_get_value_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3)))))))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 v2 v3 v4 g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_lexical_env_get_identifier_ref_3 (@F.nil_0 .t_env_loc) v2 v3).val.ok = true := entry.2.2
    exact ⟨(@total_ret_2 .t_ref v0 v4 i1 (transfer g1 (@total_ref_create_value_3 (@F.value_prim_1 (@F.undef_0)) v2 v3 (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2 (first (rest (inputs "spec_lexical_env_get_identifier_ref" [(@F.nil_0 .t_env_loc).val,v2.val,v3.val] i3))) (first (rest (rest (inputs "spec_lexical_env_get_identifier_ref" [(@F.nil_0 .t_env_loc).val,v2.val,v3.val] i3))))).2)).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_lexical_env_get_identifier_ref_3 (@F.sym47 .t_env_loc v2 v3) v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_lexical_env_get_identifier_ref_1_4 v2 v3 v4 v5) v6) := ⟨i1, i2, (@total_spec_lexical_env_get_identifier_ref_1_4 v2 v3 v4 v5 (Witness.total v2 rfl) (first (rest (inputs "::" [v2.val,v3.val] (first (inputs "spec_lexical_env_get_identifier_ref" [(@F.sym47 .t_env_loc v2 v3).val,v4.val,v5.val] i3))))) (first (rest (inputs "spec_lexical_env_get_identifier_ref" [(@F.sym47 .t_env_loc v2 v3).val,v4.val,v5.val] i3))) (first (rest (rest (inputs "spec_lexical_env_get_identifier_ref" [(@F.sym47 .t_env_loc v2 v3).val,v4.val,v5.val] i3))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  step

theorem transferFamily38 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family38 cfg g xs) : Transfer g xs :=
  Execution.Family38.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_lexical_env_get_identifier_ref_1_4 v3 v4 v5 v6).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_env_record_has_binding_2 v3 v5) v0) := ⟨i1, i2, (@total_spec_env_record_has_binding_2 v3 v5 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_lexical_env_get_identifier_ref_1" [v3.val,v4.val,v5.val,v6.val] i3))))).2⟩
    have d1 : v0.val.ok = true := head prior h1
    have h2 : Inputs (.spec v1 v2 (F.spec_lexical_env_get_identifier_ref_2_5 v3 v4 v5 v6 v0) v7) := ⟨i1, i2, (@total_spec_lexical_env_get_identifier_ref_2_5 v3 v4 v5 v6 v0 (Witness.total v3 rfl) (first (rest (inputs "spec_lexical_env_get_identifier_ref_1" [v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_lexical_env_get_identifier_ref_1" [v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "spec_lexical_env_get_identifier_ref_1" [v3.val,v4.val,v5.val,v6.val] i3))))) d1).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 _v1 v2 v3 v4 v5 v6 v7 g1 _scope entry _prior => by
    have i3 : (@F.spec_lexical_env_get_identifier_ref_2_5 v2 v3 v4 v5 (@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    exact ⟨(@total_ret_2 .t_ref v6 v7 (first (inputs "out_ter" [v6.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (rest (rest (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))) (transfer g1 (@total_ref_create_env_loc_3 v2 v4 v5 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))) (first (rest (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))).2)).2, noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_lexical_env_get_identifier_ref_2_5 v2 v3 v4 v5 (@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v6 v1 (F.spec_lexical_env_get_identifier_ref_3 v3 v4 v5) v7) := ⟨(first (inputs "out_ter" [v6.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (rest (rest (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))), i2, (@total_spec_lexical_env_get_identifier_ref_3 v3 v4 v5 (first (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))) (first (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))) (first (rest (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun α v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have h1 : Inputs (.expr v1 v2 (F.spec_error_1 v3) v4) := ⟨i1, i2, (@total_spec_error_1 v3 (Witness.total v3 rfl)).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.spec v1 v2 (F.spec_error_spec_1_1 v4) v5) := ⟨i1, i2, (@total_spec_error_spec_1_1 α v4 d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_prop_2 v2 v3).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v0 v1 (F.spec_object_get_prop_1_3 v4 v2 v3) v5) := ⟨(first (rest (inputs "object_method" [(@F.object_get_prop__0).val,v0.val,v2.val,v4.val] (positive g1)))), i2, (@total_spec_object_get_prop_1_3 v4 v2 v3 (Witness.total v4 rfl) (Witness.total v2 rfl) (first (rest (inputs "spec_object_get_prop" [v2.val,v3.val] i3)))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_prop_1_3 (@F.builtin_get_prop_default_0) v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v4) := ⟨i1, i2, (@total_spec_object_get_own_prop_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_get_prop_1" [(@F.builtin_get_prop_default_0).val,v2.val,v3.val] i3))))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.spec v0 v1 (F.spec_object_get_prop_2_3 v2 v3 v4) v5) := ⟨i1, i2, (@total_spec_object_get_prop_2_3 v2 v3 v4 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_get_prop_1" [(@F.builtin_get_prop_default_0).val,v2.val,v3.val] i3)))) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _scope entry _prior => by
    have i3 : (@F.spec_object_get_prop_2_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5))).val.ok = true := entry.2.2
    exact ⟨(first (rest (rest (inputs "spec_object_get_prop_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val] i3)))), noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_prop_2_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v1 v2 (F.spec_object_get_prop_3_3 v3 v4 v5) v6) := ⟨(first (inputs "object_proto" [v1.val,v3.val,v5.val] (positive g1))), i2, (@total_spec_object_get_prop_3_3 v3 v4 v5 (Witness.total v3 rfl) (first (rest (inputs "spec_object_get_prop_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3))) (first (rest (rest (inputs "object_proto" [v1.val,v3.val,v5.val] (positive g1)))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 _v2 _v3 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_dret_2 v0 (@F.full_descriptor_undef_0) i1 (@total_full_descriptor_undef_0).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_prop_3_3 v2 v3 (@F.value_object_1 v4)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_object_get_prop_2 v4 v3) v5) := ⟨i1, i2, (@total_spec_object_get_prop_2 v4 v3 (Witness.total v4 rfl) (first (rest (inputs "spec_object_get_prop_3" [v2.val,v3.val,(@F.value_object_1 v4).val] i3)))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 _v2 _v3 _v4 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_ret_2 (.seq .t_value) v0 (@F.nil_0 .t_value) i1 (@total_nil_0 .t_value).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v1 (F.spec_to_string_1 (F.JsNumber_of_int_1 v3)) v5) := ⟨i1, i2, (@total_spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3))) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v3)) (primNumber (@F.JsNumber_of_int_1 v3) (numberOfInt v3 (Stored.integerFits v3 (first (inputs "<" [v3.val,v4.val] (positive g1))))))))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    have h3 : Inputs (.spec v0 v1 (F.spec_function_proto_apply_get_args_1_4 v2 v3 v4 v5) v6) := ⟨i1, i2, (@total_spec_function_proto_apply_get_args_1_4 v2 v3 v4 v5 (Witness.total v2 rfl) (first (inputs "<" [v3.val,v4.val] (positive g1))) (first (rest (inputs "<" [v3.val,v4.val] (positive g1)))) d2).2⟩
    have d3 : v6.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_apply_get_args_1_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_get_2 v3 v6) v7) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3))))))), i2, (@total_spec_object_get_2 v3 v6 (Witness.total v3 rfl) (first (inputs "prim_string" [v6.val] (first (inputs "value_prim" [(@F.prim_string_1 v6).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v6)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3))))))))))))))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    have h2 : Inputs (.spec v1 v2 (F.spec_function_proto_apply_get_args_2_4 v3 v4 v5 v7) v8) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3))))))), i2, (@total_spec_function_proto_apply_get_args_2_4 v3 v4 v5 v7 (Witness.total v3 rfl) (first (rest (inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3))) (first (rest (rest (inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3)))) d1).2⟩
    have d2 : v8.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_apply_get_args_2_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)))).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_function_proto_apply_get_args_3 v3 (F.sym40 v4 (F.sym45)) v5) v7) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))))), i2, (@total_spec_function_proto_apply_get_args_3 v3 (@F.sym40 v4 (@F.sym45)) v5 (Witness.total v3 rfl) (SiteModel.Rep.clean (plusRep v4 (@F.sym45) (Stored.integerFits v4 (first (rest (inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3)))) (oneRep))) (first (rest (rest (inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    have h2 : Inputs (.spec v1 v2 (F.spec_function_proto_apply_get_args_3_2 v6 v7) v8) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))))), i2, (@total_spec_function_proto_apply_get_args_3_2 v6 v7 (first (inputs "resvalue_value" [v6.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v6).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3)))))))))))) d1).2⟩
    have d2 : v8.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _scope entry _prior => by
    have i3 : (@F.spec_function_proto_apply_get_args_3_2 v3 (@F.ret_2 (.seq .t_value) v1 v4)).val.ok = true := entry.2.2
    exact ⟨(@total_ret_2 (.seq .t_value) v1 (@F.sym47 .t_value v3 v4) (first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_function_proto_apply_get_args_3" [v3.val,(@F.ret_2 (.seq .t_value) v1 v4).val] i3))))) (@total_sym47 .t_value v3 v4 (first (inputs "spec_function_proto_apply_get_args_3" [v3.val,(@F.ret_2 (.seq .t_value) v1 v4).val] i3)) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_function_proto_apply_get_args_3" [v3.val,(@F.ret_2 (.seq .t_value) v1 v4).val] i3))))))).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 g1 _scope entry prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_bind_length_2 v2 v3).val.ok = true := entry.2.2
    have h2 : Inputs (.spec v0 v1 (F.spec_function_proto_bind_length_1_2 v2 v3) v4) := ⟨(first (rest (inputs "object_method" [(@F.object_class__0).val,v0.val,v2.val,(@F.lit10).val] (positive g1)))), i2, (@total_spec_function_proto_bind_length_1_2 v2 v3 (Witness.total v2 rfl) (first (rest (inputs "spec_function_proto_bind_length" [v2.val,v3.val] i3)))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 _v3 v4 g1 _g2 _scope _entry _prior => by
    exact ⟨(@total_ret_2 .t_int v0 (@F.sym36 (@F.sym44)) (first (rest (inputs "object_method" [(@F.object_class__0).val,v0.val,v2.val,v4.val] (positive g1)))) (@total_sym36 (@F.sym44) (@total_sym44).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_bind_length_1_2 v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit27)) v4) := ⟨i1, i2, (@total_spec_object_get_2 v2 (@F.lit27) (Witness.total v2 rfl) (@total_lit27).2).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.spec v0 v1 (F.spec_function_proto_bind_length_2_2 v3 v4) v5) := ⟨i1, i2, (@total_spec_function_proto_bind_length_2_2 v3 v4 (first (rest (inputs "spec_function_proto_bind_length_1" [v2.val,v3.val] i3))) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_bind_length_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))))).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_to_int32_1 v6) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (rest (inputs "spec_function_proto_bind_length_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))))), i2, (@total_spec_to_int32_1 (@F.value_prim_1 (@F.prim_number_1 v6)) (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v6)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (rest (inputs "spec_function_proto_bind_length_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))))))))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.spec v1 v2 (F.spec_function_proto_bind_length_3_2 v5 v3) v4) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (rest (inputs "spec_function_proto_bind_length_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))))), i2, (@total_spec_function_proto_bind_length_3_2 v5 v3 d1 (first (inputs "spec_function_proto_bind_length_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _g1 _scope entry _prior => by
    have i3 : (@F.spec_function_proto_bind_length_3_2 (@F.ret_2 .t_int v1 v3) v4).val.ok = true := entry.2.2
    exact ⟨(@total_ret_2 .t_int v1 (@F.sym36 (@F.sym44)) (first (inputs "ret" [v1.val,v3.val] (first (inputs "spec_function_proto_bind_length_3" [(@F.ret_2 .t_int v1 v3).val,v4.val] i3)))) (@total_sym36 (@F.sym44) (@total_sym44).2).2).2, noneReady⟩)
  (fun _v0 v1 _v2 v3 v4 _g1 _scope entry _prior => by
    have i3 : (@F.spec_function_proto_bind_length_3_2 (@F.ret_2 .t_int v1 v3) v4).val.ok = true := entry.2.2
    exact ⟨(@total_ret_2 .t_int v1 (@F.sym36 (@F.sym43 v3 (@F.length_1 .t_value v4))) (first (inputs "ret" [v1.val,v3.val] (first (inputs "spec_function_proto_bind_length_3" [(@F.ret_2 .t_int v1 v3).val,v4.val] i3)))) (SiteModel.Rep.clean (keepInt (@F.sym43 v3 (@F.length_1 .t_value v4)) (minusRep v3 (@F.length_1 .t_value v4) (Stored.integerFits v3 (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "spec_function_proto_bind_length_3" [(@F.ret_2 .t_int v1 v3).val,v4.val] i3)))))) (widthRep v4 (first (rest (inputs "spec_function_proto_bind_length_3" [(@F.ret_2 .t_int v1 v3).val,v4.val] i3)))))))).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_vtsfj_2 v2 v3).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_to_string_1 v3) v4) := ⟨i1, i2, (@total_spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3))) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v3)) (primNumber (@F.JsNumber_of_int_1 v3) (numberOfInt v3 (Stored.integerFits v3 (first (rest (inputs "spec_call_array_proto_join_vtsfj" [v2.val,v3.val] i3))))))))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.spec v0 v1 (F.spec_call_array_proto_join_vtsfj_1_2 v2 v4) v5) := ⟨i1, i2, (@total_spec_call_array_proto_join_vtsfj_1_2 v2 v4 (Witness.total v2 rfl) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_vtsfj_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_get_2 v3 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_object_get_2 v3 v4 (Witness.total v3 rfl) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.spec v1 v2 (F.spec_call_array_proto_join_vtsfj_2_2 v3 v5) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_call_array_proto_join_vtsfj_2_2 v3 v5 (Witness.total v3 rfl) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _g1 _scope entry _prior => by
    have i3 : (@F.spec_call_array_proto_join_vtsfj_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    exact ⟨(@total_ret_2 .t_string v1 (@F.lit1) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))) (@total_lit1).2).2, noneReady⟩)
  step

theorem transferFamily39 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family39 cfg g xs) : Transfer g xs :=
  Execution.Family39.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_vtsfj_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_to_string_1 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))), i2, (@total_spec_to_string_1 v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))))))))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    have h3 : Inputs (.spec v1 v2 (F.spec_call_array_proto_join_vtsfj_3_1 v5) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))), i2, (@total_spec_call_array_proto_join_vtsfj_3_1 v5 d2).2⟩
    have d3 : v6.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 _v2 _v3 v4 _scope entry _prior => by
    have i3 : (@F.spec_call_array_proto_join_vtsfj_3_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    exact ⟨(@total_ret_2 .t_string v1 v4 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_array_proto_join_vtsfj_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_array_proto_join_vtsfj_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))))))).2, noneReady⟩)
  step

end JsProof.JSCert.Typed.Total.Site.Visible
