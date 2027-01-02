import JSitePlainTransfer

namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total Total.Site Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily30 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family30 cfg g xs) : Transfer g xs :=
  Execution.Family30.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_has_instance_after_bind_1_2 v2 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v4.val] := projected (k:="spec_function_has_instance_after_bind_1") (xs:=[v2.val,v4.val]) r741 i3 before.2.2
    have z4 : Free (@F.Some_1 .t_object_loc v3).val := objectMethod (@F.object_target_function__0) v0 v2 (@F.Some_1 .t_object_loc v3) g1 before.1
    have z5 : FreeList [v3.val] := projected (k:="Some") (xs:=[v3.val]) r70 (@total_Some_1 .t_object_loc v3 (Witness.total v3 rfl)).2 z4
    have z6 : Free (@F.spec_function_has_instance_after_bind_2_2 v3 v4).val := assembled (k:="spec_function_has_instance_after_bind_2") (xs:=[v3.val,v4.val]) r742 ⟨z5.1, z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_function_has_instance_after_bind_2_2 v3 v4) v5) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_target_function__0).val,v0.val,v2.val,(@F.Some_1 .t_object_loc v3).val] (positive g1)))), i2, (@total_spec_function_has_instance_after_bind_2_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "spec_function_has_instance_after_bind_1" [v2.val,v4.val] i3)))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z9 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 _v3 v4 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have z5 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z6 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z5, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_has_instance__0).val,v0.val,v2.val,(@F.None_0 .t_builtin_has_instance).val] (positive g1)))), i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z9 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_has_instance_after_bind_2_2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val] := projected (k:="spec_function_has_instance_after_bind_2") (xs:=[v3.val,v4.val]) r742 i3 before.2.2
    have z4 : Free (@F.Some_1 .t_builtin_has_instance v2).val := objectMethod (@F.object_has_instance__0) v0 v3 (@F.Some_1 .t_builtin_has_instance v2) g1 before.1
    have z5 : FreeList [v2.val] := projected (k:="Some") (xs:=[v2.val]) r70 (@total_Some_1 .t_builtin_has_instance v2 (Witness.total v2 rfl)).2 z4
    have z6 : Free (@F.spec_object_has_instance_1_3 v2 v3 v4).val := assembled (k:="spec_object_has_instance_1") (xs:=[v2.val,v3.val,v4.val]) r840 ⟨z5.1, z3.1, z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_has_instance_1_3 v2 v3 v4) v5) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_has_instance__0).val,v0.val,v3.val,(@F.Some_1 .t_builtin_has_instance v2).val] (positive g1)))), i2, (@total_spec_object_has_instance_1_3 v2 v3 v4 (Witness.total v2 rfl) (Witness.total v3 rfl) (first (rest (inputs "spec_function_has_instance_after_bind_2" [v3.val,v4.val] i3)))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z9 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_array_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_array_0).val,v2.val,v3.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_array_0).val,v2.val,v3.val]) r655 i3 before.2.2
    have z4 : Free (@F.spec_construct_prealloc_2 (@F.prealloc_array_0) v3).val := assembled (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_array_0).val,v3.val]) r666 ⟨z3.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_array_0) v3) v4) := ⟨⟨i1, i2, (@total_spec_construct_prealloc_2 (@F.prealloc_array_0) v3 (@total_prealloc_array_0).2 (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_0).val,v2.val,v3.val] i3))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_array_0) v2).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_array_0).val,v2.val] := projected (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_array_0).val,v2.val]) r666 i3 before.2.2
    have z5 : Free (@F.spec_call_array_new_1_1 v2).val := assembled (k:="spec_call_array_new_1") (xs:=[v2.val]) r547 ⟨z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_array_new_1_1 v2) v3) := ⟨⟨i1, i2, (@total_spec_call_array_new_1_1 v2 (transfer g1 (@total_nil_0 .t_value).2)).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z8 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 _v3 _v4 _v5 v6 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_array_0) v2).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_array_0).val,v2.val] := projected (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_array_0).val,v2.val]) r666 i3 before.2.2
    have z7 : Free (@F.spec_call_array_new_1_1 v2).val := assembled (k:="spec_call_array_new_1") (xs:=[v2.val]) r547 ⟨z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_array_new_1_1 v2) v6) := ⟨⟨i1, i2, (@total_spec_call_array_new_1_1 v2 (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_array_0).val,v2.val] i3)))).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z10 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 g2 g3 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_new_1_1 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val] := projected (k:="spec_call_array_new_1") (xs:=[v3.val]) r547 i3 before.2.2
    have z4 : Free (@F.lit7).val := bounded_string (@F.lit7) (@total_lit7).2
    have z5 : Free (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7)).val := @make_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) z4
    have z6 : Free v5.val := moved g1 z5
    have z7 : Free (@F.builtin_define_own_prop_array_0).val := assembled (k:="builtin_define_own_prop_array") (xs:=[]) r124 trivial
    have z8 : Free (@F.object_for_array_2 v5 (@F.builtin_define_own_prop_array_0)).val := @make_object_for_array_2 v5 (@F.builtin_define_own_prop_array_0) z6 z7
    have z9 : Free v4.val := moved g2 z8
    have z10 : Free (@F.object_alloc_2 v0 v4).val := @make_object_alloc_2 v0 v4 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v4 i1 (transfer g2 (by exact (@total_object_for_array_2 v5 (@F.builtin_define_own_prop_array_0) (transfer g1 (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2).2) (@total_builtin_define_own_prop_array_0).2 (shapeObj v5 (transferRep g1 (newRep (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2)))).2)) w_0_0 w_0_1 w_0_2 w_0_3).2) before.1 z9
    have z11 : Free (@F.sym42 .t_object_loc .t_state v6 v1).val := moved g3 z10
    have z12 : FreeList [v6.val,v1.val] := projected (k:=",") (xs:=[v6.val,v1.val]) r42 (transfer g3 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v4 i1 (transfer g2 (by exact (@total_object_for_array_2 v5 (@F.builtin_define_own_prop_array_0) (transfer g1 (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2).2) (@total_builtin_define_own_prop_array_0).2 (shapeObj v5 (transferRep g1 (newRep (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2)))).2)) w_0_0 w_0_1 w_0_2 w_0_3).2)) z11
    have z13 : Free (@F.spec_call_array_new_2_2 v6 v3).val := assembled (k:="spec_call_array_new_2") (xs:=[v6.val,v3.val]) r548 ⟨z12.1, z3.1, trivial⟩
    have h4 : Ready (.expr v1 v2 (F.spec_call_array_new_2_2 v6 v3) v7) := ⟨⟨(first (rest (inputs "," [v6.val,v1.val] (transfer g3 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v4 i1 (transfer g2 (by exact (@total_object_for_array_2 v5 (@F.builtin_define_own_prop_array_0) (transfer g1 (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2).2) (@total_builtin_define_own_prop_array_0).2 (shapeObj v5 (transferRep g1 (newRep (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2)))).2)) w_0_0 w_0_1 w_0_2 w_0_3).2))))), i2, (@total_spec_call_array_new_2_2 v6 v3 (Witness.total v6 rfl) (first (inputs "spec_call_array_new_1" [v3.val] i3))).2⟩, ⟨z12.2.1, before.2.1, z13⟩⟩
    have d4 : v7.val.ok = true := (firstChild prior h4).1
    have z16 : Free v7.val := (firstChild prior h4).2
    exact ⟨⟨d4, z16⟩, oneMore h4⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_new_2_2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val] := projected (k:="spec_call_array_new_2") (xs:=[v3.val,v4.val]) r548 i3 before.2.2
    have z4 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4))).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4))) (first (inputs "value_prim" [(@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4))).val] (first (inputs "attributes_data_intro" [(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))).val,(@F.true_0).val,(@F.false_0).val,(@F.false_0).val] (first (inputs "attributes_data_of" [(@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0)).val] (first (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0))).val,v1.val] (positive g1))))))))))))
    have z5 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4))) z4
    have z6 : Free (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0)).val := @make_attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0) (first (inputs "attributes_data_of" [(@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0)).val] (first (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0))).val,v1.val] (positive g1)))))))) z5
    have z7 : Free (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0))).val := @make_attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0)) z6
    have z8 : Free v1.val := written v0 v3 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0))) v1 g1 before.1 z7
    have z9 : Free (@F.sym44).val := bounded_int (@F.sym44) (@total_sym44).2
    have z10 : Free (@F.spec_call_array_new_3_3 v3 v4 (@F.sym44)).val := assembled (k:="spec_call_array_new_3") (xs:=[v3.val,v4.val,(@F.sym44).val]) r549 ⟨z3.1, z3.2.1, z9, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_array_new_3_3 v3 v4 (F.sym44)) v5) := ⟨⟨(first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0))).val,v1.val] (positive g1))))))), i2, (@total_spec_call_array_new_3_3 v3 v4 (@F.sym44) (Witness.total v3 rfl) (first (inputs "length" [v4.val] (first (inputs "JsNumber.of_int" [(@F.length_1 .t_value v4).val] (first (inputs "prim_number" [(@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)).val] (first (inputs "value_prim" [(@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4))).val] (first (inputs "attributes_data_intro" [(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))).val,(@F.true_0).val,(@F.false_0).val,(@F.false_0).val] (first (inputs "attributes_data_of" [(@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0)).val] (first (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0))).val,v1.val] (positive g1)))))))))))))))))) (@total_sym44).2).2⟩, ⟨z8, before.2.1, z10⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z13 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z13⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_new_3_3 v3 (@F.sym47 .t_value v4 v5) v6).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.sym47 .t_value v4 v5).val,v6.val] := projected (k:="spec_call_array_new_3") (xs:=[v3.val,(@F.sym47 .t_value v4 v5).val,v6.val]) r549 i3 before.2.2
    have z4 : FreeList [v4.val,v5.val] := @expose_sym47 .t_value v4 v5 rfl (first (rest (inputs "spec_call_array_new_3" [v3.val,(@F.sym47 .t_value v4 v5).val,v6.val] i3))) z3.2.1
    have z5 : Free (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0)).val := @make_attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0) (first (inputs "attributes_data_of" [(@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0)).val] (first (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.JsNumber_to_string_1 (@F.JsNumber_of_int_1 v6)).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0))).val,v1.val] (positive g1)))))))) z4.1
    have z6 : Free (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0))).val := @make_attributes_data_of_1 (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0)) z5
    have z7 : Free v1.val := written v0 v3 (@F.JsNumber_to_string_1 (@F.JsNumber_of_int_1 v6)) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0))) v1 g1 before.1 z6
    have z8 : Free (@F.sym40 v6 (@F.sym45)).val := bounded_int (@F.sym40 v6 (@F.sym45)) (SiteModel.Rep.clean (plusRep v6 (@F.sym45) (Stored.integerFits v6 (first (inputs "JsNumber.of_int" [v6.val] (first (inputs "JsNumber.to_string" [(@F.JsNumber_of_int_1 v6).val] (first (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.JsNumber_to_string_1 (@F.JsNumber_of_int_1 v6)).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0))).val,v1.val] (positive g1)))))))))) (oneRep)))
    have z9 : Free (@F.spec_call_array_new_3_3 v3 v5 (@F.sym40 v6 (@F.sym45))).val := assembled (k:="spec_call_array_new_3") (xs:=[v3.val,v5.val,(@F.sym40 v6 (@F.sym45)).val]) r549 ⟨z3.1, z4.2.1, z8, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_array_new_3_3 v3 v5 (F.sym40 v6 (F.sym45))) v7) := ⟨⟨(first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.JsNumber_to_string_1 (@F.JsNumber_of_int_1 v6)).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0))).val,v1.val] (positive g1))))))), i2, (@total_spec_call_array_new_3_3 v3 v5 (@F.sym40 v6 (@F.sym45)) (Witness.total v3 rfl) (first (rest (inputs "::" [v4.val,v5.val] (first (rest (inputs "spec_call_array_new_3" [v3.val,(@F.sym47 .t_value v4 v5).val,v6.val] i3)))))) (SiteModel.Rep.clean (plusRep v6 (@F.sym45) (Stored.integerFits v6 (first (rest (rest (inputs "spec_call_array_new_3" [v3.val,(@F.sym47 .t_value v4 v5).val,v6.val] i3))))) (oneRep)))).2⟩, ⟨z7, before.2.1, z9⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z12 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z12⟩, oneMore h2⟩)
  (fun v0 _v1 v2 v3 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_call_array_new_3_3 v2 (@F.nil_0 .t_value) v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.nil_0 .t_value).val,v3.val] := projected (k:="spec_call_array_new_3") (xs:=[v2.val,(@F.nil_0 .t_value).val,v3.val]) r549 i3 before.2.2
    have z4 : Free (@F.value_object_1 v2).val := @make_value_object_1 v2 z3.1
    have z5 : Free (@F.resvalue_value_1 (@F.value_object_1 v2)).val := @make_resvalue_value_1 (@F.value_object_1 v2) z4
    have z6 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) z5
    have z7 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) before.1 z6
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) (@total_resvalue_value_1 (@F.value_object_1 v2) (@total_value_object_1 v2 (Witness.total v2 rfl)).2).2).2).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_array_0) v2).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_array_0).val,v2.val] := projected (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_array_0).val,v2.val]) r666 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val := moved g1.symm z3.2.1
    have z5 : FreeList [v3.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v3 (@F.nil_0 .t_value) rfl (transfer g1.symm (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_array_0).val,v2.val] i3)))) z4
    have z6 : Free (@F.spec_call_array_new_single_1_1 v3).val := assembled (k:="spec_call_array_new_single_1") (xs:=[v3.val]) r550 ⟨z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_array_new_single_1_1 v3) v4) := ⟨⟨i1, i2, (@total_spec_call_array_new_single_1_1 v3 (first (inputs "::" [v3.val,(@F.nil_0 .t_value).val] (transfer g1.symm (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_array_0).val,v2.val] i3))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z9 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 g2 g3 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_new_single_1_1 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val] := projected (k:="spec_call_array_new_single_1") (xs:=[v3.val]) r550 i3 before.2.2
    have z4 : Free (@F.lit7).val := bounded_string (@F.lit7) (@total_lit7).2
    have z5 : Free (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7)).val := @make_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) z4
    have z6 : Free v5.val := moved g1 z5
    have z7 : Free (@F.builtin_define_own_prop_array_0).val := assembled (k:="builtin_define_own_prop_array") (xs:=[]) r124 trivial
    have z8 : Free (@F.object_for_array_2 v5 (@F.builtin_define_own_prop_array_0)).val := @make_object_for_array_2 v5 (@F.builtin_define_own_prop_array_0) z6 z7
    have z9 : Free v4.val := moved g2 z8
    have z10 : Free (@F.object_alloc_2 v0 v4).val := @make_object_alloc_2 v0 v4 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v4 i1 (transfer g2 (by exact (@total_object_for_array_2 v5 (@F.builtin_define_own_prop_array_0) (transfer g1 (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2).2) (@total_builtin_define_own_prop_array_0).2 (shapeObj v5 (transferRep g1 (newRep (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2)))).2)) w_0_0 w_0_1 w_0_2 w_0_3).2) before.1 z9
    have z11 : Free (@F.sym42 .t_object_loc .t_state v6 v1).val := moved g3 z10
    have z12 : FreeList [v6.val,v1.val] := projected (k:=",") (xs:=[v6.val,v1.val]) r42 (transfer g3 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v4 i1 (transfer g2 (by exact (@total_object_for_array_2 v5 (@F.builtin_define_own_prop_array_0) (transfer g1 (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2).2) (@total_builtin_define_own_prop_array_0).2 (shapeObj v5 (transferRep g1 (newRep (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2)))).2)) w_0_0 w_0_1 w_0_2 w_0_3).2)) z11
    have z13 : Free (@F.spec_call_array_new_single_2_2 v6 v3).val := assembled (k:="spec_call_array_new_single_2") (xs:=[v6.val,v3.val]) r551 ⟨z12.1, z3.1, trivial⟩
    have h4 : Ready (.expr v1 v2 (F.spec_call_array_new_single_2_2 v6 v3) v7) := ⟨⟨(first (rest (inputs "," [v6.val,v1.val] (transfer g3 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v4 i1 (transfer g2 (by exact (@total_object_for_array_2 v5 (@F.builtin_define_own_prop_array_0) (transfer g1 (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2).2) (@total_builtin_define_own_prop_array_0).2 (shapeObj v5 (transferRep g1 (newRep (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2)))).2)) w_0_0 w_0_1 w_0_2 w_0_3).2))))), i2, (@total_spec_call_array_new_single_2_2 v6 v3 (Witness.total v6 rfl) (first (inputs "spec_call_array_new_single_1" [v3.val] i3))).2⟩, ⟨z12.2.1, before.2.1, z13⟩⟩
    have d4 : v7.val.ok = true := (firstChild prior h4).1
    have z16 : Free v7.val := (firstChild prior h4).2
    exact ⟨⟨d4, z16⟩, oneMore h4⟩)
  (fun v0 v1 v2 _v3 v4 v5 _gextra1 g2 g3 entry before _prior => by
    have i3 : (@F.spec_call_array_new_single_2_2 v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v5.val] := projected (k:="spec_call_array_new_single_2") (xs:=[v4.val,v5.val]) r551 i3 before.2.2
    have z4 : Free (@F.attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0)).val := @make_attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0) (first (inputs "attributes_data_of" [(@F.attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0)).val] (first (rest (rest (rest (inputs "object_set_property" [v0.val,v4.val,(@F.lit3).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0))).val,v1.val] (positive g2)))))))) z3.2.1
    have z5 : Free (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0))).val := @make_attributes_data_of_1 (@F.attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0)) z4
    have z6 : Free v1.val := written v0 v4 (@F.lit3) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0))) v1 g2 before.1 z5
    have z7 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45))).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45))) (SiteModel.Rep.clean (primNumber (@F.JsNumber_of_int_1 (@F.sym45)) (numberOfInt (@F.sym45) (oneRep))))
    have z8 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45))) z7
    have z9 : Free (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0)).val := @make_attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0) (SiteModel.Rep.clean (dataIntro (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45))) (primNumber (@F.JsNumber_of_int_1 (@F.sym45)) (numberOfInt (@F.sym45) (oneRep)))) (@total_true_0).2 (@total_false_0).2 (@total_false_0).2)) z8
    have z10 : Free (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0))).val := @make_attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0)) z9
    have z11 : Free v2.val := written v1 v4 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0))) v2 g3 z6 z10
    have z12 : Free (@F.value_object_1 v4).val := @make_value_object_1 v4 z3.1
    have z13 : Free (@F.resvalue_value_1 (@F.value_object_1 v4)).val := @make_resvalue_value_1 (@F.value_object_1 v4) z12
    have z14 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)) z13
    have z15 : Free (@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val := @make_out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) z11 z14
    exact ⟨⟨(@total_out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) (first (rest (rest (rest (rest (inputs "object_set_property" [v1.val,v4.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0))).val,v2.val] (positive g3))))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)) (@total_resvalue_value_1 (@F.value_object_1 v4) (@total_value_object_1 v4 (Witness.total v4 rfl)).2).2).2).2, z15⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_new_single_2_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_call_array_new_single_2") (xs:=[v2.val,v3.val]) r551 i3 before.2.2
    have z4 : Free (@F.value_prim_1 (@F.prim_number_1 v5)).val := moved g1.symm z3.2.1
    have z6 : Free (@F.spec_to_uint32_1 (@F.value_prim_1 (@F.prim_number_1 v5))).val := assembled (k:="spec_to_uint32") (xs:=[(@F.value_prim_1 (@F.prim_number_1 v5)).val]) r901 ⟨z4, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_to_uint32_1 v5) v6) := ⟨⟨i1, i2, (@total_spec_to_uint32_1 (@F.value_prim_1 (@F.prim_number_1 v5)) (transfer g1.symm (first (rest (inputs "spec_call_array_new_single_2" [v2.val,v3.val] i3))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z9 : Free v6.val := (firstChild prior h2).2
    have z10 : Free v5.val := bounded_number v5 (first (inputs "prim_number" [v5.val] (first (inputs "value_prim" [(@F.prim_number_1 v5).val] (transfer g1.symm (first (rest (inputs "spec_call_array_new_single_2" [v2.val,v3.val] i3))))))))
    have z11 : Free (@F.spec_call_array_new_single_3_3 v2 v5 v6).val := assembled (k:="spec_call_array_new_single_3") (xs:=[v2.val,v5.val,v6.val]) r552 ⟨z3.1, z10, z9, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_call_array_new_single_3_3 v2 v5 v6) v4) := ⟨⟨i1, i2, (@total_spec_call_array_new_single_3_3 v2 v5 v6 (Witness.total v2 rfl) (first (inputs "prim_number" [v5.val] (first (inputs "value_prim" [(@F.prim_number_1 v5).val] (transfer g1.symm (first (rest (inputs "spec_call_array_new_single_2" [v2.val,v3.val] i3)))))))) d2).2⟩, ⟨before.1, before.2.1, z11⟩⟩
    have d3 : v4.val.ok = true := (later prior h3).1
    have z14 : Free v4.val := (later prior h3).2
    exact ⟨⟨d3, z14⟩, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _gextra1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_new_single_3_3 v3 v4 (@F.ret_2 .t_int v1 v5)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] := projected (k:="spec_call_array_new_single_3") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val]) r552 i3 before.2.2
    have z4 : FreeList [v1.val,v5.val] := @expose_ret_2 .t_int v1 v5 (first (rest (rest (inputs "spec_call_array_new_single_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))) z3.2.2.1
    have z5 : Free (@F.spec_call_array_new_single_4_2 v3 v5).val := assembled (k:="spec_call_array_new_single_4") (xs:=[v3.val,v5.val]) r553 ⟨z3.1, z4.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_array_new_single_4_2 v3 v5) v6) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_call_array_new_single_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))), i2, (@total_spec_call_array_new_single_4_2 v3 v5 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_call_array_new_single_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))))).2⟩, ⟨z4.1, before.2.1, z5⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z8 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 _v2 v3 v4 g1 entry before _prior => by
    have i3 : (@F.spec_call_array_new_single_4_2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val] := projected (k:="spec_call_array_new_single_4") (xs:=[v3.val,v4.val]) r553 i3 before.2.2
    have z4 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) (first (inputs "value_prim" [(@F.prim_number_1 (@F.JsNumber_of_int_1 v4)).val] (first (inputs "attributes_data_intro" [(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))).val,(@F.true_0).val,(@F.false_0).val,(@F.false_0).val] (first (inputs "attributes_data_of" [(@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0)).val] (first (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0))).val,v1.val] (positive g1))))))))))))
    have z5 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) z4
    have z6 : Free (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0)).val := @make_attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0) (first (inputs "attributes_data_of" [(@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0)).val] (first (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0))).val,v1.val] (positive g1)))))))) z5
    have z7 : Free (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0))).val := @make_attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0)) z6
    have z8 : Free v1.val := written v0 v3 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0))) v1 g1 before.1 z7
    have z9 : Free (@F.value_object_1 v3).val := @make_value_object_1 v3 z3.1
    have z10 : Free (@F.resvalue_value_1 (@F.value_object_1 v3)).val := @make_resvalue_value_1 (@F.value_object_1 v3) z9
    have z11 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) z10
    have z12 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) z8 z11
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0))).val,v1.val] (positive g1))))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2, z12⟩, noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _gextra1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_new_single_3_3 v3 v4 (@F.ret_2 .t_int v1 v5)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] := projected (k:="spec_call_array_new_single_3") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val]) r552 i3 before.2.2
    have z4 : FreeList [v1.val,v5.val] := @expose_ret_2 .t_int v1 v5 (first (rest (rest (inputs "spec_call_array_new_single_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))) z3.2.2.1
    have z5 : Free (@F.native_error_range_0).val := bounded_native_error (@F.native_error_range_0) (@total_native_error_range_0).2
    have z6 : Free (@F.spec_error_1 (@F.native_error_range_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_range_0).val]) r718 ⟨z5, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_error_1 (F.native_error_range_0)) v6) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_call_array_new_single_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))), i2, (@total_spec_error_1 (@F.native_error_range_0) (@total_native_error_range_0).2).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z9 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_array_is_array_0) v2 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_array_is_array_0).val,v2.val,v4.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_array_is_array_0).val,v2.val,v4.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v5 (@F.nil_0 .t_value)).val := fromArgs v4 (@F.sym47 .t_value v5 (@F.nil_0 .t_value)) g1 z3.2.2.1
    have z5 : FreeList [v5.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v5 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v4.val,(@F.sym47 .t_value v5 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.spec_call_array_is_array_1_1 v5).val := assembled (k:="spec_call_array_is_array_1") (xs:=[v5.val]) r545 ⟨z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_array_is_array_1_1 v5) v3) := ⟨⟨i1, i2, (@total_spec_call_array_is_array_1_1 v5 (first (inputs "::" [v5.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v4.val,(@F.sym47 .t_value v5 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z9 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 _v1 _v2 _g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z4 : Free (@F.prim_bool_1 (@F.false_0)).val := bounded_prim (@F.prim_bool_1 (@F.false_0)) (SiteModel.Rep.clean (primBool (@F.false_0) (noRep)))
    have z5 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.false_0)) z4
    have z6 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) before.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 _v2 v3 v4 v5 _g1 g2 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have z5 : Free v4.val := objectMethod (@F.object_class__0) v0 v3 v4 g2 before.1
    have z6 : Free (@F.spec_call_array_is_array_2_3_1 v4).val := assembled (k:="spec_call_array_is_array_2_3") (xs:=[v4.val]) r546 ⟨z5, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_call_array_is_array_2_3_1 v4) v5) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_class__0).val,v0.val,v3.val,v4.val] (positive g2)))), i2, (@total_spec_call_array_is_array_2_3_1 v4 (first (rest (rest (rest (inputs "object_method" [(@F.object_class__0).val,v0.val,v3.val,v4.val] (positive g2))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d3 : v5.val.ok = true := (firstChild prior h3).1
    have z9 : Free v5.val := (firstChild prior h3).2
    exact ⟨⟨d3, z9⟩, oneMore h3⟩)
  (fun v0 _v1 _v2 _g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z5 : Free (@F.prim_bool_1 (@F.true_0)).val := bounded_prim (@F.prim_bool_1 (@F.true_0)) (@total_prim_bool_1 (@F.true_0) (@total_true_0).2).2
    have z6 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.true_0)) z5
    have z7 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) z7
    have z9 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) before.1 z8
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, z9⟩, noMore⟩)
  (fun v0 _v1 _v2 _gextra1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z4 : Free (@F.prim_bool_1 (@F.false_0)).val := bounded_prim (@F.prim_bool_1 (@F.false_0)) (SiteModel.Rep.clean (primBool (@F.false_0) (noRep)))
    have z5 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.false_0)) z4
    have z6 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) before.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_array_proto_to_string_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_array_proto_to_string_0).val,v2.val,v3.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_array_proto_to_string_0).val,v2.val,v3.val]) r655 i3 before.2.2
    have z4 : Free (@F.spec_to_object_1 v2).val := assembled (k:="spec_to_object") (xs:=[v2.val]) r894 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_to_object_1 v2 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_to_string_0).val,v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_call_array_proto_to_string_1 v4).val := assembled (k:="spec_call_array_proto_to_string") (xs:=[v4.val]) r586 ⟨z7, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_array_proto_to_string_1 v4) v5) := ⟨⟨i1, i2, (@total_spec_call_array_proto_to_string_1 v4 d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z11 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_to_string_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] := projected (k:="spec_call_array_proto_to_string") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val]) r586 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "spec_call_array_proto_to_string" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)) z3.1
    have z7 : Free v3.val := bounded_object_loc v3 (Witness.total v3 rfl)
    have z8 : Free (@F.lit26).val := bounded_string (@F.lit26) (@total_lit26).2
    have z9 : Free (@F.spec_object_get_2 v3 (@F.lit26)).val := assembled (k:="spec_object_get") (xs:=[v3.val,(@F.lit26).val]) r828 ⟨z7, z8, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit26)) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_to_string" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))), i2, (@total_spec_object_get_2 v3 (@F.lit26) (Witness.total v3 rfl) (@total_lit26).2).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z12 : Free v5.val := (firstChild prior h1).2
    have z13 : Free (@F.spec_call_array_proto_to_string_1_2 v3 v5).val := assembled (k:="spec_call_array_proto_to_string_1") (xs:=[v3.val,v5.val]) r587 ⟨z7, z12, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_array_proto_to_string_1_2 v3 v5) v4) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_to_string" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))), i2, (@total_spec_call_array_proto_to_string_1_2 v3 v5 (Witness.total v3 rfl) d1).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z16 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z16⟩, twoMore h1 h2⟩)
  step

theorem transferFamily31 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family31 cfg g xs) : Transfer g xs :=
  Execution.Family31.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_to_string_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] := projected (k:="spec_call_array_proto_to_string_1") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val]) r587 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (first (rest (inputs "spec_call_array_proto_to_string_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))) z3.2.1
    have z7 : Free (@F.prealloc_object_proto_to_string_0).val := bounded_prealloc (@F.prealloc_object_proto_to_string_0) (@total_prealloc_object_proto_to_string_0).2
    have z8 : Free (@F.value_object_1 v3).val := @make_value_object_1 v3 z3.1
    have z9 : Free (@F.nil_0 .t_value).val := @make_nil_0 .t_value
    have z10 : Free (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_to_string_0) (@F.value_object_1 v3) (@F.nil_0 .t_value)).val := assembled (k:="spec_call_prealloc") (xs:=[(@F.prealloc_object_proto_to_string_0).val,(@F.value_object_1 v3).val,(@F.nil_0 .t_value).val]) r655 ⟨z7, z8, z9, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_prealloc_3 (F.prealloc_object_proto_to_string_0) v3 (F.nil_0)) v4) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (inputs "spec_call_array_proto_to_string_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))), i2, (@total_spec_call_prealloc_3 (@F.prealloc_object_proto_to_string_0) (@F.value_object_1 v3) (@F.nil_0 .t_value) (@total_prealloc_object_proto_to_string_0).2 (@total_value_object_1 v3 (Witness.total v3 rfl)).2 (@total_nil_0 .t_value).2).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z13 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z13⟩, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 _g2 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_to_string_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] := projected (k:="spec_call_array_proto_to_string_1") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val]) r587 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (first (rest (inputs "spec_call_array_proto_to_string_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))) z3.2.1
    have z8 : Free v6.val := bounded_object_loc v6 (Witness.total v6 rfl)
    have z9 : Free (@F.value_object_1 v3).val := @make_value_object_1 v3 z3.1
    have z10 : Free (@F.nil_0 .t_value).val := @make_nil_0 .t_value
    have z11 : Free (@F.spec_call_3 v6 (@F.value_object_1 v3) (@F.nil_0 .t_value)).val := assembled (k:="spec_call") (xs:=[v6.val,(@F.value_object_1 v3).val,(@F.nil_0 .t_value).val]) r543 ⟨z8, z9, z10, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.spec_call_3 v6 v3 (F.nil_0)) v4) := ⟨⟨(first (inputs "is_callable" [v1.val,v5.val] (positive g1))), i2, (@total_spec_call_3 v6 (@F.value_object_1 v3) (@F.nil_0 .t_value) (Witness.total v6 rfl) (@total_value_object_1 v3 (Witness.total v3 rfl)).2 (@total_nil_0 .t_value).2).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d3 : v4.val.ok = true := (firstChild prior h3).1
    have z14 : Free v4.val := (firstChild prior h3).2
    exact ⟨⟨d3, z14⟩, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_array_proto_join_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_array_proto_join_0).val,v2.val,v3.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_array_proto_join_0).val,v2.val,v3.val]) r655 i3 before.2.2
    have z4 : Free (@F.spec_to_object_1 v2).val := assembled (k:="spec_to_object") (xs:=[v2.val]) r894 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_to_object_1 v2 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_join_0).val,v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_call_array_proto_join_2 v4 v3).val := assembled (k:="spec_call_array_proto_join") (xs:=[v4.val,v3.val]) r554 ⟨z7, z3.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_array_proto_join_2 v4 v3) v5) := ⟨⟨i1, i2, (@total_spec_call_array_proto_join_2 v4 v3 d1 (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_join_0).val,v2.val,v3.val] i3))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z11 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v6).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v6.val] := projected (k:="spec_call_array_proto_join") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v6.val]) r554 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "spec_call_array_proto_join" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v6.val] i3)) z3.1
    have z7 : Free v3.val := bounded_object_loc v3 (Witness.total v3 rfl)
    have z8 : Free (@F.lit27).val := bounded_string (@F.lit27) (@total_lit27).2
    have z9 : Free (@F.spec_object_get_2 v3 (@F.lit27)).val := assembled (k:="spec_object_get") (xs:=[v3.val,(@F.lit27).val]) r828 ⟨z7, z8, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_join" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v6.val] i3)))), i2, (@total_spec_object_get_2 v3 (@F.lit27) (Witness.total v3 rfl) (@total_lit27).2).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z12 : Free v5.val := (firstChild prior h1).2
    have z13 : Free (@F.spec_call_array_proto_join_1_3 v3 v5 v6).val := assembled (k:="spec_call_array_proto_join_1") (xs:=[v3.val,v5.val,v6.val]) r555 ⟨z7, z12, z3.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_array_proto_join_1_3 v3 v5 v6) v4) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_join" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v6.val] i3)))), i2, (@total_spec_call_array_proto_join_1_3 v3 v5 v6 (Witness.total v3 rfl) d1 (first (rest (inputs "spec_call_array_proto_join" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v6.val] i3)))).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z16 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z16⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_1_3 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v7).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val] := projected (k:="spec_call_array_proto_join_1") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val]) r555 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (rest (inputs "spec_call_array_proto_join_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val] i3))) z3.2.1
    have z5 : FreeList [(@F.resvalue_value_1 v4).val] := @expose_res_normal_1 (@F.resvalue_value_1 v4) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val] i3)))))) z4.2.1
    have z6 : FreeList [v4.val] := @expose_resvalue_value_1 v4 (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val] i3)))))))) z5.1
    have z7 : Free (@F.spec_to_uint32_1 v4).val := assembled (k:="spec_to_uint32") (xs:=[v4.val]) r901 ⟨z6.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_to_uint32_1 v4) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val] i3))))), i2, (@total_spec_to_uint32_1 v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val] i3))))))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z10 : Free v6.val := (firstChild prior h1).2
    have z11 : Free (@F.spec_call_array_proto_join_2_3 v3 v6 v7).val := assembled (k:="spec_call_array_proto_join_2") (xs:=[v3.val,v6.val,v7.val]) r556 ⟨z3.1, z10, z3.2.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_array_proto_join_2_3 v3 v6 v7) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val] i3))))), i2, (@total_spec_call_array_proto_join_2_3 v3 v6 v7 (Witness.total v3 rfl) d1 (first (rest (rest (inputs "spec_call_array_proto_join_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val] i3))))).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z14 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z14⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_2_3 v3 (@F.ret_2 .t_int v1 v4) v6).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.ret_2 .t_int v1 v4).val,v6.val] := projected (k:="spec_call_array_proto_join_2") (xs:=[v3.val,(@F.ret_2 .t_int v1 v4).val,v6.val]) r556 i3 before.2.2
    have z4 : FreeList [v1.val,v4.val] := @expose_ret_2 .t_int v1 v4 (first (rest (inputs "spec_call_array_proto_join_2" [v3.val,(@F.ret_2 .t_int v1 v4).val,v6.val] i3))) z3.2.1
    have z5 : Free (@F.sym47 .t_value v7 (@F.nil_0 .t_value)).val := fromArgs v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value)) g1 z3.2.2.1
    have z6 : FreeList [v7.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v7 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v7 (@F.nil_0 .t_value)).val] (positive g1)))) z5
    have z7 : Free (@F.spec_call_array_proto_join_3_3 v3 v4 v7).val := assembled (k:="spec_call_array_proto_join_3") (xs:=[v3.val,v4.val,v7.val]) r557 ⟨z3.1, z4.2.1, z6.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_array_proto_join_3_3 v3 v4 v7) v5) := ⟨⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_join_2" [v3.val,(@F.ret_2 .t_int v1 v4).val,v6.val] i3))))), i2, (@total_spec_call_array_proto_join_3_3 v3 v4 v7 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_join_2" [v3.val,(@F.ret_2 .t_int v1 v4).val,v6.val] i3)))))) (first (inputs "::" [v7.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v7 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z10 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  (fun v0 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_3_3 v3 v4 v7).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v7.val] := projected (k:="spec_call_array_proto_join_3") (xs:=[v3.val,v4.val,v7.val]) r557 i3 before.2.2
    have z6 : Free (@F.prim_string_1 (@F.lit2)).val := bounded_prim (@F.prim_string_1 (@F.lit2)) (@total_prim_string_1 (@F.lit2) (@total_lit2).2).2
    have z7 : Free (@F.value_prim_1 (@F.prim_string_1 (@F.lit2))).val := @make_value_prim_1 (@F.prim_string_1 (@F.lit2)) z6
    have z8 : Free (@F.spec_to_string_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit2)))).val := assembled (k:="spec_to_string") (xs:=[(@F.value_prim_1 (@F.prim_string_1 (@F.lit2))).val]) r898 ⟨z7, trivial⟩
    have h2 : Ready (.expr v0 v2 (F.spec_to_string_1 (F.lit2)) v6) := ⟨⟨i1, i2, (@total_spec_to_string_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit2))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit2)) (@total_prim_string_1 (@F.lit2) (@total_lit2).2).2).2).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z11 : Free v6.val := (firstChild prior h2).2
    have z12 : Free (@F.spec_call_array_proto_join_4_3 v3 v4 v6).val := assembled (k:="spec_call_array_proto_join_4") (xs:=[v3.val,v4.val,v6.val]) r558 ⟨z3.1, z3.2.1, z11, trivial⟩
    have h3 : Ready (.expr v0 v2 (F.spec_call_array_proto_join_4_3 v3 v4 v6) v5) := ⟨⟨i1, i2, (@total_spec_call_array_proto_join_4_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "spec_call_array_proto_join_3" [v3.val,v4.val,v7.val] i3))) d2).2⟩, ⟨before.1, before.2.1, z12⟩⟩
    have d3 : v5.val.ok = true := (later prior h3).1
    have z15 : Free v5.val := (later prior h3).2
    exact ⟨⟨d3, z15⟩, twoMore h2 h3⟩)
  (fun v0 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_3_3 v3 v4 v7).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v7.val] := projected (k:="spec_call_array_proto_join_3") (xs:=[v3.val,v4.val,v7.val]) r557 i3 before.2.2
    have z4 : Free (@F.spec_to_string_1 v7).val := assembled (k:="spec_to_string") (xs:=[v7.val]) r898 ⟨z3.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v2 (F.spec_to_string_1 v7) v6) := ⟨⟨i1, i2, (@total_spec_to_string_1 v7 (first (rest (rest (inputs "spec_call_array_proto_join_3" [v3.val,v4.val,v7.val] i3))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z7 : Free v6.val := (firstChild prior h2).2
    have z8 : Free (@F.spec_call_array_proto_join_4_3 v3 v4 v6).val := assembled (k:="spec_call_array_proto_join_4") (xs:=[v3.val,v4.val,v6.val]) r558 ⟨z3.1, z3.2.1, z7, trivial⟩
    have h3 : Ready (.expr v0 v2 (F.spec_call_array_proto_join_4_3 v3 v4 v6) v5) := ⟨⟨i1, i2, (@total_spec_call_array_proto_join_4_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "spec_call_array_proto_join_3" [v3.val,v4.val,v7.val] i3))) d2).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d3 : v5.val.ok = true := (later prior h3).1
    have z11 : Free v5.val := (later prior h3).2
    exact ⟨⟨d3, z11⟩, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 entry before _prior => by
    have i3 : (@F.spec_call_array_proto_join_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] := projected (k:="spec_call_array_proto_join_4") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val]) r558 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) (first (rest (rest (inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))) z3.2.2.1
    have z10 : Free (@F.prim_string_1 (@F.lit1)).val := bounded_prim (@F.prim_string_1 (@F.lit1)) (@total_prim_string_1 (@F.lit1) (@total_lit1).2).2
    have z11 : Free (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))).val := @make_value_prim_1 (@F.prim_string_1 (@F.lit1)) z10
    have z12 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))) z11
    have z13 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))) z12
    have z14 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) z4.1 z13
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit1)) (@total_prim_string_1 (@F.lit1) (@total_lit1).2).2).2).2).2).2, z14⟩, noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] := projected (k:="spec_call_array_proto_join_4") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val]) r558 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) (first (rest (rest (inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))) z3.2.2.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))))) z4.2.1
    have z6 : FreeList [(@F.value_prim_1 (@F.prim_string_1 v5)).val] := @expose_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)) (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))))))) z5.1
    have z7 : FreeList [(@F.prim_string_1 v5).val] := @expose_value_prim_1 (@F.prim_string_1 v5) (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))))))))) z6.1
    have z8 : FreeList [v5.val] := @expose_prim_string_1 v5 (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))))))))))) z7.1
    have z9 : Free (@F.sym36 (@F.sym44)).val := bounded_int (@F.sym36 (@F.sym44)) (@total_sym36 (@F.sym44) (@total_sym44).2).2
    have z10 : Free (@F.spec_call_array_proto_join_vtsfj_2 v3 (@F.sym36 (@F.sym44))).val := assembled (k:="spec_call_array_proto_join_vtsfj") (xs:=[v3.val,(@F.sym36 (@F.sym44)).val]) r563 ⟨z3.1, z9, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_call_array_proto_join_vtsfj_2 v3 (F.sym36 (F.sym44))) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))), i2, (@total_spec_call_array_proto_join_vtsfj_2 v3 (@F.sym36 (@F.sym44)) (Witness.total v3 rfl) (@total_sym36 (@F.sym44) (@total_sym44).2).2).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z13 : Free v7.val := (firstChild prior h2).2
    have z14 : Free (@F.spec_call_array_proto_join_5_4 v3 v4 v5 v7).val := assembled (k:="spec_call_array_proto_join_5") (xs:=[v3.val,v4.val,v5.val,v7.val]) r559 ⟨z3.1, z3.2.1, z8.1, z13, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.spec_call_array_proto_join_5_4 v3 v4 v5 v7) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))), i2, (@total_spec_call_array_proto_join_5_4 v3 v4 v5 v7 (Witness.total v3 rfl) (first (rest (inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))) (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))))))))))))) d2).2⟩, ⟨z4.1, before.2.1, z14⟩⟩
    have d3 : v6.val.ok = true := (later prior h3).1
    have z17 : Free v6.val := (later prior h3).2
    exact ⟨⟨d3, z17⟩, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_5_4 v3 v4 v5 (@F.ret_2 .t_string v1 v6)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,(@F.ret_2 .t_string v1 v6).val] := projected (k:="spec_call_array_proto_join_5") (xs:=[v3.val,v4.val,v5.val,(@F.ret_2 .t_string v1 v6).val]) r559 i3 before.2.2
    have z4 : FreeList [v1.val,v6.val] := @expose_ret_2 .t_string v1 v6 (first (rest (rest (rest (inputs "spec_call_array_proto_join_5" [v3.val,v4.val,v5.val,(@F.ret_2 .t_string v1 v6).val] i3))))) z3.2.2.2.1
    have z5 : Free (@F.sym36 (@F.sym45)).val := bounded_int (@F.sym36 (@F.sym45)) (@total_sym36 (@F.sym45) (@total_sym45).2).2
    have z6 : Free (@F.spec_call_array_proto_join_elements_5 v3 (@F.sym36 (@F.sym45)) v4 v5 v6).val := assembled (k:="spec_call_array_proto_join_elements") (xs:=[v3.val,(@F.sym36 (@F.sym45)).val,v4.val,v5.val,v6.val]) r560 ⟨z3.1, z5, z3.2.1, z3.2.2.1, z4.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_call_array_proto_join_elements_5 v3 (F.sym36 (F.sym45)) v4 v5 v6) v7) := ⟨⟨(first (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "spec_call_array_proto_join_5" [v3.val,v4.val,v5.val,(@F.ret_2 .t_string v1 v6).val] i3))))))), i2, (@total_spec_call_array_proto_join_elements_5 v3 (@F.sym36 (@F.sym45)) v4 v5 v6 (Witness.total v3 rfl) (@total_sym36 (@F.sym45) (@total_sym45).2).2 (first (rest (inputs "spec_call_array_proto_join_5" [v3.val,v4.val,v5.val,(@F.ret_2 .t_string v1 v6).val] i3))) (first (rest (rest (inputs "spec_call_array_proto_join_5" [v3.val,v4.val,v5.val,(@F.ret_2 .t_string v1 v6).val] i3)))) (first (rest (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "spec_call_array_proto_join_5" [v3.val,v4.val,v5.val,(@F.ret_2 .t_string v1 v6).val] i3))))))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z9 : Free v7.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 _g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_call_array_proto_join_elements_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z4 : Free (@F.prim_string_1 v6).val := bounded_prim (@F.prim_string_1 v6) (@total_prim_string_1 v6 (first (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2
    have z5 : Free (@F.value_prim_1 (@F.prim_string_1 v6)).val := @make_value_prim_1 (@F.prim_string_1 v6) z4
    have z6 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))) before.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)) (@total_value_prim_1 (@F.prim_string_1 v6) (@total_prim_string_1 v6 (first (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2).2).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 g2 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_elements_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="spec_call_array_proto_join_elements") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r560 i3 before.2.2
    have z4 : Free (@F.alt3 v6 v5).val := bounded_string (@F.alt3 v6 v5) (SiteModel.Rep.clean (joinRep v6 v5 (Stored.stringFits v6 (first (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))) (Stored.stringFits v5 (first (rest (rest (rest (inputs "spec_call_array_proto_join_elements" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))))
    have z5 : Free v7.val := moved g2 z4
    have z6 : Free (@F.spec_call_array_proto_join_elements_1_5 v2 v3 v4 v5 v7).val := assembled (k:="spec_call_array_proto_join_elements_1") (xs:=[v2.val,v3.val,v4.val,v5.val,v7.val]) r561 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z5, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_call_array_proto_join_elements_1_5 v2 v3 v4 v5 v7) v8) := ⟨⟨i1, i2, (@total_spec_call_array_proto_join_elements_1_5 v2 v3 v4 v5 v7 (Witness.total v2 rfl) (first (inputs "<" [v3.val,v4.val] (positive g1))) (first (rest (inputs "<" [v3.val,v4.val] (positive g1)))) (first (rest (rest (rest (inputs "spec_call_array_proto_join_elements" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (transfer g2 (SiteModel.Rep.clean (joinRep v6 v5 (Stored.stringFits v6 (first (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))) (Stored.stringFits v5 (first (rest (rest (rest (inputs "spec_call_array_proto_join_elements" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d3 : v8.val.ok = true := (firstChild prior h3).1
    have z9 : Free v8.val := (firstChild prior h3).2
    exact ⟨⟨d3, z9⟩, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_elements_1_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="spec_call_array_proto_join_elements_1") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r561 i3 before.2.2
    have z4 : Free (@F.spec_call_array_proto_join_vtsfj_2 v2 v3).val := assembled (k:="spec_call_array_proto_join_vtsfj") (xs:=[v2.val,v3.val]) r563 ⟨z3.1, z3.2.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_call_array_proto_join_vtsfj_2 v2 v3) v7) := ⟨⟨i1, i2, (@total_spec_call_array_proto_join_vtsfj_2 v2 v3 (Witness.total v2 rfl) (first (rest (inputs "spec_call_array_proto_join_elements_1" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z7 : Free v7.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_call_array_proto_join_elements_2_6 v2 v3 v4 v5 v6 v7).val := assembled (k:="spec_call_array_proto_join_elements_2") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,v7.val]) r562 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z7, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_array_proto_join_elements_2_6 v2 v3 v4 v5 v6 v7) v8) := ⟨⟨i1, i2, (@total_spec_call_array_proto_join_elements_2_6 v2 v3 v4 v5 v6 v7 (Witness.total v2 rfl) (first (rest (inputs "spec_call_array_proto_join_elements_1" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_call_array_proto_join_elements_1" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "spec_call_array_proto_join_elements_1" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements_1" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))) d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v8.val.ok = true := (later prior h2).1
    have z11 : Free v8.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_elements_2_6 v3 v4 v5 v6 v7 (@F.ret_2 .t_string v1 v8)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] := projected (k:="spec_call_array_proto_join_elements_2") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val]) r562 i3 before.2.2
    have z4 : FreeList [v1.val,v8.val] := @expose_ret_2 .t_string v1 v8 (first (rest (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] i3))))))) z3.2.2.2.2.2.1
    have z5 : Free (@F.sym40 v4 (@F.sym45)).val := bounded_int (@F.sym40 v4 (@F.sym45)) (SiteModel.Rep.clean (plusRep v4 (@F.sym45) (Stored.integerFits v4 (first (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] i3)))) (oneRep)))
    have z6 : Free (@F.alt3 v7 v8).val := bounded_string (@F.alt3 v7 v8) (SiteModel.Rep.clean (joinRep v7 v8 (Stored.stringFits v7 (first (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] i3))))))) (Stored.stringFits v8 (first (rest (inputs "ret" [v1.val,v8.val] (first (rest (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] i3)))))))))))))
    have z7 : Free (@F.spec_call_array_proto_join_elements_5 v3 (@F.sym40 v4 (@F.sym45)) v5 v6 (@F.alt3 v7 v8)).val := assembled (k:="spec_call_array_proto_join_elements") (xs:=[v3.val,(@F.sym40 v4 (@F.sym45)).val,v5.val,v6.val,(@F.alt3 v7 v8).val]) r560 ⟨z3.1, z5, z3.2.2.1, z3.2.2.2.1, z6, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_call_array_proto_join_elements_5 v3 (F.sym40 v4 (F.sym45)) v5 v6 (F.alt3 v7 v8)) v9) := ⟨⟨(first (inputs "ret" [v1.val,v8.val] (first (rest (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] i3))))))))), i2, (@total_spec_call_array_proto_join_elements_5 v3 (@F.sym40 v4 (@F.sym45)) v5 v6 (@F.alt3 v7 v8) (Witness.total v3 rfl) (SiteModel.Rep.clean (plusRep v4 (@F.sym45) (Stored.integerFits v4 (first (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] i3)))) (oneRep))) (first (rest (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] i3)))) (first (rest (rest (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] i3))))) (SiteModel.Rep.clean (joinRep v7 v8 (Stored.stringFits v7 (first (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] i3))))))) (Stored.stringFits v8 (first (rest (inputs "ret" [v1.val,v8.val] (first (rest (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] i3)))))))))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v9.val.ok = true := (firstChild prior h1).1
    have z10 : Free v9.val := (firstChild prior h1).2
    exact ⟨⟨d1, z10⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_array_proto_pop_0) v2 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_array_proto_pop_0).val,v2.val,v5.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_array_proto_pop_0).val,v2.val,v5.val]) r655 i3 before.2.2
    have z4 : Free (@F.spec_to_object_1 v2).val := assembled (k:="spec_to_object") (xs:=[v2.val]) r894 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_to_object_1 v2 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_pop_0).val,v2.val,v5.val] i3)))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_call_array_proto_pop_1_1 v4).val := assembled (k:="spec_call_array_proto_pop_1") (xs:=[v4.val]) r567 ⟨z7, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_array_proto_pop_1_1 v4) v3) := ⟨⟨i1, i2, (@total_spec_call_array_proto_pop_1_1 v4 d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v3.val.ok = true := (later prior h2).1
    have z11 : Free v3.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_pop_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] := projected (k:="spec_call_array_proto_pop_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val]) r567 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "spec_call_array_proto_pop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)) z3.1
    have z7 : Free v3.val := bounded_object_loc v3 (Witness.total v3 rfl)
    have z8 : Free (@F.lit27).val := bounded_string (@F.lit27) (@total_lit27).2
    have z9 : Free (@F.spec_object_get_2 v3 (@F.lit27)).val := assembled (k:="spec_object_get") (xs:=[v3.val,(@F.lit27).val]) r828 ⟨z7, z8, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_pop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))), i2, (@total_spec_object_get_2 v3 (@F.lit27) (Witness.total v3 rfl) (@total_lit27).2).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z12 : Free v5.val := (firstChild prior h1).2
    have z13 : Free (@F.spec_call_array_proto_pop_2_2 v3 v5).val := assembled (k:="spec_call_array_proto_pop_2") (xs:=[v3.val,v5.val]) r568 ⟨z7, z12, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_array_proto_pop_2_2 v3 v5) v4) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_pop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))), i2, (@total_spec_call_array_proto_pop_2_2 v3 v5 (Witness.total v3 rfl) d1).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z16 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z16⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_pop_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] := projected (k:="spec_call_array_proto_pop_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val]) r568 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (rest (inputs "spec_call_array_proto_pop_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))) z3.2.1
    have z5 : FreeList [(@F.resvalue_value_1 v4).val] := @expose_res_normal_1 (@F.resvalue_value_1 v4) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_pop_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))) z4.2.1
    have z6 : FreeList [v4.val] := @expose_resvalue_value_1 v4 (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_pop_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))))) z5.1
    have z7 : Free (@F.spec_to_uint32_1 v4).val := assembled (k:="spec_to_uint32") (xs:=[v4.val]) r901 ⟨z6.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_to_uint32_1 v4) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_pop_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))), i2, (@total_spec_to_uint32_1 v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_pop_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z10 : Free v6.val := (firstChild prior h1).2
    have z11 : Free (@F.spec_call_array_proto_pop_3_2 v3 v6).val := assembled (k:="spec_call_array_proto_pop_3") (xs:=[v3.val,v6.val]) r569 ⟨z3.1, z10, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_array_proto_pop_3_2 v3 v6) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_pop_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))), i2, (@total_spec_call_array_proto_pop_3_2 v3 v6 (Witness.total v3 rfl) d1).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z14 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z14⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_pop_3_2 v3 (@F.ret_2 .t_int v1 (show E .t_int from (F.sym44)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.ret_2 .t_int v1 (show E .t_int from (F.sym44))).val] := projected (k:="spec_call_array_proto_pop_3") (xs:=[v3.val,(@F.ret_2 .t_int v1 (show E .t_int from (F.sym44))).val]) r569 i3 before.2.2
    have z4 : FreeList [v1.val,(show E .t_int from (F.sym44)).val] := @expose_ret_2 .t_int v1 (show E .t_int from (F.sym44)) (first (rest (inputs "spec_call_array_proto_pop_3" [v3.val,(@F.ret_2 .t_int v1 (show E .t_int from (F.sym44))).val] i3))) z3.2.1
    have z5 : Free (@F.spec_call_array_proto_pop_3_empty_1_1 v3).val := assembled (k:="spec_call_array_proto_pop_3_empty_1") (xs:=[v3.val]) r570 ⟨z3.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_call_array_proto_pop_3_empty_1_1 v3) v4) := ⟨⟨(first (inputs "ret" [v1.val,(show E .t_int from (F.sym44)).val] (first (rest (inputs "spec_call_array_proto_pop_3" [v3.val,(@F.ret_2 .t_int v1 (show E .t_int from (F.sym44))).val] i3))))), i2, (@total_spec_call_array_proto_pop_3_empty_1_1 v3 (Witness.total v3 rfl)).2⟩, ⟨z4.1, before.2.1, z5⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z8 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z3 : FreeList [v2.val] := projected (k:="spec_call_array_proto_pop_3_empty_1") (xs:=[v2.val]) r570 (@total_spec_call_array_proto_pop_3_empty_1_1 v2 (Witness.total v2 rfl)).2 before.2.2
    have z4 : Free (@F.lit27).val := bounded_string (@F.lit27) (@total_lit27).2
    have z5 : Free (@F.prim_number_1 (@F.JsNumber_zero_0)).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_zero_0)) (@total_prim_number_1 (@F.JsNumber_zero_0) (@total_JsNumber_zero_0).2).2
    have z6 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)) z5
    have z7 : Free (@F.throw_true_0).val := bounded_bool (@F.throw_true_0) (@total_throw_true_0).2
    have z8 : Free (@F.spec_object_put_4 v2 (@F.lit27) (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))) (@F.throw_true_0)).val := assembled (k:="spec_object_put") (xs:=[v2.val,(@F.lit27).val,(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))).val,(@F.throw_true_0).val]) r844 ⟨z3.1, z4, z6, z7, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_put_4 v2 (F.lit27) (F.JsNumber_zero_0) (F.throw_true_0)) v4) := ⟨⟨i1, i2, (@total_spec_object_put_4 v2 (@F.lit27) (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))) (@F.throw_true_0) (Witness.total v2 rfl) (@total_lit27).2 (@total_value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)) (@total_prim_number_1 (@F.JsNumber_zero_0) (@total_JsNumber_zero_0).2).2).2 (@total_throw_true_0).2).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z11 : Free v4.val := (firstChild prior h1).2
    have z12 : Free (@F.spec_call_array_proto_pop_3_empty_2_1 v4).val := assembled (k:="spec_call_array_proto_pop_3_empty_2") (xs:=[v4.val]) r571 ⟨z11, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_array_proto_pop_3_empty_2_1 v4) v3) := ⟨⟨i1, i2, (@total_spec_call_array_proto_pop_3_empty_2_1 v4 d1).2⟩, ⟨before.1, before.2.1, z12⟩⟩
    have d2 : v3.val.ok = true := (later prior h2).1
    have z15 : Free v3.val := (later prior h2).2
    exact ⟨⟨d2, z15⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 _gextra1 entry before _prior => by
    have i3 : (@F.spec_call_array_proto_pop_3_empty_2_1 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 v3).val] := projected (k:="spec_call_array_proto_pop_3_empty_2") (xs:=[(@F.out_ter_2 v1 v3).val]) r571 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_out_ter_2 v1 v3 (first (inputs "spec_call_array_proto_pop_3_empty_2" [(@F.out_ter_2 v1 v3).val] i3)) z3.1
    have z5 : Free (@F.undef_0).val := bounded_prim (@F.undef_0) (@total_undef_0).2
    have z6 : Free (@F.value_prim_1 (@F.undef_0)).val := @make_value_prim_1 (@F.undef_0) z5
    have z7 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) z7
    have z9 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) z4.1 z8
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) (first (inputs "out_ter" [v1.val,v3.val] (first (inputs "spec_call_array_proto_pop_3_empty_2" [(@F.out_ter_2 v1 v3).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2).2, z9⟩, noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_pop_3_2 v3 (@F.ret_2 .t_int v1 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.ret_2 .t_int v1 v4).val] := projected (k:="spec_call_array_proto_pop_3") (xs:=[v3.val,(@F.ret_2 .t_int v1 v4).val]) r569 i3 before.2.2
    have z4 : FreeList [v1.val,v4.val] := @expose_ret_2 .t_int v1 v4 (first (rest (inputs "spec_call_array_proto_pop_3" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3))) z3.2.1
    have z5 : Free (@F.spec_call_array_proto_pop_3_nonempty_1_2 v3 v4).val := assembled (k:="spec_call_array_proto_pop_3_nonempty_1") (xs:=[v3.val,v4.val]) r572 ⟨z3.1, z4.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_1_2 v3 v4) v5) := ⟨⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_pop_3" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3))))), i2, (@total_spec_call_array_proto_pop_3_nonempty_1_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_pop_3" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3))))))).2⟩, ⟨z4.1, before.2.1, z5⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z8 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_pop_3_nonempty_1_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_call_array_proto_pop_3_nonempty_1") (xs:=[v2.val,v3.val]) r572 i3 before.2.2
    have z4 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym36 (@F.sym43 v3 (@F.sym45))))).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym36 (@F.sym43 v3 (@F.sym45))))) (SiteModel.Rep.clean (primNumber (@F.JsNumber_of_int_1 (@F.sym36 (@F.sym43 v3 (@F.sym45)))) (numberOfInt (@F.sym36 (@F.sym43 v3 (@F.sym45))) (keepInt (@F.sym43 v3 (@F.sym45)) (minusRep v3 (@F.sym45) (Stored.integerFits v3 (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_1" [v2.val,v3.val] i3)))) (oneRep))))))
    have z5 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym36 (@F.sym43 v3 (@F.sym45)))))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym36 (@F.sym43 v3 (@F.sym45))))) z4
    have z6 : Free (@F.spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym36 (@F.sym43 v3 (@F.sym45))))))).val := assembled (k:="spec_to_string") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym36 (@F.sym43 v3 (@F.sym45)))))).val]) r898 ⟨z5, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_string_1 (F.sym36 (F.sym43 v3 (F.sym45)))) v5) := ⟨⟨i1, i2, (@total_spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym36 (@F.sym43 v3 (@F.sym45)))))) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym36 (@F.sym43 v3 (@F.sym45))))) (primNumber (@F.JsNumber_of_int_1 (@F.sym36 (@F.sym43 v3 (@F.sym45)))) (numberOfInt (@F.sym36 (@F.sym43 v3 (@F.sym45))) (keepInt (@F.sym43 v3 (@F.sym45)) (minusRep v3 (@F.sym45) (Stored.integerFits v3 (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_1" [v2.val,v3.val] i3)))) (oneRep)))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z9 : Free v5.val := (firstChild prior h1).2
    have z10 : Free (@F.spec_call_array_proto_pop_3_nonempty_2_2 v2 v5).val := assembled (k:="spec_call_array_proto_pop_3_nonempty_2") (xs:=[v2.val,v5.val]) r573 ⟨z3.1, z9, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_array_proto_pop_3_nonempty_2_2 v2 v5) v4) := ⟨⟨i1, i2, (@total_spec_call_array_proto_pop_3_nonempty_2_2 v2 v5 (Witness.total v2 rfl) d1).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z13 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_pop_3_nonempty_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] := projected (k:="spec_call_array_proto_pop_3_nonempty_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val]) r573 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))) z3.2.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))) z4.2.1
    have z6 : FreeList [(@F.value_prim_1 (@F.prim_string_1 v4)).val] := @expose_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))) z5.1
    have z7 : FreeList [(@F.prim_string_1 v4).val] := @expose_value_prim_1 (@F.prim_string_1 v4) (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))) z6.1
    have z8 : FreeList [v4.val] := @expose_prim_string_1 v4 (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))))) z7.1
    have z9 : Free (@F.spec_object_get_2 v3 v4).val := assembled (k:="spec_object_get") (xs:=[v3.val,v4.val]) r828 ⟨z3.1, z8.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_get_2 v3 v4) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_object_get_2 v3 v4 (Witness.total v3 rfl) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))))))).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z12 : Free v6.val := (firstChild prior h1).2
    have z13 : Free (@F.spec_call_array_proto_pop_3_nonempty_3_3 v3 (@F.value_prim_1 (@F.prim_string_1 v4)) v6).val := assembled (k:="spec_call_array_proto_pop_3_nonempty_3") (xs:=[v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,v6.val]) r574 ⟨z3.1, z6.1, z12, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_3_3 v3 v4 v6) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_call_array_proto_pop_3_nonempty_3_3 v3 (@F.value_prim_1 (@F.prim_string_1 v4)) v6 (Witness.total v3 rfl) (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))) d1).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z16 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z16⟩, twoMore h1 h2⟩)
  step

end JsProof.JSCert.Typed.NoSymbols
