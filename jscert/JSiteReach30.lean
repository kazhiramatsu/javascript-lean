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

theorem transferFamily30 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family30 cfg g xs) : Transfer base g xs :=
  Execution.Family30.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 v1 _v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_function_has_instance_after_bind_2_2 v3 v4) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_function_has_instance_after_bind_2_2 v3 v4) v5) := ⟨origin.1, (.inl (neutral (k:="spec_function_has_instance_after_bind_2") (xs:=[v3.val,v4.val]) r742 marker742))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_function_has_instance_after_bind_2_2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_has_instance_1_3 v2 v3 v4) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_has_instance_1_3 v2 v3 v4) v5) := ⟨origin.1, (.inl (neutral (k:="spec_object_has_instance_1") (xs:=[v2.val,v3.val,v4.val]) r840 marker840))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_has_instance_1_3 v2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_array_0) v3) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_array_0) v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_array_0).val,v3.val]) r666 marker666))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_array_0) v3) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_array_new_1_1 v2) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_array_new_1_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_call_array_new_1") (xs:=[v2.val]) r547 marker547))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_array_new_1_1 v2) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 _v3 _v4 _v5 v6 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_array_new_1_1 v2) v6) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_array_new_1_1 v2) v6) := ⟨origin.1, (.inl (neutral (k:="spec_call_array_new_1") (xs:=[v2.val]) r547 marker547))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_array_new_1_1 v2) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 g2 g3 entry _result origin prior => by
    have i1 : v0.val.ok = true := entry.1
    have z3 : Retains base v1.val := unpack v6 v1 (@F.object_alloc_2 v0 v4) g3 (transfer g3 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v4 i1 (transfer g2 (by exact (@total_object_for_array_2 v5 (@F.builtin_define_own_prop_array_0) (transfer g1 (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2).2) (@total_builtin_define_own_prop_array_0).2 (shapeObj v5 (transferRep g1 (newRep (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2)))).2)) w_0_0 w_0_1 w_0_2 w_0_3).2)) (Reach.alloc v0 v4 origin.1)
    have p4 : Post base (.expr v1 v2 (F.spec_call_array_new_2_2 v6 v3) v7) := firstChild prior
    have h4 : Entry base (.expr v1 v2 (F.spec_call_array_new_2_2 v6 v3) v7) := ⟨z3, (.inl (neutral (k:="spec_call_array_new_2") (xs:=[v6.val,v3.val]) r548 marker548))⟩
    have d4 : Return base (.expr v1 v2 (F.spec_call_array_new_2_2 v6 v3) v7) := p4.2.2 h4
    exact ⟨d4, oneMore h4⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _entry _result origin prior => by
    have z3 : Retains base v1.val := Reach.write v0 v3 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0))) v1 g1 origin.1
    have p2 : Post base (.expr v1 v2 (F.spec_call_array_new_3_3 v3 v4 (F.sym44)) v5) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_array_new_3_3 v3 v4 (F.sym44)) v5) := ⟨z3, (.inl (neutral (k:="spec_call_array_new_3") (xs:=[v3.val,v4.val,(@F.sym44).val]) r549 marker549))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_array_new_3_3 v3 v4 (F.sym44)) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _entry _result origin prior => by
    have z3 : Retains base v1.val := Reach.write v0 v3 (@F.JsNumber_to_string_1 (@F.JsNumber_of_int_1 v6)) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0))) v1 g1 origin.1
    have p2 : Post base (.expr v1 v2 (F.spec_call_array_new_3_3 v3 v5 (F.sym40 v6 (F.sym45))) v7) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_array_new_3_3 v3 v5 (F.sym40 v6 (F.sym45))) v7) := ⟨z3, (.inl (neutral (k:="spec_call_array_new_3") (xs:=[v3.val,v5.val,(@F.sym40 v6 (@F.sym45)).val]) r549 marker549))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_array_new_3_3 v3 v5 (F.sym40 v6 (F.sym45))) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 v2 _v3 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 _v2 v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_array_new_single_1_1 v3) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_array_new_single_1_1 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_call_array_new_single_1") (xs:=[v3.val]) r550 marker550))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_array_new_single_1_1 v3) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 g2 g3 entry _result origin prior => by
    have i1 : v0.val.ok = true := entry.1
    have z3 : Retains base v1.val := unpack v6 v1 (@F.object_alloc_2 v0 v4) g3 (transfer g3 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v4 i1 (transfer g2 (by exact (@total_object_for_array_2 v5 (@F.builtin_define_own_prop_array_0) (transfer g1 (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2).2) (@total_builtin_define_own_prop_array_0).2 (shapeObj v5 (transferRep g1 (newRep (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@F.lit7) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2 (@total_lit7).2)))).2)) w_0_0 w_0_1 w_0_2 w_0_3).2)) (Reach.alloc v0 v4 origin.1)
    have p4 : Post base (.expr v1 v2 (F.spec_call_array_new_single_2_2 v6 v3) v7) := firstChild prior
    have h4 : Entry base (.expr v1 v2 (F.spec_call_array_new_single_2_2 v6 v3) v7) := ⟨z3, (.inl (neutral (k:="spec_call_array_new_single_2") (xs:=[v6.val,v3.val]) r551 marker551))⟩
    have d4 : Return base (.expr v1 v2 (F.spec_call_array_new_single_2_2 v6 v3) v7) := p4.2.2 h4
    exact ⟨d4, oneMore h4⟩)
  (fun v0 v1 v2 _v3 v4 v5 _gextra1 g2 g3 _entry result origin _prior => by
    have z3 : Retains base v1.val := Reach.write v0 v4 (@F.lit3) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0))) v1 g2 origin.1
    have z4 : Retains base v2.val := Reach.write v1 v4 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0))) v2 g3 z3
    exact ⟨((Reach.outState v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) result).mpr z4), noMore⟩)
  (fun v0 v1 v2 _v3 v4 v5 v6 _g1 _entry _result origin prior => by
    have p2 : Post base (.spec v0 v1 (F.spec_to_uint32_1 v5) v6) := firstChild prior
    have h2 : Entry base (.spec v0 v1 (F.spec_to_uint32_1 v5) v6) := ⟨origin.1, (.inl (neutral (k:="spec_to_uint32") (xs:=[(@F.value_prim_1 (@F.prim_number_1 v5)).val]) r901 marker901))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_to_uint32_1 v5) v6) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.spec_call_array_new_single_3_3 v2 v5 v6) v4) := later prior
    have h3 : Entry base (.expr v0 v1 (F.spec_call_array_new_single_3_3 v2 v5 v6) v4) := ⟨origin.1, (.inl ((node (k:="spec_call_array_new_single_3") (xs:=[v2.val,v5.val,v6.val]) r552 marker552 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_call_array_new_single_3_3 v2 v5 v6) v4) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _gextra1 entry _result origin prior => by
    have i3 : (@F.spec_call_array_new_single_3_3 v3 v4 (@F.ret_2 .t_int v1 v5)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v5 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_array_new_single_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3))))).mp (availableSlot ((readNode (k:="spec_call_array_new_single_3") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val]) r552 marker552 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_array_new_single_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))
    have p2 : Post base (.expr v1 v2 (F.spec_call_array_new_single_4_2 v3 v5) v6) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_array_new_single_4_2 v3 v5) v6) := ⟨z3, (.inl (neutral (k:="spec_call_array_new_single_4") (xs:=[v3.val,v5.val]) r553 marker553))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_array_new_single_4_2 v3 v5) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 v4 g1 _entry result origin _prior => by
    have z3 : Retains base v1.val := Reach.write v0 v3 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0))) v1 g1 origin.1
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _gextra1 entry _result origin prior => by
    have i3 : (@F.spec_call_array_new_single_3_3 v3 v4 (@F.ret_2 .t_int v1 v5)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v5 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_array_new_single_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3))))).mp (availableSlot ((readNode (k:="spec_call_array_new_single_3") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val]) r552 marker552 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_array_new_single_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))
    have p2 : Post base (.expr v1 v2 (F.spec_error_1 (F.native_error_range_0)) v6) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_error_1 (F.native_error_range_0)) v6) := ⟨z3, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_range_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_error_1 (F.native_error_range_0)) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 _v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_array_is_array_1_1 v5) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_array_is_array_1_1 v5) v3) := ⟨origin.1, (.inl (neutral (k:="spec_call_array_is_array_1") (xs:=[v5.val]) r545 marker545))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_array_is_array_1_1 v5) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 _v2 _v3 v4 v5 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v0 v1 (F.spec_call_array_is_array_2_3_1 v4) v5) := firstChild prior
    have h3 : Entry base (.expr v0 v1 (F.spec_call_array_is_array_2_3_1 v4) v5) := ⟨origin.1, (.inl (neutral (k:="spec_call_array_is_array_2_3") (xs:=[v4.val]) r546 marker546))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_call_array_is_array_2_3_1 v4) v5) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 _v1 _v2 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) result).mpr origin.1), noMore⟩)
  (fun v0 _v1 _v2 _gextra1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 _v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_to_object") (xs:=[v2.val]) r894 marker894))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_array_proto_to_string_1 v4) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_array_proto_to_string_1 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_call_array_proto_to_string") (xs:=[v4.val]) r586 marker586 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_array_proto_to_string_1 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_to_string_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (Site.first (Site.inputs "spec_call_array_proto_to_string" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3))).mp (availableSlot ((readNode (k:="spec_call_array_proto_to_string") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val]) r586 marker586 i3) origin.2).1 (Site.first (Site.inputs "spec_call_array_proto_to_string" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))
    have p1 : Post base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit26)) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit26)) v5) := ⟨z3, (.inl (neutral (k:="spec_object_get") (xs:=[v3.val,(@F.lit26).val]) r828 marker828))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit26)) v5) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_call_array_proto_to_string_1_2 v3 v5) v4) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_array_proto_to_string_1_2 v3 v5) v4) := ⟨z3, (.inl ((node (k:="spec_call_array_proto_to_string_1") (xs:=[v3.val,v5.val]) r587 marker587 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_array_proto_to_string_1_2 v3 v5) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  step

theorem transferFamily31 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family31 cfg g xs) : Transfer base g xs :=
  Execution.Family31.rec (motive := fun g xs _ => Transfer base g xs)
  (fun _v0 v1 v2 v3 v4 v5 _g1 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_to_string_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (Site.first (Site.rest (Site.inputs "spec_call_array_proto_to_string_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))).mp (availableSlot ((readNode (k:="spec_call_array_proto_to_string_1") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val]) r587 marker587 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_array_proto_to_string_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))
    have p2 : Post base (.expr v1 v2 (F.spec_call_prealloc_3 (F.prealloc_object_proto_to_string_0) v3 (F.nil_0)) v4) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_prealloc_3 (F.prealloc_object_proto_to_string_0) v3 (F.nil_0)) v4) := ⟨z3, (.inl (neutral (k:="spec_call_prealloc") (xs:=[(@F.prealloc_object_proto_to_string_0).val,(@F.value_object_1 v3).val,(@F.nil_0 .t_value).val]) r655 marker655))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_prealloc_3 (F.prealloc_object_proto_to_string_0) v3 (F.nil_0)) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_to_string_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (Site.first (Site.rest (Site.inputs "spec_call_array_proto_to_string_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))).mp (availableSlot ((readNode (k:="spec_call_array_proto_to_string_1") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val]) r587 marker587 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_array_proto_to_string_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))
    have p3 : Post base (.expr v1 v2 (F.spec_call_3 v6 v3 (F.nil_0)) v4) := firstChild prior
    have h3 : Entry base (.expr v1 v2 (F.spec_call_3 v6 v3 (F.nil_0)) v4) := ⟨z3, (.inl (neutral (k:="spec_call") (xs:=[v6.val,(@F.value_object_1 v3).val,(@F.nil_0 .t_value).val]) r543 marker543))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_call_3 v6 v3 (F.nil_0)) v4) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_to_object") (xs:=[v2.val]) r894 marker894))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_array_proto_join_2 v4 v3) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_array_proto_join_2 v4 v3) v5) := ⟨origin.1, (.inl ((node (k:="spec_call_array_proto_join") (xs:=[v4.val,v3.val]) r554 marker554 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_array_proto_join_2 v4 v3) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_join_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v6).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (Site.first (Site.inputs "spec_call_array_proto_join" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v6.val] i3))).mp (availableSlot ((readNode (k:="spec_call_array_proto_join") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v6.val]) r554 marker554 i3) origin.2).1 (Site.first (Site.inputs "spec_call_array_proto_join" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v6.val] i3)))
    have p1 : Post base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v5) := ⟨z3, (.inl (neutral (k:="spec_object_get") (xs:=[v3.val,(@F.lit27).val]) r828 marker828))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v5) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_call_array_proto_join_1_3 v3 v5 v6) v4) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_array_proto_join_1_3 v3 v5 v6) v4) := ⟨z3, (.inl ((node (k:="spec_call_array_proto_join_1") (xs:=[v3.val,v5.val,v6.val]) r555 marker555 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_array_proto_join_1_3 v3 v5 v6) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_join_1_3 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v7).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.rest (Site.inputs "spec_call_array_proto_join_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val] i3)))).mp (availableSlot ((readNode (k:="spec_call_array_proto_join_1") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val]) r555 marker555 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_array_proto_join_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val] i3))))
    have p1 : Post base (.spec v1 v2 (F.spec_to_uint32_1 v4) v6) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_to_uint32_1 v4) v6) := ⟨z3, (.inl (neutral (k:="spec_to_uint32") (xs:=[v4.val]) r901 marker901))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_to_uint32_1 v4) v6) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_call_array_proto_join_2_3 v3 v6 v7) v5) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_array_proto_join_2_3 v3 v6 v7) v5) := ⟨z3, (.inl ((node (k:="spec_call_array_proto_join_2") (xs:=[v3.val,v6.val,v7.val]) r556 marker556 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_array_proto_join_2_3 v3 v6 v7) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_join_2_3 v3 (@F.ret_2 .t_int v1 v4) v6).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v4 (Site.first (Site.rest (Site.inputs "spec_call_array_proto_join_2" [v3.val,(@F.ret_2 .t_int v1 v4).val,v6.val] i3)))).mp (availableSlot ((readNode (k:="spec_call_array_proto_join_2") (xs:=[v3.val,(@F.ret_2 .t_int v1 v4).val,v6.val]) r556 marker556 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_array_proto_join_2" [v3.val,(@F.ret_2 .t_int v1 v4).val,v6.val] i3))))
    have p2 : Post base (.expr v1 v2 (F.spec_call_array_proto_join_3_3 v3 v4 v7) v5) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_array_proto_join_3_3 v3 v4 v7) v5) := ⟨z3, (.inl (neutral (k:="spec_call_array_proto_join_3") (xs:=[v3.val,v4.val,v7.val]) r557 marker557))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_array_proto_join_3_3 v3 v4 v7) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v2 v3 v4 v5 v6 _v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v2 (F.spec_to_string_1 (F.lit2)) v6) := firstChild prior
    have h2 : Entry base (.expr v0 v2 (F.spec_to_string_1 (F.lit2)) v6) := ⟨origin.1, (.inl (neutral (k:="spec_to_string") (xs:=[(@F.value_prim_1 (@F.prim_string_1 (@F.lit2))).val]) r898 marker898))⟩
    have d2 : Return base (.expr v0 v2 (F.spec_to_string_1 (F.lit2)) v6) := p2.2.2 h2
    have p3 : Post base (.expr v0 v2 (F.spec_call_array_proto_join_4_3 v3 v4 v6) v5) := later prior
    have h3 : Entry base (.expr v0 v2 (F.spec_call_array_proto_join_4_3 v3 v4 v6) v5) := ⟨origin.1, (.inl ((node (k:="spec_call_array_proto_join_4") (xs:=[v3.val,v4.val,v6.val]) r558 marker558 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v2 (F.spec_call_array_proto_join_4_3 v3 v4 v6) v5) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun v0 v2 v3 v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v2 (F.spec_to_string_1 v7) v6) := firstChild prior
    have h2 : Entry base (.expr v0 v2 (F.spec_to_string_1 v7) v6) := ⟨origin.1, (.inl (neutral (k:="spec_to_string") (xs:=[v7.val]) r898 marker898))⟩
    have d2 : Return base (.expr v0 v2 (F.spec_to_string_1 v7) v6) := p2.2.2 h2
    have p3 : Post base (.expr v0 v2 (F.spec_call_array_proto_join_4_3 v3 v4 v6) v5) := later prior
    have h3 : Entry base (.expr v0 v2 (F.spec_call_array_proto_join_4_3 v3 v4 v6) v5) := ⟨origin.1, (.inl ((node (k:="spec_call_array_proto_join_4") (xs:=[v3.val,v4.val,v6.val]) r558 marker558 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v2 (F.spec_call_array_proto_join_4_3 v3 v4 v6) v5) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 entry result origin _prior => by
    have i3 : (@F.spec_call_array_proto_join_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))).mp (availableSlot ((readNode (k:="spec_call_array_proto_join_4") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val]) r558 marker558 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_join_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))).mp (availableSlot ((readNode (k:="spec_call_array_proto_join_4") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val]) r558 marker558 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))
    have p2 : Post base (.spec v1 v2 (F.spec_call_array_proto_join_vtsfj_2 v3 (F.sym36 (F.sym44))) v7) := firstChild prior
    have h2 : Entry base (.spec v1 v2 (F.spec_call_array_proto_join_vtsfj_2 v3 (F.sym36 (F.sym44))) v7) := ⟨z3, (.inl (neutral (k:="spec_call_array_proto_join_vtsfj") (xs:=[v3.val,(@F.sym36 (@F.sym44)).val]) r563 marker563))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_call_array_proto_join_vtsfj_2 v3 (F.sym36 (F.sym44))) v7) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.spec_call_array_proto_join_5_4 v3 v4 v5 v7) v6) := later prior
    have h3 : Entry base (.expr v1 v2 (F.spec_call_array_proto_join_5_4 v3 v4 v5 v7) v6) := ⟨z3, (.inl ((node (k:="spec_call_array_proto_join_5") (xs:=[v3.val,v4.val,v5.val,v7.val]) r559 marker559 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_call_array_proto_join_5_4 v3 v4 v5 v7) v6) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_join_5_4 v3 v4 v5 (@F.ret_2 .t_string v1 v6)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v6 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_join_5" [v3.val,v4.val,v5.val,(@F.ret_2 .t_string v1 v6).val] i3)))))).mp (availableSlot ((readNode (k:="spec_call_array_proto_join_5") (xs:=[v3.val,v4.val,v5.val,(@F.ret_2 .t_string v1 v6).val]) r559 marker559 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_join_5" [v3.val,v4.val,v5.val,(@F.ret_2 .t_string v1 v6).val] i3))))))
    have p1 : Post base (.expr v1 v2 (F.spec_call_array_proto_join_elements_5 v3 (F.sym36 (F.sym45)) v4 v5 v6) v7) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_call_array_proto_join_elements_5 v3 (F.sym36 (F.sym45)) v4 v5 v6) v7) := ⟨z3, (.inl (neutral (k:="spec_call_array_proto_join_elements") (xs:=[v3.val,(@F.sym36 (@F.sym45)).val,v4.val,v5.val,v6.val]) r560 marker560))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_call_array_proto_join_elements_5 v3 (F.sym36 (F.sym45)) v4 v5 v6) v7) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 _v2 _v3 _v4 _v5 v6 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _v6 v7 v8 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v0 v1 (F.spec_call_array_proto_join_elements_1_5 v2 v3 v4 v5 v7) v8) := firstChild prior
    have h3 : Entry base (.expr v0 v1 (F.spec_call_array_proto_join_elements_1_5 v2 v3 v4 v5 v7) v8) := ⟨origin.1, (.inl (neutral (k:="spec_call_array_proto_join_elements_1") (xs:=[v2.val,v3.val,v4.val,v5.val,v7.val]) r561 marker561))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_call_array_proto_join_elements_1_5 v2 v3 v4 v5 v7) v8) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_call_array_proto_join_vtsfj_2 v2 v3) v7) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_call_array_proto_join_vtsfj_2 v2 v3) v7) := ⟨origin.1, (.inl (neutral (k:="spec_call_array_proto_join_vtsfj") (xs:=[v2.val,v3.val]) r563 marker563))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_call_array_proto_join_vtsfj_2 v2 v3) v7) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_array_proto_join_elements_2_6 v2 v3 v4 v5 v6 v7) v8) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_array_proto_join_elements_2_6 v2 v3 v4 v5 v6 v7) v8) := ⟨origin.1, (.inl ((node (k:="spec_call_array_proto_join_elements_2") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,v7.val]) r562 marker562 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_array_proto_join_elements_2_6 v2 v3 v4 v5 v6 v7) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_join_elements_2_6 v3 v4 v5 v6 v7 (@F.ret_2 .t_string v1 v8)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v8 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_call_array_proto_join_elements_2") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val]) r562 marker562 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] i3))))))))
    have p1 : Post base (.expr v1 v2 (F.spec_call_array_proto_join_elements_5 v3 (F.sym40 v4 (F.sym45)) v5 v6 (F.alt3 v7 v8)) v9) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_call_array_proto_join_elements_5 v3 (F.sym40 v4 (F.sym45)) v5 v6 (F.alt3 v7 v8)) v9) := ⟨z3, (.inl (neutral (k:="spec_call_array_proto_join_elements") (xs:=[v3.val,(@F.sym40 v4 (@F.sym45)).val,v5.val,v6.val,(@F.alt3 v7 v8).val]) r560 marker560))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_call_array_proto_join_elements_5 v3 (F.sym40 v4 (F.sym45)) v5 v6 (F.alt3 v7 v8)) v9) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 _v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_to_object") (xs:=[v2.val]) r894 marker894))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_array_proto_pop_1_1 v4) v3) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_array_proto_pop_1_1 v4) v3) := ⟨origin.1, (.inl ((node (k:="spec_call_array_proto_pop_1") (xs:=[v4.val]) r567 marker567 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_array_proto_pop_1_1 v4) v3) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_pop_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (Site.first (Site.inputs "spec_call_array_proto_pop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3))).mp (availableSlot ((readNode (k:="spec_call_array_proto_pop_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val]) r567 marker567 i3) origin.2).1 (Site.first (Site.inputs "spec_call_array_proto_pop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))
    have p1 : Post base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v5) := ⟨z3, (.inl (neutral (k:="spec_object_get") (xs:=[v3.val,(@F.lit27).val]) r828 marker828))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v5) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_call_array_proto_pop_2_2 v3 v5) v4) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_array_proto_pop_2_2 v3 v5) v4) := ⟨z3, (.inl ((node (k:="spec_call_array_proto_pop_2") (xs:=[v3.val,v5.val]) r568 marker568 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_array_proto_pop_2_2 v3 v5) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_pop_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.rest (Site.inputs "spec_call_array_proto_pop_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))).mp (availableSlot ((readNode (k:="spec_call_array_proto_pop_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val]) r568 marker568 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_array_proto_pop_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))
    have p1 : Post base (.spec v1 v2 (F.spec_to_uint32_1 v4) v6) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_to_uint32_1 v4) v6) := ⟨z3, (.inl (neutral (k:="spec_to_uint32") (xs:=[v4.val]) r901 marker901))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_to_uint32_1 v4) v6) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_call_array_proto_pop_3_2 v3 v6) v5) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_array_proto_pop_3_2 v3 v6) v5) := ⟨z3, (.inl ((node (k:="spec_call_array_proto_pop_3") (xs:=[v3.val,v6.val]) r569 marker569 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_array_proto_pop_3_2 v3 v6) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_pop_3_2 v3 (@F.ret_2 .t_int v1 (show E .t_int from (F.sym44)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (show E .t_int from (F.sym44)) (Site.first (Site.rest (Site.inputs "spec_call_array_proto_pop_3" [v3.val,(@F.ret_2 .t_int v1 (show E .t_int from (F.sym44))).val] i3)))).mp (availableSlot ((readNode (k:="spec_call_array_proto_pop_3") (xs:=[v3.val,(@F.ret_2 .t_int v1 (show E .t_int from (F.sym44))).val]) r569 marker569 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_array_proto_pop_3" [v3.val,(@F.ret_2 .t_int v1 (show E .t_int from (F.sym44))).val] i3))))
    have p1 : Post base (.expr v1 v2 (F.spec_call_array_proto_pop_3_empty_1_1 v3) v4) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_call_array_proto_pop_3_empty_1_1 v3) v4) := ⟨z3, (.inl (neutral (k:="spec_call_array_proto_pop_3_empty_1") (xs:=[v3.val]) r570 marker570))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_call_array_proto_pop_3_empty_1_1 v3) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_put_4 v2 (F.lit27) (F.JsNumber_zero_0) (F.throw_true_0)) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_put_4 v2 (F.lit27) (F.JsNumber_zero_0) (F.throw_true_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_object_put") (xs:=[v2.val,(@F.lit27).val,(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))).val,(@F.throw_true_0).val]) r844 marker844))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_put_4 v2 (F.lit27) (F.JsNumber_zero_0) (F.throw_true_0)) v4) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_array_proto_pop_3_empty_2_1 v4) v3) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_array_proto_pop_3_empty_2_1 v4) v3) := ⟨origin.1, (.inl ((node (k:="spec_call_array_proto_pop_3_empty_2") (xs:=[v4.val]) r571 marker571 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_array_proto_pop_3_empty_2_1 v4) v3) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 _gextra1 entry result origin _prior => by
    have i3 : (@F.spec_call_array_proto_pop_3_empty_2_1 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 v3 (Site.first (Site.inputs "spec_call_array_proto_pop_3_empty_2" [(@F.out_ter_2 v1 v3).val] i3))).mp (availableSlot ((readNode (k:="spec_call_array_proto_pop_3_empty_2") (xs:=[(@F.out_ter_2 v1 v3).val]) r571 marker571 i3) origin.2).1 (Site.first (Site.inputs "spec_call_array_proto_pop_3_empty_2" [(@F.out_ter_2 v1 v3).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 _g1 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_pop_3_2 v3 (@F.ret_2 .t_int v1 v4)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v4 (Site.first (Site.rest (Site.inputs "spec_call_array_proto_pop_3" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3)))).mp (availableSlot ((readNode (k:="spec_call_array_proto_pop_3") (xs:=[v3.val,(@F.ret_2 .t_int v1 v4).val]) r569 marker569 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_array_proto_pop_3" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3))))
    have p2 : Post base (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_1_2 v3 v4) v5) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_1_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_call_array_proto_pop_3_nonempty_1") (xs:=[v3.val,v4.val]) r572 marker572))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_1_2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_string_1 (F.sym36 (F.sym43 v3 (F.sym45)))) v5) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_string_1 (F.sym36 (F.sym43 v3 (F.sym45)))) v5) := ⟨origin.1, (.inl (neutral (k:="spec_to_string") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym36 (@F.sym43 v3 (@F.sym45)))))).val]) r898 marker898))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_string_1 (F.sym36 (F.sym43 v3 (F.sym45)))) v5) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_array_proto_pop_3_nonempty_2_2 v2 v5) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_array_proto_pop_3_nonempty_2_2 v2 v5) v4) := ⟨origin.1, (.inl ((node (k:="spec_call_array_proto_pop_3_nonempty_2") (xs:=[v2.val,v5.val]) r573 marker573 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_array_proto_pop_3_nonempty_2_2 v2 v5) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_pop_3_nonempty_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (Site.first (Site.rest (Site.inputs "spec_call_array_proto_pop_3_nonempty_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))).mp (availableSlot ((readNode (k:="spec_call_array_proto_pop_3_nonempty_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val]) r573 marker573 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_array_proto_pop_3_nonempty_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_get_2 v3 v4) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_get_2 v3 v4) v6) := ⟨z3, (.inl (neutral (k:="spec_object_get") (xs:=[v3.val,v4.val]) r828 marker828))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_get_2 v3 v4) v6) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_3_3 v3 v4 v6) v5) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_3_3 v3 v4 v6) v5) := ⟨z3, (.inl ((node (k:="spec_call_array_proto_pop_3_nonempty_3") (xs:=[v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,v6.val]) r574 marker574 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_3_3 v3 v4 v6) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  step

end JsProof.JSCert.Typed.Reach
