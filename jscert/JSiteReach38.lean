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

theorem transferFamily38 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family38 cfg g xs) : Transfer base g xs :=
  Execution.Family38.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _entry _result origin prior => by
    have p1 : Post base (.expr v1 v2 (F.spec_env_record_has_binding_2 v3 v5) v0) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_env_record_has_binding_2 v3 v5) v0) := ⟨origin.1, (.inl (neutral (k:="spec_env_record_has_binding") (xs:=[v3.val,v5.val]) r706 marker706))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_env_record_has_binding_2 v3 v5) v0) := p1.2.2 h1
    have p2 : Post base (.spec v1 v2 (F.spec_lexical_env_get_identifier_ref_2_5 v3 v4 v5 v6 v0) v7) := later prior
    have h2 : Entry base (.spec v1 v2 (F.spec_lexical_env_get_identifier_ref_2_5 v3 v4 v5 v6 v0) v7) := ⟨origin.1, (.inl ((node (k:="spec_lexical_env_get_identifier_ref_2") (xs:=[v3.val,v4.val,v5.val,v6.val,v0.val]) r768 marker768 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_lexical_env_get_identifier_ref_2_5 v3 v4 v5 v6 v0) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 _v1 v2 v3 v4 v5 v6 v7 _g1 entry result origin _prior => by
    have i3 : (@F.spec_lexical_env_get_identifier_ref_2_5 v2 v3 v4 v5 (@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v6.val := (Reach.outState v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))).mp (availableSlot ((readNode (k:="spec_lexical_env_get_identifier_ref_2") (xs:=[v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r768 marker768 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))
    exact ⟨((Reach.returned v6 v7 result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.spec_lexical_env_get_identifier_ref_2_5 v2 v3 v4 v5 (@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v6.val := (Reach.outState v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))).mp (availableSlot ((readNode (k:="spec_lexical_env_get_identifier_ref_2") (xs:=[v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val]) r768 marker768 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))
    have p1 : Post base (.spec v6 v1 (F.spec_lexical_env_get_identifier_ref_3 v3 v4 v5) v7) := firstChild prior
    have h1 : Entry base (.spec v6 v1 (F.spec_lexical_env_get_identifier_ref_3 v3 v4 v5) v7) := ⟨z3, (.inl (neutral (k:="spec_lexical_env_get_identifier_ref") (xs:=[v3.val,v4.val,v5.val]) r766 marker766))⟩
    have d1 : Return base (.spec v6 v1 (F.spec_lexical_env_get_identifier_ref_3 v3 v4 v5) v7) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _α v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v1 v2 (F.spec_error_1 v3) v4) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_error_1 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[v3.val]) r718 marker718))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_error_1 v3) v4) := p1.2.2 h1
    have p2 : Post base (.spec v1 v2 (F.spec_error_spec_1_1 v4) v5) := later prior
    have h2 : Entry base (.spec v1 v2 (F.spec_error_spec_1_1 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_error_spec_1") (xs:=[v4.val]) r723 marker723 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_error_spec_1_1 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.spec v0 v1 (F.spec_object_get_prop_1_3 v4 v2 v3) v5) := firstChild prior
    have h2 : Entry base (.spec v0 v1 (F.spec_object_get_prop_1_3 v4 v2 v3) v5) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_prop_1") (xs:=[v4.val,v2.val,v3.val]) r836 marker836))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_object_get_prop_1_3 v4 v2 v3) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v4) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_own_prop") (xs:=[v2.val,v3.val]) r832 marker832))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v4) := p1.2.2 h1
    have p2 : Post base (.spec v0 v1 (F.spec_object_get_prop_2_3 v2 v3 v4) v5) := later prior
    have h2 : Entry base (.spec v0 v1 (F.spec_object_get_prop_2_3 v2 v3 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_object_get_prop_2") (xs:=[v2.val,v3.val,v4.val]) r837 marker837 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_object_get_prop_2_3 v2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 entry result origin _prior => by
    have i3 : (@F.spec_object_get_prop_2_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.full_descriptor_some_1 v5) (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_get_prop_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val] i3))))).mp (availableSlot ((readNode (k:="spec_object_get_prop_2") (xs:=[v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val]) r837 marker837 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_get_prop_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val] i3)))))
    exact ⟨((Reach.returned v1 (@F.full_descriptor_some_1 v5) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry _result origin prior => by
    have i3 : (@F.spec_object_get_prop_2_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.full_descriptor_undef_0) (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_get_prop_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3))))).mp (availableSlot ((readNode (k:="spec_object_get_prop_2") (xs:=[v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val]) r837 marker837 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_get_prop_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))))
    have p2 : Post base (.spec v1 v2 (F.spec_object_get_prop_3_3 v3 v4 v5) v6) := firstChild prior
    have h2 : Entry base (.spec v1 v2 (F.spec_object_get_prop_3_3 v3 v4 v5) v6) := ⟨z3, (.inl (neutral (k:="spec_object_get_prop_3") (xs:=[v3.val,v4.val,v5.val]) r838 marker838))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_object_get_prop_3_3 v3 v4 v5) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 _entry result origin _prior => by
    exact ⟨((Reach.descriptor v0 (@F.full_descriptor_undef_0) result).mpr origin.1), noMore⟩)
  (fun v0 v1 _v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_object_get_prop_2 v4 v3) v5) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_object_get_prop_2 v4 v3) v5) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_prop") (xs:=[v4.val,v3.val]) r835 marker835))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_object_get_prop_2 v4 v3) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 _v2 _v3 _v4 _g1 _entry result origin _prior => by
    exact ⟨((Reach.returned v0 (@F.nil_0 .t_value) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_to_string_1 (F.JsNumber_of_int_1 v3)) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_to_string_1 (F.JsNumber_of_int_1 v3)) v5) := ⟨origin.1, (.inl (neutral (k:="spec_to_string") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3))).val]) r898 marker898))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_to_string_1 (F.JsNumber_of_int_1 v3)) v5) := p2.2.2 h2
    have p3 : Post base (.spec v0 v1 (F.spec_function_proto_apply_get_args_1_4 v2 v3 v4 v5) v6) := later prior
    have h3 : Entry base (.spec v0 v1 (F.spec_function_proto_apply_get_args_1_4 v2 v3 v4 v5) v6) := ⟨origin.1, (.inl ((node (k:="spec_function_proto_apply_get_args_1") (xs:=[v2.val,v3.val,v4.val,v5.val]) r748 marker748 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.spec v0 v1 (F.spec_function_proto_apply_get_args_1_4 v2 v3 v4 v5) v6) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry _result origin prior => by
    have i3 : (@F.spec_function_proto_apply_get_args_1_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))) (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3)))))).mp (availableSlot ((readNode (k:="spec_function_proto_apply_get_args_1") (xs:=[v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val]) r748 marker748 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3))))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_get_2 v3 v6) v7) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_get_2 v3 v6) v7) := ⟨z3, (.inl (neutral (k:="spec_object_get") (xs:=[v3.val,v6.val]) r828 marker828))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_get_2 v3 v6) v7) := p1.2.2 h1
    have p2 : Post base (.spec v1 v2 (F.spec_function_proto_apply_get_args_2_4 v3 v4 v5 v7) v8) := later prior
    have h2 : Entry base (.spec v1 v2 (F.spec_function_proto_apply_get_args_2_4 v3 v4 v5 v7) v8) := ⟨z3, (.inl ((node (k:="spec_function_proto_apply_get_args_2") (xs:=[v3.val,v4.val,v5.val,v7.val]) r749 marker749 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_function_proto_apply_get_args_2_4 v3 v4 v5 v7) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry _result origin prior => by
    have i3 : (@F.spec_function_proto_apply_get_args_2_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)) (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3)))))).mp (availableSlot ((readNode (k:="spec_function_proto_apply_get_args_2") (xs:=[v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val]) r749 marker749 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))))
    have p1 : Post base (.spec v1 v2 (F.spec_function_proto_apply_get_args_3 v3 (F.sym40 v4 (F.sym45)) v5) v7) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_function_proto_apply_get_args_3 v3 (F.sym40 v4 (F.sym45)) v5) v7) := ⟨z3, (.inl (neutral (k:="spec_function_proto_apply_get_args") (xs:=[v3.val,(@F.sym40 v4 (@F.sym45)).val,v5.val]) r747 marker747))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_function_proto_apply_get_args_3 v3 (F.sym40 v4 (F.sym45)) v5) v7) := p1.2.2 h1
    have p2 : Post base (.spec v1 v2 (F.spec_function_proto_apply_get_args_3_2 v6 v7) v8) := later prior
    have h2 : Entry base (.spec v1 v2 (F.spec_function_proto_apply_get_args_3_2 v6 v7) v8) := ⟨z3, (.inl ((node (k:="spec_function_proto_apply_get_args_3") (xs:=[v6.val,v7.val]) r750 marker750 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_function_proto_apply_get_args_3_2 v6 v7) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 entry result origin _prior => by
    have i3 : (@F.spec_function_proto_apply_get_args_3_2 v3 (@F.ret_2 (.seq .t_value) v1 v4)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v4 (Site.first (Site.rest (Site.inputs "spec_function_proto_apply_get_args_3" [v3.val,(@F.ret_2 (.seq .t_value) v1 v4).val] i3)))).mp (availableSlot ((readNode (k:="spec_function_proto_apply_get_args_3") (xs:=[v3.val,(@F.ret_2 (.seq .t_value) v1 v4).val]) r750 marker750 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_function_proto_apply_get_args_3" [v3.val,(@F.ret_2 (.seq .t_value) v1 v4).val] i3))))
    exact ⟨((Reach.returned v1 (@F.sym47 .t_value v3 v4) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.spec v0 v1 (F.spec_function_proto_bind_length_1_2 v2 v3) v4) := firstChild prior
    have h2 : Entry base (.spec v0 v1 (F.spec_function_proto_bind_length_1_2 v2 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_function_proto_bind_length_1") (xs:=[v2.val,v3.val]) r759 marker759))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_function_proto_bind_length_1_2 v2 v3) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 _v4 _g1 _g2 _entry result origin _prior => by
    exact ⟨((Reach.returned v0 (@F.sym36 (@F.sym44)) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit27)) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit27)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_object_get") (xs:=[v2.val,(@F.lit27).val]) r828 marker828))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit27)) v4) := p1.2.2 h1
    have p2 : Post base (.spec v0 v1 (F.spec_function_proto_bind_length_2_2 v3 v4) v5) := later prior
    have h2 : Entry base (.spec v0 v1 (F.spec_function_proto_bind_length_2_2 v3 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_function_proto_bind_length_2") (xs:=[v3.val,v4.val]) r760 marker760 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_function_proto_bind_length_2_2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_function_proto_bind_length_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))) (Site.first (Site.rest (Site.inputs "spec_function_proto_bind_length_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3)))).mp (availableSlot ((readNode (k:="spec_function_proto_bind_length_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val]) r760 marker760 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_function_proto_bind_length_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))))
    have p1 : Post base (.spec v1 v2 (F.spec_to_int32_1 v6) v5) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_to_int32_1 v6) v5) := ⟨z3, (.inl (neutral (k:="spec_to_int32") (xs:=[(@F.value_prim_1 (@F.prim_number_1 v6)).val]) r886 marker886))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_to_int32_1 v6) v5) := p1.2.2 h1
    have p2 : Post base (.spec v1 v2 (F.spec_function_proto_bind_length_3_2 v5 v3) v4) := later prior
    have h2 : Entry base (.spec v1 v2 (F.spec_function_proto_bind_length_3_2 v5 v3) v4) := ⟨z3, (.inl ((node (k:="spec_function_proto_bind_length_3") (xs:=[v5.val,v3.val]) r761 marker761 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_function_proto_bind_length_3_2 v5 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _g1 entry result origin _prior => by
    have i3 : (@F.spec_function_proto_bind_length_3_2 (@F.ret_2 .t_int v1 v3) v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v3 (Site.first (Site.inputs "spec_function_proto_bind_length_3" [(@F.ret_2 .t_int v1 v3).val,v4.val] i3))).mp (availableSlot ((readNode (k:="spec_function_proto_bind_length_3") (xs:=[(@F.ret_2 .t_int v1 v3).val,v4.val]) r761 marker761 i3) origin.2).1 (Site.first (Site.inputs "spec_function_proto_bind_length_3" [(@F.ret_2 .t_int v1 v3).val,v4.val] i3)))
    exact ⟨((Reach.returned v1 (@F.sym36 (@F.sym44)) result).mpr z3), noMore⟩)
  (fun _v0 v1 _v2 v3 v4 _g1 entry result origin _prior => by
    have i3 : (@F.spec_function_proto_bind_length_3_2 (@F.ret_2 .t_int v1 v3) v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v3 (Site.first (Site.inputs "spec_function_proto_bind_length_3" [(@F.ret_2 .t_int v1 v3).val,v4.val] i3))).mp (availableSlot ((readNode (k:="spec_function_proto_bind_length_3") (xs:=[(@F.ret_2 .t_int v1 v3).val,v4.val]) r761 marker761 i3) origin.2).1 (Site.first (Site.inputs "spec_function_proto_bind_length_3" [(@F.ret_2 .t_int v1 v3).val,v4.val] i3)))
    exact ⟨((Reach.returned v1 (@F.sym36 (@F.sym43 v3 (@F.length_1 .t_value v4))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_string_1 v3) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_string_1 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_to_string") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3))).val]) r898 marker898))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_string_1 v3) v4) := p1.2.2 h1
    have p2 : Post base (.spec v0 v1 (F.spec_call_array_proto_join_vtsfj_1_2 v2 v4) v5) := later prior
    have h2 : Entry base (.spec v0 v1 (F.spec_call_array_proto_join_vtsfj_1_2 v2 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_call_array_proto_join_vtsfj_1") (xs:=[v2.val,v4.val]) r564 marker564 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_call_array_proto_join_vtsfj_1_2 v2 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_join_vtsfj_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (Site.first (Site.rest (Site.inputs "spec_call_array_proto_join_vtsfj_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))).mp (availableSlot ((readNode (k:="spec_call_array_proto_join_vtsfj_1") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val]) r564 marker564 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_array_proto_join_vtsfj_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_get_2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_get_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_object_get") (xs:=[v3.val,v4.val]) r828 marker828))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_get_2 v3 v4) v5) := p1.2.2 h1
    have p2 : Post base (.spec v1 v2 (F.spec_call_array_proto_join_vtsfj_2_2 v3 v5) v6) := later prior
    have h2 : Entry base (.spec v1 v2 (F.spec_call_array_proto_join_vtsfj_2_2 v3 v5) v6) := ⟨z3, (.inl ((node (k:="spec_call_array_proto_join_vtsfj_2") (xs:=[v3.val,v5.val]) r565 marker565 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_call_array_proto_join_vtsfj_2_2 v3 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _g1 entry result origin _prior => by
    have i3 : (@F.spec_call_array_proto_join_vtsfj_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.rest (Site.inputs "spec_call_array_proto_join_vtsfj_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))).mp (availableSlot ((readNode (k:="spec_call_array_proto_join_vtsfj_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val]) r565 marker565 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_array_proto_join_vtsfj_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))
    exact ⟨((Reach.returned v1 (@F.lit1) result).mpr z3), noMore⟩)
  step

theorem transferFamily39 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family39 cfg g xs) : Transfer base g xs :=
  Execution.Family39.rec (motive := fun g xs _ => Transfer base g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_join_vtsfj_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.rest (Site.inputs "spec_call_array_proto_join_vtsfj_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))).mp (availableSlot ((readNode (k:="spec_call_array_proto_join_vtsfj_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val]) r565 marker565 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_array_proto_join_vtsfj_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))
    have p2 : Post base (.expr v1 v2 (F.spec_to_string_1 v4) v5) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_to_string_1 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_to_string") (xs:=[v4.val]) r898 marker898))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_to_string_1 v4) v5) := p2.2.2 h2
    have p3 : Post base (.spec v1 v2 (F.spec_call_array_proto_join_vtsfj_3_1 v5) v6) := later prior
    have h3 : Entry base (.spec v1 v2 (F.spec_call_array_proto_join_vtsfj_3_1 v5) v6) := ⟨z3, (.inl ((node (k:="spec_call_array_proto_join_vtsfj_3") (xs:=[v5.val]) r566 marker566 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.spec v1 v2 (F.spec_call_array_proto_join_vtsfj_3_1 v5) v6) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 _v3 v4 entry result origin _prior => by
    have i3 : (@F.spec_call_array_proto_join_vtsfj_3_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (Site.first (Site.inputs "spec_call_array_proto_join_vtsfj_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))).mp (availableSlot ((readNode (k:="spec_call_array_proto_join_vtsfj_3") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val]) r566 marker566 i3) origin.2).1 (Site.first (Site.inputs "spec_call_array_proto_join_vtsfj_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))
    exact ⟨((Reach.returned v1 v4 result).mpr z3), noMore⟩)
  step

end JsProof.JSCert.Typed.Reach
