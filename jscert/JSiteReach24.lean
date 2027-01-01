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

theorem transferFamily24 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family24 cfg g xs) : Transfer base g xs :=
  Execution.Family24.rec (motive := fun g xs _ => Transfer base g xs)
  (fun _v0 v1 _v2 v3 _g1 _g2 entry result origin _prior => by
    have i3 : (@F.spec_call_global_eval_3_1 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 v3 (Site.first (Site.inputs "spec_call_global_eval_3" [(@F.out_ter_2 v1 v3).val] i3))).mp (availableSlot ((readNode (k:="spec_call_global_eval_3") (xs:=[(@F.out_ter_2 v1 v3).val]) r601 marker601 i3) origin.2).1 (Site.first (Site.inputs "spec_call_global_eval_3" [(@F.out_ter_2 v1 v3).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) result).mpr z3), noMore⟩)
  (fun _v0 v1 _v2 v3 _g1 entry result origin _prior => by
    have i3 : (@F.spec_call_global_eval_3_1 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 v3 (Site.first (Site.inputs "spec_call_global_eval_3" [(@F.out_ter_2 v1 v3).val] i3))).mp (availableSlot ((readNode (k:="spec_call_global_eval_3") (xs:=[(@F.out_ter_2 v1 v3).val]) r601 marker601 i3) origin.2).1 (Site.first (Site.inputs "spec_call_global_eval_3" [(@F.out_ter_2 v1 v3).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_throw_1 (@F.res_value_1 v3)) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 _v5 _v6 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_to_number_1 v2) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_to_number_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_to_number") (xs:=[v2.val]) r891 marker891))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_to_number_1 v2) v4) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.spec_call_global_is_nan_1_1 v4) v3) := later prior
    have h3 : Entry base (.expr v0 v1 (F.spec_call_global_is_nan_1_1 v4) v3) := ⟨origin.1, (.inl ((node (k:="spec_call_global_is_nan_1") (xs:=[v4.val]) r603 marker603 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_call_global_is_nan_1_1 v4) v3) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun v0 _v1 _v2 v3 v4 _g1 entry result origin _prior => by
    have i3 : (@F.spec_call_global_is_nan_1_1 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))))).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) (Site.first (Site.inputs "spec_call_global_is_nan_1" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val] i3))).mp (availableSlot ((readNode (k:="spec_call_global_is_nan_1") (xs:=[(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val]) r603 marker603 i3) origin.2).1 (Site.first (Site.inputs "spec_call_global_is_nan_1" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val] i3)))
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 _v5 _v6 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_to_number_1 v2) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_to_number_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_to_number") (xs:=[v2.val]) r891 marker891))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_to_number_1 v2) v4) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.spec_call_global_is_finite_1_1 v4) v3) := later prior
    have h3 : Entry base (.expr v0 v1 (F.spec_call_global_is_finite_1_1 v4) v3) := ⟨origin.1, (.inl ((node (k:="spec_call_global_is_finite_1") (xs:=[v4.val]) r602 marker602 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_call_global_is_finite_1_1 v4) v3) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun v0 _v1 _v2 v3 v4 _g1 entry result origin _prior => by
    have i3 : (@F.spec_call_global_is_finite_1_1 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))))).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) (Site.first (Site.inputs "spec_call_global_is_finite_1" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val] i3))).mp (availableSlot ((readNode (k:="spec_call_global_is_finite_1") (xs:=[(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val]) r602 marker602 i3) origin.2).1 (Site.first (Site.inputs "spec_call_global_is_finite_1" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val] i3)))
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) result).mpr z3), noMore⟩)
  (fun v0 v1 _v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_call_1_2 v4 v3) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_call_1_2 v4 v3) v5) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_call_1") (xs:=[v4.val,v3.val]) r604 marker604))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_call_1_2 v4 v3) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) v4) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) v4) v3) := ⟨origin.1, (.inl (neutral (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_object_0).val,v4.val]) r666 marker666))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) v4) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 _v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_to_object_1 v2) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_to_object_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_to_object") (xs:=[v2.val]) r894 marker894))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_to_object_1 v2) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_new_1_1 v3) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_new_1_1 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_new_1") (xs:=[v3.val]) r636 marker636))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_new_1_1 v3) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 v2 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 v2)) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 _v3 v4 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := firstChild prior
    have h3 : Entry base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_to_object") (xs:=[v2.val]) r894 marker894))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 _v1 _v2 v3 v4 v5 _g1 g2 g3 entry result origin _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z3 : Retains base v5.val := unpack v4 v5 (@F.object_alloc_2 v0 v3) g3 (transfer g3 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v3 i1 (transfer g2 (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0))) (@F.lit12) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0)) (@total_prealloc_object_proto_0).2).2 (@total_lit12).2).2) w_0_0 w_0_1 w_0_2 w_0_3).2)) (Reach.alloc v0 v3 origin.1)
    exact ⟨((Reach.outState v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 _v3 _v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_get_proto_of_1_1 v2) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_get_proto_of_1_1 v2) v5) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_get_proto_of_1") (xs:=[v2.val]) r626 marker626))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_get_proto_of_1_1 v2) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 _v2 v3 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 _v5 _v6 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_get_own_prop_descriptor_1_2 v2 v3) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_get_own_prop_descriptor_1_2 v2 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_get_own_prop_descriptor_1") (xs:=[v2.val,v3.val]) r624 marker624))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_get_own_prop_descriptor_1_2 v2 v3) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_string_1 v3) v5) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_string_1 v3) v5) := ⟨origin.1, (.inl (neutral (k:="spec_to_string") (xs:=[v3.val]) r898 marker898))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_string_1 v3) v5) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_get_own_prop_descriptor_2_2 v2 v5) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_get_own_prop_descriptor_2_2 v2 v5) v4) := ⟨origin.1, (.inl ((node (k:="spec_call_object_get_own_prop_descriptor_2") (xs:=[v2.val,v5.val]) r625 marker625 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_get_own_prop_descriptor_2_2 v2 v5) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_call_object_get_own_prop_descriptor_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (Site.first (Site.rest (Site.inputs "spec_call_object_get_own_prop_descriptor_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))).mp (availableSlot ((readNode (k:="spec_call_object_get_own_prop_descriptor_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val]) r625 marker625 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_object_get_own_prop_descriptor_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))
    have p1 : Post base (.spec v1 v2 (F.spec_object_get_own_prop_2 v3 v4) v6) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_object_get_own_prop_2 v3 v4) v6) := ⟨z3, (.inl (neutral (k:="spec_object_get_own_prop") (xs:=[v3.val,v4.val]) r832 marker832))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_object_get_own_prop_2 v3 v4) v6) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_from_descriptor_1 v6) v5) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_from_descriptor_1 v6) v5) := ⟨z3, (.inl ((node (k:="spec_from_descriptor") (xs:=[v6.val]) r729 marker729 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_from_descriptor_1 v6) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 v1 v2 v3 _v4 _v5 v6 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_create_1_2 v2 v3) v6) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_create_1_2 v2 v3) v6) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_create_1") (xs:=[v2.val,v3.val]) r605 marker605))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_create_1_2 v2 v3) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 v4 _gextra1 _entry _result origin prior => by
    have p3 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := firstChild prior
    have h3 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 _gextra1 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v5) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v5) := ⟨origin.1, (.inl (neutral (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_object_0).val,(@F.nil_0 .t_value).val]) r666 marker666))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v5) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_create_2_3 v5 v2 v3) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_create_2_3 v5 v2 v3) v4) := ⟨origin.1, (.inl ((node (k:="spec_call_object_create_2") (xs:=[v5.val,v2.val,v3.val]) r606 marker606 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_create_2_3 v5 v2 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 g2 g3 entry _result origin prior => by
    have i3 : (@F.spec_call_object_create_2_3 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v7 v8).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (Site.first (Site.inputs "spec_call_object_create_2" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v7.val,v8.val] i3))).mp (availableSlot ((readNode (k:="spec_call_object_create_2") (xs:=[(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v7.val,v8.val]) r606 marker606 i3) origin.2).1 (Site.first (Site.inputs "spec_call_object_create_2" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v7.val,v8.val] i3)))
    have z4 : Retains base v6.val := move g3 (objectWrite v0 v3 v5 (replaced g1 g2 (Reach.prototype v4 v7)) (by exact (@total_object_write_3 v0 v3 v5 (first (inputs "object_binds" [v0.val,v3.val,v4.val] (positive g1))) (Witness.total v3 rfl) (transfer g2 (SiteModel.Rep.clean (prototypeRep v4 v7 (Stored.objectFits v4 (first (rest (rest (inputs "object_binds" [v0.val,v3.val,v4.val] (positive g1)))))) (first (rest (inputs "spec_call_object_create_2" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v7.val,v8.val] i3)))))) (by rw [widthState v0 (Stored.stateFits v0 (first (inputs "object_binds" [v0.val,v3.val,v4.val] (positive g1))))]; decide)).2) z3)
    have p4 : Post base (.expr v6 v2 (F.spec_call_object_create_3_2 v3 v8) v9) := firstChild prior
    have h4 : Entry base (.expr v6 v2 (F.spec_call_object_create_3_2 v3 v8) v9) := ⟨z4, (.inl (neutral (k:="spec_call_object_create_3") (xs:=[v3.val,v8.val]) r607 marker607))⟩
    have d4 : Return base (.expr v6 v2 (F.spec_call_object_create_3_2 v3 v8) v9) := p4.2.2 h4
    exact ⟨d4, oneMore h4⟩)
  step

theorem transferFamily25 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family25 cfg g xs) : Transfer base g xs :=
  Execution.Family25.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 v1 v2 v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_define_props_1_2 v2 v3) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_define_props_1_2 v2 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_define_props_1") (xs:=[(@F.value_object_1 v2).val,v3.val]) r612 marker612))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_define_props_1_2 v2 v3) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _v6 _v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_define_prop_1_3 v2 v3 v4) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_define_prop_1_3 v2 v3 v4) v5) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_define_prop_1") (xs:=[v2.val,v3.val,v4.val]) r608 marker608))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_define_prop_1_3 v2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 _v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v5) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_string_1 v3) v5) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_string_1 v3) v5) := ⟨origin.1, (.inl (neutral (k:="spec_to_string") (xs:=[v3.val]) r898 marker898))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_string_1 v3) v5) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_define_prop_2_3 v2 v5 v4) v6) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_define_prop_2_3 v2 v5 v4) v6) := ⟨origin.1, (.inl ((node (k:="spec_call_object_define_prop_2") (xs:=[v2.val,v5.val,v4.val]) r609 marker609 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_define_prop_2_3 v2 v5 v4) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.spec_call_object_define_prop_2_3 v3 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) v5).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (Site.first (Site.rest (Site.inputs "spec_call_object_define_prop_2" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val] i3)))).mp (availableSlot ((readNode (k:="spec_call_object_define_prop_2") (xs:=[v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val]) r609 marker609 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_object_define_prop_2" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val] i3))))
    have p1 : Post base (.spec v0 v2 (F.spec_to_descriptor_1 v5) v7) := firstChild prior
    have h1 : Entry base (.spec v0 v2 (F.spec_to_descriptor_1 v5) v7) := ⟨z3, (.inl (neutral (k:="spec_to_descriptor") (xs:=[v5.val]) r865 marker865))⟩
    have d1 : Return base (.spec v0 v2 (F.spec_to_descriptor_1 v5) v7) := p1.2.2 h1
    have p2 : Post base (.expr v0 v2 (F.spec_call_object_define_prop_3_3 v3 v4 v7) v6) := later prior
    have h2 : Entry base (.expr v0 v2 (F.spec_call_object_define_prop_3_3 v3 v4 v7) v6) := ⟨z3, (.inl ((node (k:="spec_call_object_define_prop_3") (xs:=[v3.val,v4.val,v7.val]) r610 marker610 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v2 (F.spec_call_object_define_prop_3_3 v3 v4 v7) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.spec_call_object_define_prop_3_3 v3 v4 (@F.ret_2 .t_descriptor v0 v5)).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.returned v0 v5 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_object_define_prop_3" [v3.val,v4.val,(@F.ret_2 .t_descriptor v0 v5).val] i3))))).mp (availableSlot ((readNode (k:="spec_call_object_define_prop_3") (xs:=[v3.val,v4.val,(@F.ret_2 .t_descriptor v0 v5).val]) r610 marker610 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_object_define_prop_3" [v3.val,v4.val,(@F.ret_2 .t_descriptor v0 v5).val] i3)))))
    have p1 : Post base (.expr v0 v2 (F.spec_object_define_own_prop_4 v3 v4 v5 (F.throw_true_0)) v6) := firstChild prior
    have h1 : Entry base (.expr v0 v2 (F.spec_object_define_own_prop_4 v3 v4 v5 (F.throw_true_0)) v6) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v3.val,v4.val,v5.val,(@F.throw_true_0).val]) r788 marker788))⟩
    have d1 : Return base (.expr v0 v2 (F.spec_object_define_own_prop_4 v3 v4 v5 (F.throw_true_0)) v6) := p1.2.2 h1
    have p2 : Post base (.expr v0 v2 (F.spec_call_object_define_prop_4_2 v3 v6) v7) := later prior
    have h2 : Entry base (.expr v0 v2 (F.spec_call_object_define_prop_4_2 v3 v6) v7) := ⟨z3, (.inl ((node (k:="spec_call_object_define_prop_4") (xs:=[v3.val,v6.val]) r611 marker611 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v2 (F.spec_call_object_define_prop_4_2 v3 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 _v2 v3 v4 entry result origin _prior => by
    have i3 : (@F.spec_call_object_define_prop_4_2 v3 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))))).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (Site.first (Site.rest (Site.inputs "spec_call_object_define_prop_4" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3)))).mp (availableSlot ((readNode (k:="spec_call_object_define_prop_4") (xs:=[v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val]) r611 marker611 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_object_define_prop_4" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3))))
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 _v5 _v6 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_define_props_1_2 v2 v3) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_define_props_1_2 v2 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_define_props_1") (xs:=[v2.val,v3.val]) r612 marker612))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_define_props_1_2 v2 v3) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_object_1 v3) v5) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_object_1 v3) v5) := ⟨origin.1, (.inl (neutral (k:="spec_to_object") (xs:=[v3.val]) r894 marker894))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_object_1 v3) v5) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_define_props_2_2 v5 v2) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_define_props_2_2 v5 v2) v4) := ⟨origin.1, (.inl ((node (k:="spec_call_object_define_props_2") (xs:=[v5.val,v2.val]) r613 marker613 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_define_props_2_2 v5 v2) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry _result origin prior => by
    have i3 : (@F.spec_call_object_define_props_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))) v3).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) (Site.first (Site.inputs "spec_call_object_define_props_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val,v3.val] i3))).mp (availableSlot ((readNode (k:="spec_call_object_define_props_2") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val,v3.val]) r613 marker613 i3) origin.2).1 (Site.first (Site.inputs "spec_call_object_define_props_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val,v3.val] i3)))
    have p2 : Post base (.expr v1 v2 (F.spec_call_object_define_props_3_4 v3 v4 v5 (F.nil_0)) v6) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_object_define_props_3_4 v3 v4 v5 (F.nil_0)) v6) := ⟨z3, (.inl (neutral (k:="spec_call_object_define_props_3") (xs:=[v3.val,v4.val,v5.val,(@F.nil_0 (.pair .t_string .t_descriptor)).val]) r614 marker614))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_object_define_props_3_4 v3 v4 v5 (F.nil_0)) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 _v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_call_object_define_props_6_2 v2 v4) v5) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_call_object_define_props_6_2 v2 v4) v5) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_define_props_6") (xs:=[v2.val,v4.val]) r617 marker617))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_call_object_define_props_6_2 v2 v4) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_get_2 v3 v4) v8) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_get_2 v3 v4) v8) := ⟨origin.1, (.inl (neutral (k:="spec_object_get") (xs:=[v3.val,v4.val]) r828 marker828))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_get_2 v3 v4) v8) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_define_props_4_6 v8 v2 v3 v4 v5 v6) v7) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_define_props_4_6 v8 v2 v3 v4 v5 v6) v7) := ⟨origin.1, (.inl ((node (k:="spec_call_object_define_props_4") (xs:=[v8.val,v2.val,v3.val,v4.val,v5.val,v6.val]) r615 marker615 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_define_props_4_6 v8 v2 v3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v8 v9 v10 v11 entry _result origin prior => by
    have i3 : (@F.spec_call_object_define_props_4_6 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))) v4 v5 v8 v9 v10).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (Site.first (Site.inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] i3))).mp (availableSlot ((readNode (k:="spec_call_object_define_props_4") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val]) r615 marker615 i3) origin.2).1 (Site.first (Site.inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] i3)))
    have p1 : Post base (.spec v1 v2 (F.spec_to_descriptor_1 v3) v11) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_to_descriptor_1 v3) v11) := ⟨z3, (.inl (neutral (k:="spec_to_descriptor") (xs:=[v3.val]) r865 marker865))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_to_descriptor_1 v3) v11) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_call_object_define_props_5_6 v4 v5 v8 v9 v10 v11) v6) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_object_define_props_5_6 v4 v5 v8 v9 v10 v11) v6) := ⟨z3, (.inl ((node (k:="spec_call_object_define_props_5") (xs:=[v4.val,v5.val,v8.val,v9.val,v10.val,v11.val]) r616 marker616 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_object_define_props_5_6 v4 v5 v8 v9 v10 v11) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.spec_call_object_define_props_5_6 v4 v5 v7 v8 v9 (@F.ret_2 .t_descriptor v0 v3)).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.returned v0 v3 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_call_object_define_props_5" [v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_call_object_define_props_5") (xs:=[v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val]) r616 marker616 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_call_object_define_props_5" [v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val] i3))))))))
    have p1 : Post base (.expr v0 v2 (F.spec_call_object_define_props_3_4 v4 v5 v8 (F.sym38 v9 (F.sym42 v7 v3))) v6) := firstChild prior
    have h1 : Entry base (.expr v0 v2 (F.spec_call_object_define_props_3_4 v4 v5 v8 (F.sym38 v9 (F.sym42 v7 v3))) v6) := ⟨z3, (.inl (neutral (k:="spec_call_object_define_props_3") (xs:=[v4.val,v5.val,v8.val,(@F.sym38 (.pair .t_string .t_descriptor) v9 (@F.sym42 .t_string .t_descriptor v7 v3)).val]) r614 marker614))⟩
    have d1 : Return base (.expr v0 v2 (F.spec_call_object_define_props_3_4 v4 v5 v8 (F.sym38 v9 (F.sym42 v7 v3))) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_4 v2 v3 v4 (F.throw_true_0)) v6) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_4 v2 v3 v4 (F.throw_true_0)) v6) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v2.val,v3.val,v4.val,(@F.throw_true_0).val]) r788 marker788))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_4 v2 v3 v4 (F.throw_true_0)) v6) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_define_props_7_3 v6 v2 v5) v7) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_define_props_7_3 v6 v2 v5) v7) := ⟨origin.1, (.inl ((node (k:="spec_call_object_define_props_7") (xs:=[v6.val,v2.val,v5.val]) r618 marker618 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_define_props_7_3 v6 v2 v5) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_call_object_define_props_7_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))) v3 v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) (Site.first (Site.inputs "spec_call_object_define_props_7" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v3.val,v4.val] i3))).mp (availableSlot ((readNode (k:="spec_call_object_define_props_7") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v3.val,v4.val]) r618 marker618 i3) origin.2).1 (Site.first (Site.inputs "spec_call_object_define_props_7" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v3.val,v4.val] i3)))
    have p1 : Post base (.expr v1 v2 (F.spec_call_object_define_props_6_2 v3 v4) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_call_object_define_props_6_2 v3 v4) v6) := ⟨z3, (.inl (neutral (k:="spec_call_object_define_props_6") (xs:=[v3.val,v4.val]) r617 marker617))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_call_object_define_props_6_2 v3 v4) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 _v4 _v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_seal_1_1 v2) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_seal_1_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_seal_1") (xs:=[v2.val]) r651 marker651))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_seal_1_1 v2) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_seal_2_2 v2 v3) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_seal_2_2 v2 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_seal_2") (xs:=[v2.val,v3.val]) r652 marker652))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_seal_2_2 v2 v3) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_own_prop") (xs:=[v2.val,v4.val]) r832 marker832))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_seal_3_4 v2 v4 v3 v6) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_seal_3_4 v2 v4 v3 v6) v5) := ⟨origin.1, (.inl ((node (k:="spec_call_object_seal_3") (xs:=[v2.val,v4.val,v3.val,v6.val]) r653 marker653 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_seal_3_4 v2 v4 v3 v6) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 entry _result origin prior => by
    have i3 : (@F.spec_call_object_seal_3_4 v3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v6))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.descriptor v1 (@F.full_descriptor_some_1 v6) (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3)))))).mp (availableSlot ((readNode (k:="spec_call_object_seal_3") (xs:=[v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val]) r653 marker653 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3))))))
    have p2 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 v5 (F.descriptor_of_attributes_1 v7) (F.throw_true_0)) v8) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 v5 (F.descriptor_of_attributes_1 v7) (F.throw_true_0)) v8) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v3.val,v5.val,(@F.descriptor_of_attributes_1 v7).val,(@F.throw_true_0).val]) r788 marker788))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 v5 (F.descriptor_of_attributes_1 v7) (F.throw_true_0)) v8) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.spec_call_object_seal_4_3 v3 v4 v8) v9) := later prior
    have h3 : Entry base (.expr v1 v2 (F.spec_call_object_seal_4_3 v3 v4 v8) v9) := ⟨z3, (.inl ((node (k:="spec_call_object_seal_4") (xs:=[v3.val,v4.val,v8.val]) r654 marker654 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_call_object_seal_4_3 v3 v4 v8) v9) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  step

end JsProof.JSCert.Typed.Reach
