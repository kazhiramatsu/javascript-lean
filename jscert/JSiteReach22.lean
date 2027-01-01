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

theorem transferFamily22 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family22 cfg g xs) : Transfer base g xs :=
  Execution.Family22.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 entry _result origin prior => by
    have i3 : (@F.spec_arguments_object_map_5_10 v3 v4 v5 v6 v7 v8 v9 v10 v11 (@F.out_ter_2 v12 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v13))))).val.ok = true := entry.2.2
    have z3 : Retains base v12.val := (Reach.outState v12 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v13))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_arguments_object_map_5" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v10.val,v11.val,(@F.out_ter_2 v12 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v13)))).val] i3)))))))))))).mp (availableSlot ((readNode (k:="spec_arguments_object_map_5") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v10.val,v11.val,(@F.out_ter_2 v12 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v13)))).val]) r508 marker508 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_arguments_object_map_5" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v10.val,v11.val,(@F.out_ter_2 v12 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v13)))).val] i3))))))))))))
    have p1 : Post base (.expr v12 v2 (F.spec_make_arg_setter_2 v11 v6) v0) := firstChild prior
    have h1 : Entry base (.expr v12 v2 (F.spec_make_arg_setter_2 v11 v6) v0) := ⟨z3, (.inl (neutral (k:="spec_make_arg_setter") (xs:=[v11.val,v6.val]) r773 marker773))⟩
    have d1 : Return base (.expr v12 v2 (F.spec_make_arg_setter_2 v11 v6) v0) := p1.2.2 h1
    have p2 : Post base (.expr v12 v2 (F.spec_arguments_object_map_6_10 v3 v4 v5 v6 v7 v8 v9 v10 v13 v0) v14) := later prior
    have h2 : Entry base (.expr v12 v2 (F.spec_arguments_object_map_6_10 v3 v4 v5 v6 v7 v8 v9 v10 v13 v0) v14) := ⟨z3, (.inl ((node (k:="spec_arguments_object_map_6") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v10.val,v13.val,v0.val]) r509 marker509 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v12 v2 (F.spec_arguments_object_map_6_10 v3 v4 v5 v6 v7 v8 v9 v10 v13 v0) v14) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 _g1 entry _result origin prior => by
    have i3 : (@F.spec_arguments_object_map_6_10 v4 v5 v6 v7 v8 v9 v10 v11 v12 (@F.out_ter_2 v13 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v14))))).val.ok = true := entry.2.2
    have z3 : Retains base v13.val := (Reach.outState v13 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v14))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_arguments_object_map_6" [v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v10.val,v11.val,v12.val,(@F.out_ter_2 v13 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v14)))).val] i3)))))))))))).mp (availableSlot ((readNode (k:="spec_arguments_object_map_6") (xs:=[v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v10.val,v11.val,v12.val,(@F.out_ter_2 v13 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v14)))).val]) r509 marker509 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_arguments_object_map_6" [v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v10.val,v11.val,v12.val,(@F.out_ter_2 v13 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v14)))).val] i3))))))))))))
    have p2 : Post base (.expr v13 v3 (F.spec_object_define_own_prop_4 v9 (F.convert_prim_to_string_1 v11) v0 (F.false_0)) v1) := firstChild prior
    have h2 : Entry base (.expr v13 v3 (F.spec_object_define_own_prop_4 v9 (F.convert_prim_to_string_1 v11) v0 (F.false_0)) v1) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v9.val,(@F.convert_prim_to_string_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v11))).val,(@F.descriptor_of_attributes_1 v0).val,(@F.false_0).val]) r788 marker788))⟩
    have d2 : Return base (.expr v13 v3 (F.spec_object_define_own_prop_4 v9 (F.convert_prim_to_string_1 v11) v0 (F.false_0)) v1) := p2.2.2 h2
    have p3 : Post base (.expr v13 v3 (F.spec_arguments_object_map_7_9 v4 v5 v6 v7 v8 v9 v10 v11 v1) v15) := later prior
    have h3 : Entry base (.expr v13 v3 (F.spec_arguments_object_map_7_9 v4 v5 v6 v7 v8 v9 v10 v11 v1) v15) := ⟨z3, (.inl ((node (k:="spec_arguments_object_map_7") (xs:=[v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v10.val,v11.val,v1.val]) r510 marker510 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v13 v3 (F.spec_arguments_object_map_7_9 v4 v5 v6 v7 v8 v9 v10 v11 v1) v15) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 entry _result origin prior => by
    have i3 : (@F.spec_arguments_object_map_7_9 v2 v3 v4 v5 v6 v7 v8 v9 (@F.out_ter_2 v10 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v11)))))).val.ok = true := entry.2.2
    have z3 : Retains base v10.val := (Reach.outState v10 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v11)))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_arguments_object_map_7" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v10 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v11))))).val] i3))))))))))).mp (availableSlot ((readNode (k:="spec_arguments_object_map_7") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v10 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v11))))).val]) r510 marker510 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_arguments_object_map_7" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v10 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v11))))).val] i3)))))))))))
    have p1 : Post base (.expr v10 v1 (F.spec_arguments_object_map_2_8 v2 v3 v4 v5 v6 v7 v8 (F.sym43 v9 (F.sym45))) v12) := firstChild prior
    have h1 : Entry base (.expr v10 v1 (F.spec_arguments_object_map_2_8 v2 v3 v4 v5 v6 v7 v8 (F.sym43 v9 (F.sym45))) v12) := ⟨z3, (.inl (neutral (k:="spec_arguments_object_map_2") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.sym43 v9 (@F.sym45)).val]) r505 marker505))⟩
    have d1 : Return base (.expr v10 v1 (F.spec_arguments_object_map_2_8 v2 v3 v4 v5 v6 v7 v8 (F.sym43 v9 (F.sym45))) v12) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 _v3 v4 v5 _v6 v7 _g1 g2 g3 g4 _entry result origin _prior => by
    have z3 : Retains base v7.val := move g4 (objectWrite v2 v4 v1 (replaced g2 g3 (Reach.arguments v0 v5 (@F.builtin_get_args_obj_0) (@F.builtin_get_own_prop_args_obj_0) (@F.builtin_define_own_prop_args_obj_0) (@F.builtin_delete_args_obj_0))) (by exact (@total_object_write_3 v2 v4 v1 (first (inputs "object_binds" [v2.val,v4.val,v0.val] (positive g2))) (Witness.total v4 rfl) (transfer g3 (by exact (@total_object_for_args_object_6 v0 v5 (@F.builtin_get_args_obj_0) (@F.builtin_get_own_prop_args_obj_0) (@F.builtin_define_own_prop_args_obj_0) (@F.builtin_delete_args_obj_0) (first (rest (rest (inputs "object_binds" [v2.val,v4.val,v0.val] (positive g2))))) (Witness.total v5 rfl) (@total_builtin_get_args_obj_0).2 (@total_builtin_get_own_prop_args_obj_0).2 (@total_builtin_define_own_prop_args_obj_0).2 (@total_builtin_delete_args_obj_0).2 (shapeObj v0 (Stored.objectFits v0 (first (rest (rest (inputs "object_binds" [v2.val,v4.val,v0.val] (positive g2)))))))).2)) (by rw [widthState v2 (Stored.stateFits v2 (first (inputs "object_binds" [v2.val,v4.val,v0.val] (positive g2))))]; decide)).2) origin.1)
    exact ⟨((Reach.outVoid v7 result).mpr z3), noMore⟩)
  (fun v0 _v1 _v2 _v3 _entry result origin _prior => by
    exact ⟨((Reach.outVoid v0 result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 g1 g2 _g3 entry _result origin prior => by
    have i1 : v5.val.ok = true := entry.1
    have z3 : Retains base v2.val := unpack v1 v2 (@F.object_alloc_2 v5 v0) g2 (transfer g2 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v5 (Stored.stateFits v5 i1); exact (@total_object_alloc_2 v5 v0 i1 (transfer g1 (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0))) (@F.lit6) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0)) (@total_prealloc_object_proto_0).2).2 (@total_lit6).2).2) w_0_0 w_0_1 w_0_2 w_0_3).2)) (Reach.alloc v5 v0 origin.1)
    have p4 : Post base (.expr v2 v6 (F.spec_object_define_own_prop_4 v1 (F.lit27) v3 (F.false_0)) v4) := firstChild prior
    have h4 : Entry base (.expr v2 v6 (F.spec_object_define_own_prop_4 v1 (F.lit27) v3 (F.false_0)) v4) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v1.val,(@F.lit27).val,(@F.descriptor_of_attributes_1 v3).val,(@F.false_0).val]) r788 marker788))⟩
    have d4 : Return base (.expr v2 v6 (F.spec_object_define_own_prop_4 v1 (F.lit27) v3 (F.false_0)) v4) := p4.2.2 h4
    have p5 : Post base (.expr v2 v6 (F.spec_create_arguments_object_1_7 v7 v8 v9 v10 v11 v1 v4) v12) := later prior
    have h5 : Entry base (.expr v2 v6 (F.spec_create_arguments_object_1_7 v7 v8 v9 v10 v11 v1 v4) v12) := ⟨z3, (.inl ((node (k:="spec_create_arguments_object_1") (xs:=[v7.val,v8.val,v9.val,v10.val,v11.val,v1.val,v4.val]) r673 marker673 p5.1.2.2).mpr ⟨fun _ => d4, trivial⟩))⟩
    have d5 : Return base (.expr v2 v6 (F.spec_create_arguments_object_1_7 v7 v8 v9 v10 v11 v1 v4) v12) := p5.2.2 h5
    exact ⟨d5, twoMore h4 h5⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 entry _result origin prior => by
    have i3 : (@F.spec_create_arguments_object_1_7 v3 v4 v5 v6 v7 v8 (@F.out_ter_2 v9 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v10)))))).val.ok = true := entry.2.2
    have z3 : Retains base v9.val := (Reach.outState v9 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v10)))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_create_arguments_object_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v9 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v10))))).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_create_arguments_object_1") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v9 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v10))))).val]) r673 marker673 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_create_arguments_object_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v9 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v10))))).val] i3)))))))))
    have p1 : Post base (.expr v9 v2 (F.spec_arguments_object_map_5 v8 v4 v5 v6 v7) v0) := firstChild prior
    have h1 : Entry base (.expr v9 v2 (F.spec_arguments_object_map_5 v8 v4 v5 v6 v7) v0) := ⟨z3, (.inl (neutral (k:="spec_arguments_object_map") (xs:=[v8.val,v4.val,v5.val,v6.val,v7.val]) r503 marker503))⟩
    have d1 : Return base (.expr v9 v2 (F.spec_arguments_object_map_5 v8 v4 v5 v6 v7) v0) := p1.2.2 h1
    have p2 : Post base (.expr v9 v2 (F.spec_create_arguments_object_2_4 v3 v7 v8 v0) v11) := later prior
    have h2 : Entry base (.expr v9 v2 (F.spec_create_arguments_object_2_4 v3 v7 v8 v0) v11) := ⟨z3, (.inl ((node (k:="spec_create_arguments_object_2") (xs:=[v3.val,v7.val,v8.val,v0.val]) r674 marker674 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v9 v2 (F.spec_create_arguments_object_2_4 v3 v7 v8 v0) v11) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 _g1 entry _result origin prior => by
    have i3 : (@F.spec_create_arguments_object_2_4 v4 (@F.false_0) v5 (@F.out_void_1 v6)).val.ok = true := entry.2.2
    have z3 : Retains base v6.val := (Reach.outVoid v6 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_create_arguments_object_2" [v4.val,(@F.false_0).val,v5.val,(@F.out_void_1 v6).val] i3)))))).mp (availableSlot ((readNode (k:="spec_create_arguments_object_2") (xs:=[v4.val,(@F.false_0).val,v5.val,(@F.out_void_1 v6).val]) r674 marker674 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_create_arguments_object_2" [v4.val,(@F.false_0).val,v5.val,(@F.out_void_1 v6).val] i3))))))
    have p2 : Post base (.expr v6 v3 (F.spec_object_define_own_prop_4 v5 (F.lit20) v0 (F.false_0)) v1) := firstChild prior
    have h2 : Entry base (.expr v6 v3 (F.spec_object_define_own_prop_4 v5 (F.lit20) v0 (F.false_0)) v1) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v5.val,(@F.lit20).val,(@F.descriptor_of_attributes_1 v0).val,(@F.false_0).val]) r788 marker788))⟩
    have d2 : Return base (.expr v6 v3 (F.spec_object_define_own_prop_4 v5 (F.lit20) v0 (F.false_0)) v1) := p2.2.2 h2
    have p3 : Post base (.expr v6 v3 (F.spec_create_arguments_object_4_2 v5 v1) v7) := later prior
    have h3 : Entry base (.expr v6 v3 (F.spec_create_arguments_object_4_2 v5 v1) v7) := ⟨z3, (.inl ((node (k:="spec_create_arguments_object_4") (xs:=[v5.val,v1.val]) r676 marker676 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v6 v3 (F.spec_create_arguments_object_4_2 v5 v1) v7) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun v0 v1 v2 _v3 v4 v5 v6 v7 v8 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_create_arguments_object_2_4 v5 (@F.true_0) v6 (@F.out_void_1 v7)).val.ok = true := entry.2.2
    have z3 : Retains base v7.val := (Reach.outVoid v7 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_create_arguments_object_2" [v5.val,(@F.true_0).val,v6.val,(@F.out_void_1 v7).val] i3)))))).mp (availableSlot ((readNode (k:="spec_create_arguments_object_2") (xs:=[v5.val,(@F.true_0).val,v6.val,(@F.out_void_1 v7).val]) r674 marker674 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_create_arguments_object_2" [v5.val,(@F.true_0).val,v6.val,(@F.out_void_1 v7).val] i3))))))
    have p3 : Post base (.expr v7 v4 (F.spec_object_define_own_prop_4 v6 (F.lit21) v1 (F.false_0)) v2) := firstChild prior
    have h3 : Entry base (.expr v7 v4 (F.spec_object_define_own_prop_4 v6 (F.lit21) v1 (F.false_0)) v2) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v6.val,(@F.lit21).val,(@F.descriptor_of_attributes_1 v1).val,(@F.false_0).val]) r788 marker788))⟩
    have d3 : Return base (.expr v7 v4 (F.spec_object_define_own_prop_4 v6 (F.lit21) v1 (F.false_0)) v2) := p3.2.2 h3
    have p4 : Post base (.expr v7 v4 (F.spec_create_arguments_object_3_4 v6 v0 v1 v2) v8) := later prior
    have h4 : Entry base (.expr v7 v4 (F.spec_create_arguments_object_3_4 v6 v0 v1 v2) v8) := ⟨z3, (.inl ((node (k:="spec_create_arguments_object_3") (xs:=[v6.val,v0.val,v1.val,v2.val]) r675 marker675 p4.1.2.2).mpr ⟨fun _ => d3, trivial⟩))⟩
    have d4 : Return base (.expr v7 v4 (F.spec_create_arguments_object_3_4 v6 v0 v1 v2) v8) := p4.2.2 h4
    exact ⟨d4, twoMore h3 h4⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 entry _result origin prior => by
    have i3 : (@F.spec_create_arguments_object_3_4 v3 v4 v5 (@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7)))))).val.ok = true := entry.2.2
    have z3 : Retains base v6.val := (Reach.outState v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7)))) (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_create_arguments_object_3" [v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))).val] i3)))))).mp (availableSlot ((readNode (k:="spec_create_arguments_object_3") (xs:=[v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))).val]) r675 marker675 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_create_arguments_object_3" [v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))).val] i3))))))
    have p1 : Post base (.expr v6 v2 (F.spec_object_define_own_prop_4 v3 (F.lit20) v5 (F.false_0)) v0) := firstChild prior
    have h1 : Entry base (.expr v6 v2 (F.spec_object_define_own_prop_4 v3 (F.lit20) v5 (F.false_0)) v0) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v3.val,(@F.lit20).val,(@F.descriptor_of_attributes_1 v5).val,(@F.false_0).val]) r788 marker788))⟩
    have d1 : Return base (.expr v6 v2 (F.spec_object_define_own_prop_4 v3 (F.lit20) v5 (F.false_0)) v0) := p1.2.2 h1
    have p2 : Post base (.expr v6 v2 (F.spec_create_arguments_object_4_2 v3 v0) v8) := later prior
    have h2 : Entry base (.expr v6 v2 (F.spec_create_arguments_object_4_2 v3 v0) v8) := ⟨z3, (.inl ((node (k:="spec_create_arguments_object_4") (xs:=[v3.val,v0.val]) r676 marker676 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v6 v2 (F.spec_create_arguments_object_4_2 v3 v0) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 _v1 v2 v3 v4 entry result origin _prior => by
    have i3 : (@F.spec_create_arguments_object_4_2 v2 (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))))).val.ok = true := entry.2.2
    have z3 : Retains base v3.val := (Reach.outState v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (Site.first (Site.rest (Site.inputs "spec_create_arguments_object_4" [v2.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3)))).mp (availableSlot ((readNode (k:="spec_create_arguments_object_4") (xs:=[v2.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val]) r676 marker676 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_create_arguments_object_4" [v2.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3))))
    exact ⟨((Reach.outState v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_object_0).val,(@F.nil_0 .t_value).val]) r666 marker666))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v3) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_creating_function_object_proto_1_2 v2 v3) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_creating_function_object_proto_1_2 v2 v3) v4) := ⟨origin.1, (.inl ((node (k:="spec_creating_function_object_proto_1") (xs:=[v2.val,v3.val]) r684 marker684 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_creating_function_object_proto_1_2 v2 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_creating_function_object_proto_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) (Site.first (Site.rest (Site.inputs "spec_creating_function_object_proto_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] i3)))).mp (availableSlot ((readNode (k:="spec_creating_function_object_proto_1") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val]) r684 marker684 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_creating_function_object_proto_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] i3))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_4 v4 (F.lit23) (F.attributes_data_intro_4 (F.value_object_1 v3) (F.true_0) (F.false_0) (F.true_0)) (F.false_0)) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_4 v4 (F.lit23) (F.attributes_data_intro_4 (F.value_object_1 v3) (F.true_0) (F.false_0) (F.true_0)) (F.false_0)) v5) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v4.val,(@F.lit23).val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_object_1 v3) (@F.true_0) (@F.false_0) (@F.true_0)))).val,(@F.false_0).val]) r788 marker788))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_4 v4 (F.lit23) (F.attributes_data_intro_4 (F.value_object_1 v3) (F.true_0) (F.false_0) (F.true_0)) (F.false_0)) v5) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_creating_function_object_proto_2_3 v3 v4 v5) v6) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_creating_function_object_proto_2_3 v3 v4 v5) v6) := ⟨z3, (.inl ((node (k:="spec_creating_function_object_proto_2") (xs:=[v3.val,v4.val,v5.val]) r685 marker685 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_creating_function_object_proto_2_3 v3 v4 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_creating_function_object_proto_2_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_creating_function_object_proto_2" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] i3))))).mp (availableSlot ((readNode (k:="spec_creating_function_object_proto_2") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val]) r685 marker685 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_creating_function_object_proto_2" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] i3)))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 (F.lit30) (F.attributes_data_intro_4 (F.value_object_1 v4) (F.true_0) (F.false_0) (F.false_0)) (F.false_0)) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 (F.lit30) (F.attributes_data_intro_4 (F.value_object_1 v4) (F.true_0) (F.false_0) (F.false_0)) (F.false_0)) v6) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v3.val,(@F.lit30).val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_object_1 v4) (@F.true_0) (@F.false_0) (@F.false_0)))).val,(@F.false_0).val]) r788 marker788))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 (F.lit30) (F.attributes_data_intro_4 (F.value_object_1 v4) (F.true_0) (F.false_0) (F.false_0)) (F.false_0)) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 g1 g2 g3 g4 g5 _g6 entry _result origin prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_creating_function_object_4 v9 v10 v11 v12).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := unpack v8 v2 (@F.object_alloc_2 v0 v6) g5 (transfer g5 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v6 i1 (transfer g4 (SiteModel.Rep.clean (detailsRep v5 (@F.Some_1 (.seq .t_env_loc) v11) (@F.Some_1 (.seq .t_string) v9) (@F.Some_1 .t_funcbody v10) (@F.None_0 .t_object_loc) (@F.None_0 .t_value) (@F.None_0 (.seq .t_value)) (@F.None_0 .t_object_loc) (transferRep g3 (invokableRep v4 (@F.Some_1 .t_construct (@F.construct_default_0)) (@F.Some_1 .t_call (@F.call_default_0)) (@F.Some_1 .t_builtin_has_instance (@F.builtin_has_instance_function_0)) (transferRep g2 (getRep v3 (@F.builtin_get_function_0) (transferRep g1 (newRep (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_function_proto_0))) (@F.lit10) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_function_proto_0)) (@total_prealloc_function_proto_0).2).2 (@total_lit10).2)) (@total_builtin_get_function_0).2)) (@total_Some_1 .t_construct (@F.construct_default_0) (@total_construct_default_0).2).2 (@total_Some_1 .t_call (@F.call_default_0) (@total_call_default_0).2).2 (@total_Some_1 .t_builtin_has_instance (@F.builtin_has_instance_function_0) (@total_builtin_has_instance_function_0).2).2)) (@total_Some_1 (.seq .t_env_loc) v11 (first (rest (rest (inputs "spec_creating_function_object" [v9.val,v10.val,v11.val,v12.val] i3))))).2 (@total_Some_1 (.seq .t_string) v9 (first (inputs "spec_creating_function_object" [v9.val,v10.val,v11.val,v12.val] i3))).2 (@total_Some_1 .t_funcbody v10 (first (rest (inputs "spec_creating_function_object" [v9.val,v10.val,v11.val,v12.val] i3)))).2 (@total_None_0 .t_object_loc).2 (@total_None_0 .t_value).2 (@total_None_0 (.seq .t_value)).2 (@total_None_0 .t_object_loc).2))) w_0_0 w_0_1 w_0_2 w_0_3).2)) (Reach.alloc v0 v6 origin.1)
    have p7 : Post base (.expr v2 v1 (F.spec_object_define_own_prop_4 v8 (F.lit27) v7 (F.false_0)) v13) := firstChild prior
    have h7 : Entry base (.expr v2 v1 (F.spec_object_define_own_prop_4 v8 (F.lit27) v7 (F.false_0)) v13) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v8.val,(@F.lit27).val,(@F.descriptor_of_attributes_1 v7).val,(@F.false_0).val]) r788 marker788))⟩
    have d7 : Return base (.expr v2 v1 (F.spec_object_define_own_prop_4 v8 (F.lit27) v7 (F.false_0)) v13) := p7.2.2 h7
    have p8 : Post base (.expr v2 v1 (F.spec_creating_function_object_1_3 v12 v8 v13) v14) := later prior
    have h8 : Entry base (.expr v2 v1 (F.spec_creating_function_object_1_3 v12 v8 v13) v14) := ⟨z3, (.inl ((node (k:="spec_creating_function_object_1") (xs:=[v12.val,v8.val,v13.val]) r679 marker679 p8.1.2.2).mpr ⟨fun _ => d7, trivial⟩))⟩
    have d8 : Return base (.expr v2 v1 (F.spec_creating_function_object_1_3 v12 v8 v13) v14) := p8.2.2 h8
    exact ⟨d8, twoMore h7 h8⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.spec_creating_function_object_1_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_creating_function_object_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] i3))))).mp (availableSlot ((readNode (k:="spec_creating_function_object_1") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val]) r679 marker679 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_creating_function_object_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] i3)))))
    have p1 : Post base (.expr v1 v2 (F.spec_creating_function_object_proto_1 v4) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_creating_function_object_proto_1 v4) v6) := ⟨z3, (.inl (neutral (k:="spec_creating_function_object_proto") (xs:=[v4.val]) r683 marker683))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_creating_function_object_proto_1 v4) v6) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_creating_function_object_2_3 v3 v4 v6) v7) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_creating_function_object_2_3 v3 v4 v6) v7) := ⟨z3, (.inl ((node (k:="spec_creating_function_object_2") (xs:=[v3.val,v4.val,v6.val]) r680 marker680 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_creating_function_object_2_3 v3 v4 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 entry result origin _prior => by
    have i3 : (@F.spec_creating_function_object_2_3 (@F.false_0) v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_creating_function_object_2" [(@F.false_0).val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3))))).mp (availableSlot ((readNode (k:="spec_creating_function_object_2") (xs:=[(@F.false_0).val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val]) r680 marker680 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_creating_function_object_2" [(@F.false_0).val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3)))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 _v3 v4 v5 v6 v7 v8 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_creating_function_object_2_3 (@F.true_0) v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_creating_function_object_2" [(@F.true_0).val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val] i3))))).mp (availableSlot ((readNode (k:="spec_creating_function_object_2") (xs:=[(@F.true_0).val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val]) r680 marker680 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_creating_function_object_2" [(@F.true_0).val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val] i3)))))
    have p3 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit21) v4 (F.false_0)) v7) := firstChild prior
    have h3 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit21) v4 (F.false_0)) v7) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v5.val,(@F.lit21).val,(@F.descriptor_of_attributes_1 v4).val,(@F.false_0).val]) r788 marker788))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit21) v4 (F.false_0)) v7) := p3.2.2 h3
    have p4 : Post base (.expr v1 v2 (F.spec_creating_function_object_3_2 v5 v7) v8) := later prior
    have h4 : Entry base (.expr v1 v2 (F.spec_creating_function_object_3_2 v5 v7) v8) := ⟨z3, (.inl ((node (k:="spec_creating_function_object_3") (xs:=[v5.val,v7.val]) r681 marker681 p4.1.2.2).mpr ⟨fun _ => d3, trivial⟩))⟩
    have d4 : Return base (.expr v1 v2 (F.spec_creating_function_object_3_2 v5 v7) v8) := p4.2.2 h4
    exact ⟨d4, twoMore h3 h4⟩)
  (fun _v0 v1 v2 _v3 v4 v5 v6 v7 v8 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_creating_function_object_3_2 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))) (Site.first (Site.rest (Site.inputs "spec_creating_function_object_3" [v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val] i3)))).mp (availableSlot ((readNode (k:="spec_creating_function_object_3") (xs:=[v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val]) r681 marker681 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_creating_function_object_3" [v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val] i3))))
    have p3 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit19) v4 (F.false_0)) v7) := firstChild prior
    have h3 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit19) v4 (F.false_0)) v7) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v5.val,(@F.lit19).val,(@F.descriptor_of_attributes_1 v4).val,(@F.false_0).val]) r788 marker788))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit19) v4 (F.false_0)) v7) := p3.2.2 h3
    have p4 : Post base (.expr v1 v2 (F.spec_creating_function_object_4_2 v5 v7) v8) := later prior
    have h4 : Entry base (.expr v1 v2 (F.spec_creating_function_object_4_2 v5 v7) v8) := ⟨z3, (.inl ((node (k:="spec_creating_function_object_4") (xs:=[v5.val,v7.val]) r682 marker682 p4.1.2.2).mpr ⟨fun _ => d3, trivial⟩))⟩
    have d4 : Return base (.expr v1 v2 (F.spec_creating_function_object_4_2 v5 v7) v8) := p4.2.2 h4
    exact ⟨d4, twoMore h3 h4⟩)
  (fun _v0 v1 _v2 v3 v4 entry result origin _prior => by
    have i3 : (@F.spec_creating_function_object_4_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (Site.first (Site.rest (Site.inputs "spec_creating_function_object_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3)))).mp (availableSlot ((readNode (k:="spec_creating_function_object_4") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val]) r682 marker682 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_creating_function_object_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_call_default_3 v2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_call_default_3 v2 v3 v4) v5) := ⟨origin.1, (.inl (neutral (k:="spec_call_default") (xs:=[v2.val,v3.val,v4.val]) r588 marker588))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_call_default_3 v2 v3 v4) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_entering_func_code_4 v2 v3 v4 (F.spec_call_default_1_1 v2)) v5) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_entering_func_code_4 v2 v3 v4 (F.spec_call_default_1_1 v2)) v5) := ⟨origin.1, (.inl ((node (k:="spec_entering_func_code") (xs:=[v2.val,v3.val,v4.val,(@F.spec_call_default_1_1 v2).val]) r689 marker689 p1.1.2.2).mpr ⟨trivial, (neutral (k:="spec_call_default_1") (xs:=[v2.val]) r589 marker589), trivial⟩))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_entering_func_code_4 v2 v3 v4 (F.spec_call_default_1_1 v2)) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 _v2 v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_default_2_1 v3) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_default_2_1 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_call_default_2") (xs:=[v3.val]) r590 marker590))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_default_2_1 v3) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.prog v0 v1 (F.funcbody_prog_1 v2) v3) := firstChild prior
    have h2 : Entry base (.prog v0 v1 (F.funcbody_prog_1 v2) v3) := ⟨origin.1, (.inl (program (@F.funcbody_prog_1 v2) p2.1.2.2))⟩
    have d2 : Return base (.prog v0 v1 (F.funcbody_prog_1 v2) v3) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.spec_call_default_3_1 v3) v4) := later prior
    have h3 : Entry base (.expr v0 v1 (F.spec_call_default_3_1 v3) v4) := ⟨origin.1, (.inl ((node (k:="spec_call_default_3") (xs:=[v3.val]) r591 marker591 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_call_default_3_1 v3) v4) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  step

theorem transferFamily23 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family23 cfg g xs) : Transfer base g xs :=
  Execution.Family23.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 v1 _v2 v3 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_default_3_1 (F.out_ter_2 v0 (F.res_normal_1 (F.undef_0)))) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_default_3_1 (F.out_ter_2 v0 (F.res_normal_1 (F.undef_0)))) v3) := ⟨origin.1, (.inl ((node (k:="spec_call_default_3") (xs:=[(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val]) r591 marker591 p2.1.2.2).mpr ⟨fun _ => ((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) (Site.first (Site.inputs "spec_call_default_3" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] p2.1.2.2))).mpr origin.1), trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_default_3_1 (F.out_ter_2 v0 (F.res_normal_1 (F.undef_0)))) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.spec_call_default_3_1 (@F.out_ter_2 v1 (@F.res_return_1 v3))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_return_1 v3) (Site.first (Site.inputs "spec_call_default_3" [(@F.out_ter_2 v1 (@F.res_return_1 v3)).val] i3))).mp (availableSlot ((readNode (k:="spec_call_default_3") (xs:=[(@F.out_ter_2 v1 (@F.res_return_1 v3)).val]) r591 marker591 i3) origin.2).1 (Site.first (Site.inputs "spec_call_default_3" [(@F.out_ter_2 v1 (@F.res_return_1 v3)).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 v3) result).mpr z3), noMore⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.spec_call_default_3_1 (@F.out_ter_2 v1 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 v3) (Site.first (Site.inputs "spec_call_default_3" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))).mp (availableSlot ((readNode (k:="spec_call_default_3") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val]) r591 marker591 i3) origin.2).1 (Site.first (Site.inputs "spec_call_default_3" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_construct_default_2 v2 v3) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_construct_default_2 v2 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_construct_default") (xs:=[v2.val,v3.val]) r662 marker662))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_construct_default_2 v2 v3) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit30)) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit30)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_object_get") (xs:=[v2.val,(@F.lit30).val]) r828 marker828))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit30)) v4) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_construct_default_1_3 v2 v3 v4) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_construct_default_1_3 v2 v3 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_construct_default_1") (xs:=[v2.val,v3.val,v4.val]) r663 marker663 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_construct_default_1_3 v2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 g1 g2 g3 entry _result origin prior => by
    have i3 : (@F.spec_construct_default_1_3 v7 v8 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v9)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v9)) (Site.first (Site.rest (Site.rest (Site.inputs "spec_construct_default_1" [v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v9))).val] i3))))).mp (availableSlot ((readNode (k:="spec_construct_default_1") (xs:=[v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v9))).val]) r663 marker663 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_construct_default_1" [v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v9))).val] i3)))))
    have z4 : Retains base v2.val := unpack v4 v2 (@F.object_alloc_2 v1 v6) g3 (transfer g3 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v1 (Stored.stateFits v1 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v9)).val] (first (rest (rest (inputs "spec_construct_default_1" [v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v9))).val] i3))))))); exact (@total_object_alloc_2 v1 v6 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v9)).val] (first (rest (rest (inputs "spec_construct_default_1" [v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v9))).val] i3)))))) (transfer g2 (@total_object_new_2 v5 (@F.lit12) (transfer g1 (alternatives ((F.type_of_1 v9) = (F.type_object_0)) v9 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0))) (first (inputs "resvalue_value" [v9.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v9).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v9)).val] (first (rest (rest (inputs "spec_construct_default_1" [v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v9))).val] i3))))))))))) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0)) (@total_prealloc_object_proto_0).2).2)) (@total_lit12).2).2) w_0_0 w_0_1 w_0_2 w_0_3).2)) (Reach.alloc v1 v6 z3)
    have p4 : Post base (.expr v2 v3 (F.spec_call_3 v7 (F.value_object_1 v4) v8) v10) := firstChild prior
    have h4 : Entry base (.expr v2 v3 (F.spec_call_3 v7 (F.value_object_1 v4) v8) v10) := ⟨z4, (.inl (neutral (k:="spec_call") (xs:=[v7.val,(@F.value_object_1 v4).val,v8.val]) r543 marker543))⟩
    have d4 : Return base (.expr v2 v3 (F.spec_call_3 v7 (F.value_object_1 v4) v8) v10) := p4.2.2 h4
    have p5 : Post base (.expr v2 v3 (F.spec_construct_default_2_2 v4 v10) v11) := later prior
    have h5 : Entry base (.expr v2 v3 (F.spec_construct_default_2_2 v4 v10) v11) := ⟨z4, (.inl ((node (k:="spec_construct_default_2") (xs:=[v4.val,v10.val]) r664 marker664 p5.1.2.2).mpr ⟨fun _ => d4, trivial⟩))⟩
    have d5 : Return base (.expr v2 v3 (F.spec_construct_default_2_2 v4 v10) v11) := p5.2.2 h5
    exact ⟨d5, twoMore h4 h5⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 entry result origin _prior => by
    have i3 : (@F.spec_construct_default_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.rest (Site.inputs "spec_construct_default_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))).mp (availableSlot ((readNode (k:="spec_construct_default_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val]) r664 marker664 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_construct_default_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_creating_function_object_4 v2 v3 (F.execution_ctx_lexical_env_1 v1) (F.execution_ctx_strict_1 v1)) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_creating_function_object_4 v2 v3 (F.execution_ctx_lexical_env_1 v1) (F.execution_ctx_strict_1 v1)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_creating_function_object") (xs:=[v2.val,v3.val,(@F.execution_ctx_lexical_env_1 v1).val,(@F.execution_ctx_strict_1 v1).val]) r678 marker678))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_creating_function_object_4 v2 v3 (F.execution_ctx_lexical_env_1 v1) (F.execution_ctx_strict_1 v1)) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 _v2 entry result origin _prior => by
    have i3 : (@F.spec_from_descriptor_1 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.full_descriptor_undef_0) (Site.first (Site.inputs "spec_from_descriptor" [(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3))).mp (availableSlot ((readNode (k:="spec_from_descriptor") (xs:=[(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val]) r729 marker729 i3) origin.2).1 (Site.first (Site.inputs "spec_from_descriptor" [(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_from_descriptor_1 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.full_descriptor_some_1 v3) (Site.first (Site.inputs "spec_from_descriptor" [(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v3)).val] i3))).mp (availableSlot ((readNode (k:="spec_from_descriptor") (xs:=[(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v3)).val]) r729 marker729 i3) origin.2).1 (Site.first (Site.inputs "spec_from_descriptor" [(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v3)).val] i3)))
    have p1 : Post base (.expr v1 v2 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v5) := ⟨z3, (.inl (neutral (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_object_0).val,(@F.nil_0 .t_value).val]) r666 marker666))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v5) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_from_descriptor_1_2 v3 v5) v4) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_from_descriptor_1_2 v3 v5) v4) := ⟨z3, (.inl ((node (k:="spec_from_descriptor_1") (xs:=[v3.val,v5.val]) r730 marker730 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_from_descriptor_1_2 v3 v5) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry _result origin prior => by
    have i3 : (@F.spec_from_descriptor_1_2 (@F.attributes_data_of_1 v3) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) (Site.first (Site.rest (Site.inputs "spec_from_descriptor_1" [(@F.attributes_data_of_1 v3).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val] i3)))).mp (availableSlot ((readNode (k:="spec_from_descriptor_1") (xs:=[(@F.attributes_data_of_1 v3).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val]) r730 marker730 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_from_descriptor_1" [(@F.attributes_data_of_1 v3).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val] i3))))
    have p2 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit34) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v7) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit34) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v7) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v5.val,(@F.lit34).val,(@F.descriptor_of_attributes_1 v4).val,(@F.throw_false_0).val]) r788 marker788))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit34) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v7) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.spec_from_descriptor_2_3 v5 v3 v7) v6) := later prior
    have h3 : Entry base (.expr v1 v2 (F.spec_from_descriptor_2_3 v5 v3 v7) v6) := ⟨z3, (.inl ((node (k:="spec_from_descriptor_2") (xs:=[v5.val,v3.val,v7.val]) r731 marker731 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_from_descriptor_2_3 v5 v3 v7) v6) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 entry _result origin prior => by
    have i3 : (@F.spec_from_descriptor_2_3 v5 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_from_descriptor_2" [v5.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val] i3))))).mp (availableSlot ((readNode (k:="spec_from_descriptor_2") (xs:=[v5.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val]) r731 marker731 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_from_descriptor_2" [v5.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val] i3)))))
    have p2 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit35) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v8) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit35) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v8) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v5.val,(@F.lit35).val,(@F.descriptor_of_attributes_1 v4).val,(@F.throw_false_0).val]) r788 marker788))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit35) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v8) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.spec_from_descriptor_4_3 v5 v3 v8) v7) := later prior
    have h3 : Entry base (.expr v1 v2 (F.spec_from_descriptor_4_3 v5 v3 v8) v7) := ⟨z3, (.inl ((node (k:="spec_from_descriptor_4") (xs:=[v5.val,(@F.attributes_data_of_1 v3).val,v8.val]) r733 marker733 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_from_descriptor_4_3 v5 v3 v8) v7) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry _result origin prior => by
    have i3 : (@F.spec_from_descriptor_1_2 (@F.attributes_accessor_of_1 v3) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) (Site.first (Site.rest (Site.inputs "spec_from_descriptor_1" [(@F.attributes_accessor_of_1 v3).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val] i3)))).mp (availableSlot ((readNode (k:="spec_from_descriptor_1") (xs:=[(@F.attributes_accessor_of_1 v3).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val]) r730 marker730 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_from_descriptor_1" [(@F.attributes_accessor_of_1 v3).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val] i3))))
    have p2 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit25) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v7) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit25) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v7) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v5.val,(@F.lit25).val,(@F.descriptor_of_attributes_1 v4).val,(@F.throw_false_0).val]) r788 marker788))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit25) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v7) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.spec_from_descriptor_3_3 v5 v3 v7) v6) := later prior
    have h3 : Entry base (.expr v1 v2 (F.spec_from_descriptor_3_3 v5 v3 v7) v6) := ⟨z3, (.inl ((node (k:="spec_from_descriptor_3") (xs:=[v5.val,v3.val,v7.val]) r732 marker732 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_from_descriptor_3_3 v5 v3 v7) v6) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 entry _result origin prior => by
    have i3 : (@F.spec_from_descriptor_3_3 v5 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_from_descriptor_3" [v5.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val] i3))))).mp (availableSlot ((readNode (k:="spec_from_descriptor_3") (xs:=[v5.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val]) r732 marker732 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_from_descriptor_3" [v5.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val] i3)))))
    have p2 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit32) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v8) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit32) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v8) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v5.val,(@F.lit32).val,(@F.descriptor_of_attributes_1 v4).val,(@F.throw_false_0).val]) r788 marker788))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit32) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v8) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.spec_from_descriptor_4_3 v5 v3 v8) v7) := later prior
    have h3 : Entry base (.expr v1 v2 (F.spec_from_descriptor_4_3 v5 v3 v8) v7) := ⟨z3, (.inl ((node (k:="spec_from_descriptor_4") (xs:=[v5.val,(@F.attributes_accessor_of_1 v3).val,v8.val]) r733 marker733 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_from_descriptor_4_3 v5 v3 v8) v7) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 entry _result origin prior => by
    have i3 : (@F.spec_from_descriptor_4_3 v5 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_from_descriptor_4" [v5.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val] i3))))).mp (availableSlot ((readNode (k:="spec_from_descriptor_4") (xs:=[v5.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val]) r733 marker733 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_from_descriptor_4" [v5.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val] i3)))))
    have p2 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit24) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v8) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit24) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v8) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v5.val,(@F.lit24).val,(@F.descriptor_of_attributes_1 v4).val,(@F.throw_false_0).val]) r788 marker788))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit24) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v8) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.spec_from_descriptor_5_3 v5 v3 v8) v7) := later prior
    have h3 : Entry base (.expr v1 v2 (F.spec_from_descriptor_5_3 v5 v3 v8) v7) := ⟨z3, (.inl ((node (k:="spec_from_descriptor_5") (xs:=[v5.val,v3.val,v8.val]) r734 marker734 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_from_descriptor_5_3 v5 v3 v8) v7) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 entry _result origin prior => by
    have i3 : (@F.spec_from_descriptor_5_3 v5 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_from_descriptor_5" [v5.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val] i3))))).mp (availableSlot ((readNode (k:="spec_from_descriptor_5") (xs:=[v5.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val]) r734 marker734 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_from_descriptor_5" [v5.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val] i3)))))
    have p2 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit22) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v8) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit22) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v8) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v5.val,(@F.lit22).val,(@F.descriptor_of_attributes_1 v4).val,(@F.throw_false_0).val]) r788 marker788))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit22) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v8) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.spec_from_descriptor_6_2 v5 v8) v7) := later prior
    have h3 : Entry base (.expr v1 v2 (F.spec_from_descriptor_6_2 v5 v8) v7) := ⟨z3, (.inl ((node (k:="spec_from_descriptor_6") (xs:=[v5.val,v8.val]) r735 marker735 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_from_descriptor_6_2 v5 v8) v7) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 v3 v4 entry result origin _prior => by
    have i3 : (@F.spec_from_descriptor_6_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (Site.first (Site.rest (Site.inputs "spec_from_descriptor_6" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3)))).mp (availableSlot ((readNode (k:="spec_from_descriptor_6") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val]) r735 marker735 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_from_descriptor_6" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 _v3 _v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v2) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v2) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v2) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 _v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_global_eval_1_2 v2 v4) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_global_eval_1_2 v2 v4) v5) := ⟨origin.1, (.inl (neutral (k:="spec_call_global_eval_1") (xs:=[v2.val,v4.val]) r599 marker599))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_global_eval_1_2 v2 v4) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 v3 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) result).mpr origin.1), noMore⟩)
  (fun _v0 _v1 v2 v3 _v4 v5 _g1 _gextra1 _entry _result origin prior => by
    have p2 : Post base (.expr v2 v3 (F.spec_error_1 (F.native_error_syntax_0)) v5) := firstChild prior
    have h2 : Entry base (.expr v2 v3 (F.spec_error_1 (F.native_error_syntax_0)) v5) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_syntax_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v2 v3 (F.spec_error_1 (F.native_error_syntax_0)) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 _g1 _gextra1 _entry _result origin prior => by
    have p2 : Post base (.expr v3 v4 (F.spec_entering_eval_code_3 v5 (F.funcbody_intro_2 v2 v0) (F.spec_call_global_eval_2_1 v2)) v6) := firstChild prior
    have h2 : Entry base (.expr v3 v4 (F.spec_entering_eval_code_3 v5 (F.funcbody_intro_2 v2 v0) (F.spec_call_global_eval_2_1 v2)) v6) := ⟨origin.1, (.inl ((node (k:="spec_entering_eval_code") (xs:=[v5.val,(@F.funcbody_intro_2 v2 v0).val,(@F.spec_call_global_eval_2_1 v2).val]) r686 marker686 p2.1.2.2).mpr ⟨trivial, (neutral (k:="spec_call_global_eval_2") (xs:=[v2.val]) r600 marker600), trivial⟩))⟩
    have d2 : Return base (.expr v3 v4 (F.spec_entering_eval_code_3 v5 (F.funcbody_intro_2 v2 v0) (F.spec_call_global_eval_2_1 v2)) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.prog v1 v2 v3 v0) := firstChild prior
    have h1 : Entry base (.prog v1 v2 v3 v0) := ⟨origin.1, (.inl (program v3 p1.1.2.2))⟩
    have d1 : Return base (.prog v1 v2 v3 v0) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_call_global_eval_3_1 v0) v4) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_global_eval_3_1 v0) v4) := ⟨origin.1, (.inl ((node (k:="spec_call_global_eval_3") (xs:=[v0.val]) r601 marker601 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_global_eval_3_1 v0) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.spec_call_global_eval_3_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (Site.first (Site.inputs "spec_call_global_eval_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3))).mp (availableSlot ((readNode (k:="spec_call_global_eval_3") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val]) r601 marker601 i3) origin.2).1 (Site.first (Site.inputs "spec_call_global_eval_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) result).mpr z3), noMore⟩)
  step

end JsProof.JSCert.Typed.Reach
