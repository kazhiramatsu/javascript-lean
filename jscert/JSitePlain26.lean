import JSitePlainTransfer

namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total Total.Site Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily26 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family26 cfg g xs) : Transfer g xs :=
  Execution.Family26.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_seal_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] := projected (k:="spec_call_object_seal_4") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val]) r654 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) (first (rest (rest (inputs "spec_call_object_seal_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] i3)))) z3.2.2.1
    have z8 : Free (@F.spec_call_object_seal_2_2 v3 v4).val := assembled (k:="spec_call_object_seal_2") (xs:=[v3.val,v4.val]) r652 ⟨z3.1, z3.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_call_object_seal_2_2 v3 v4) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] (first (rest (rest (inputs "spec_call_object_seal_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] i3)))))), i2, (@total_spec_call_object_seal_2_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "spec_call_object_seal_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] i3)))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z11 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun v0 v1 _v2 v3 g1 _entry before _prior => by
    have z3 : FreeList [v3.val,(@F.nil_0 .t_string).val] := projected (k:="spec_call_object_seal_2") (xs:=[v3.val,(@F.nil_0 .t_string).val]) r652 (@total_spec_call_object_seal_2_2 v3 (@F.nil_0 .t_string) (Witness.total v3 rfl) (@total_nil_0 .t_string).2).2 before.2.2
    have z4 : Free v1.val := changedSlot (@F.false_0) v0 v3 v1 g1 before.1
    have z5 : Free (@F.value_object_1 v3).val := @make_value_object_1 v3 z3.1
    have z6 : Free (@F.resvalue_value_1 (@F.value_object_1 v3)).val := @make_resvalue_value_1 (@F.value_object_1 v3) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) z6
    have z8 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) z4 z7
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (rest (rest (rest (inputs "object_heap_set_extensible" [(@F.false_0).val,v0.val,v3.val,v1.val] (positive g1)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_freeze_0) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_object_freeze_0).val,v4.val,v5.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_object_freeze_0).val,v4.val,v5.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g1 z3.2.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.spec_call_object_freeze_1_1 v2).val := assembled (k:="spec_call_object_freeze_1") (xs:=[v2.val]) r619 ⟨z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_freeze_1_1 v2) v3) := ⟨⟨i1, i2, (@total_spec_call_object_freeze_1_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z9 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 _v2 v3 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z8 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free v2.val := bounded_object_loc v2 (Witness.total v2 rfl)
    have z5 : Free v3.val := bounded_strings v3 (first (rest (rest (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1)))))
    have z6 : Free (@F.spec_call_object_freeze_2_2 v2 v3).val := assembled (k:="spec_call_object_freeze_2") (xs:=[v2.val,v3.val]) r620 ⟨z4, z5, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_freeze_2_2 v2 v3) v4) := ⟨⟨(first (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1))), i2, (@total_spec_call_object_freeze_2_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1)))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z9 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_freeze_2_2 v2 (@F.sym47 .t_string v4 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.sym47 .t_string v4 v3).val] := projected (k:="spec_call_object_freeze_2") (xs:=[v2.val,(@F.sym47 .t_string v4 v3).val]) r620 i3 before.2.2
    have z4 : FreeList [v4.val,v3.val] := @expose_sym47 .t_string v4 v3 rfl (first (rest (inputs "spec_call_object_freeze_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3))) z3.2.1
    have z5 : Free (@F.spec_object_get_own_prop_2 v2 v4).val := assembled (k:="spec_object_get_own_prop") (xs:=[v2.val,v4.val]) r832 ⟨z3.1, z4.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := ⟨⟨i1, i2, (@total_spec_object_get_own_prop_2 v2 v4 (Witness.total v2 rfl) (first (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_freeze_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_call_object_freeze_3_4 v2 v4 v3 v6).val := assembled (k:="spec_call_object_freeze_3") (xs:=[v2.val,v4.val,v3.val,v6.val]) r621 ⟨z3.1, z4.1, z4.2.1, z8, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_freeze_3_4 v2 v4 v3 v6) v5) := ⟨⟨i1, i2, (@total_spec_call_object_freeze_3_4 v2 v4 v3 v6 (Witness.total v2 rfl) (first (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_freeze_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3))))) (first (rest (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_freeze_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3)))))) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z12 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_freeze_3_4 v6 v7 v5 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    have z3 : FreeList [v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] := projected (k:="spec_call_object_freeze_3") (xs:=[v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val]) r621 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_some_1 v3).val] := @expose_dret_2 v1 (@F.full_descriptor_some_1 v3) (first (rest (rest (rest (inputs "spec_call_object_freeze_3" [v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3))))) z3.2.2.2.1
    have z5 : FreeList [v3.val] := @expose_full_descriptor_some_1 v3 (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (rest (inputs "spec_call_object_freeze_3" [v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))))) z4.2.1
    have z6 : Free v4.val := freezeFieldsFree v3 v4 (first (inputs "full_descriptor_some" [v3.val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (rest (inputs "spec_call_object_freeze_3" [v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))))))) g1 z5.1
    have z7 : Free (@F.full_descriptor_some_1 v4).val := @make_full_descriptor_some_1 v4 z6
    have z8 : Free (@F.spec_call_object_freeze_4_4 v6 v7 v5 (@F.full_descriptor_some_1 v4)).val := assembled (k:="spec_call_object_freeze_4") (xs:=[v6.val,v7.val,v5.val,(@F.full_descriptor_some_1 v4).val]) r622 ⟨z3.1, z3.2.1, z3.2.2.1, z7, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_object_freeze_4_4 v6 v7 v5 v4) v8) := ⟨⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (rest (inputs "spec_call_object_freeze_3" [v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3))))))), i2, (@total_spec_call_object_freeze_4_4 v6 v7 v5 (@F.full_descriptor_some_1 v4) (Witness.total v6 rfl) (first (rest (inputs "spec_call_object_freeze_3" [v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3))) (first (rest (rest (inputs "spec_call_object_freeze_3" [v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))) (@total_full_descriptor_some_1 v4 (freezeFields v3 v4 (first (inputs "full_descriptor_some" [v3.val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (rest (inputs "spec_call_object_freeze_3" [v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))))))) g1)).2).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d2 : v8.val.ok = true := (firstChild prior h2).1
    have z11 : Free v8.val := (firstChild prior h2).2
    exact ⟨⟨d2, z11⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_freeze_4_4 v5 v6 v4 (@F.full_descriptor_some_1 v2)).val.ok = true := entry.2.2
    have z3 : FreeList [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] := projected (k:="spec_call_object_freeze_4") (xs:=[v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val]) r622 i3 before.2.2
    have z4 : FreeList [v2.val] := @expose_full_descriptor_some_1 v2 (first (rest (rest (rest (inputs "spec_call_object_freeze_4" [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] i3))))) z3.2.2.2.1
    have z5 : Free (@F.attributes_with_configurable_2 v2 (@F.false_0)).val := @make_attributes_with_configurable_2 v2 (@F.false_0) (by obtain ⟨w_0_0, w_0_1⟩ := shapeAttr v2 (Stored.attrFits v2 (first (inputs "full_descriptor_some" [v2.val] (first (rest (rest (rest (inputs "spec_call_object_freeze_4" [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] i3)))))))); exact (@total_attributes_with_configurable_2 v2 (@F.false_0) (first (inputs "full_descriptor_some" [v2.val] (first (rest (rest (rest (inputs "spec_call_object_freeze_4" [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] i3))))))) (@total_false_0).2 w_0_0 w_0_1).2) z4.1
    have z6 : Free (choose (holds (F.attributes_configurable_1 v2)) (F.attributes_with_configurable_2 v2 (F.false_0)) v2).val := eitherFree (holds (F.attributes_configurable_1 v2)) (@F.attributes_with_configurable_2 v2 (@F.false_0)) v2 z5 z4.1
    have z7 : Free v3.val := moved g1 z6
    have z8 : Free (@F.descriptor_of_attributes_1 v3).val := @make_descriptor_of_attributes_1 v3 (SiteModel.Rep.clean (description v3 (Stored.attrFits v3 (transfer g1 (alternatives (holds (F.attributes_configurable_1 v2)) (@F.attributes_with_configurable_2 v2 (@F.false_0)) v2 (by obtain ⟨w_0_0, w_0_1⟩ := shapeAttr v2 (Stored.attrFits v2 (first (inputs "full_descriptor_some" [v2.val] (first (rest (rest (rest (inputs "spec_call_object_freeze_4" [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] i3)))))))); exact (@total_attributes_with_configurable_2 v2 (@F.false_0) (first (inputs "full_descriptor_some" [v2.val] (first (rest (rest (rest (inputs "spec_call_object_freeze_4" [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] i3))))))) (@total_false_0).2 w_0_0 w_0_1).2) (first (inputs "full_descriptor_some" [v2.val] (first (rest (rest (rest (inputs "spec_call_object_freeze_4" [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] i3)))))))))))) z7
    have z9 : Free (@F.throw_true_0).val := bounded_bool (@F.throw_true_0) (@total_throw_true_0).2
    have z10 : Free (@F.spec_object_define_own_prop_4 v5 v6 (@F.descriptor_of_attributes_1 v3) (@F.throw_true_0)).val := assembled (k:="spec_object_define_own_prop") (xs:=[v5.val,v6.val,(@F.descriptor_of_attributes_1 v3).val,(@F.throw_true_0).val]) r788 ⟨z3.1, z3.2.1, z8, z9, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_4 v5 v6 (F.descriptor_of_attributes_1 v3) (F.throw_true_0)) v7) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_4 v5 v6 (@F.descriptor_of_attributes_1 v3) (@F.throw_true_0) (Witness.total v5 rfl) (first (rest (inputs "spec_call_object_freeze_4" [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] i3))) (SiteModel.Rep.clean (description v3 (Stored.attrFits v3 (transfer g1 (alternatives (holds (F.attributes_configurable_1 v2)) (@F.attributes_with_configurable_2 v2 (@F.false_0)) v2 (by obtain ⟨w_0_0, w_0_1⟩ := shapeAttr v2 (Stored.attrFits v2 (first (inputs "full_descriptor_some" [v2.val] (first (rest (rest (rest (inputs "spec_call_object_freeze_4" [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] i3)))))))); exact (@total_attributes_with_configurable_2 v2 (@F.false_0) (first (inputs "full_descriptor_some" [v2.val] (first (rest (rest (rest (inputs "spec_call_object_freeze_4" [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] i3))))))) (@total_false_0).2 w_0_0 w_0_1).2) (first (inputs "full_descriptor_some" [v2.val] (first (rest (rest (rest (inputs "spec_call_object_freeze_4" [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] i3)))))))))))) (@total_throw_true_0).2).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z13 : Free v7.val := (firstChild prior h2).2
    have z14 : Free (@F.spec_call_object_freeze_5_3 v5 v4 v7).val := assembled (k:="spec_call_object_freeze_5") (xs:=[v5.val,v4.val,v7.val]) r623 ⟨z3.1, z3.2.2.1, z13, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_call_object_freeze_5_3 v5 v4 v7) v8) := ⟨⟨i1, i2, (@total_spec_call_object_freeze_5_3 v5 v4 v7 (Witness.total v5 rfl) (first (rest (rest (inputs "spec_call_object_freeze_4" [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] i3)))) d2).2⟩, ⟨before.1, before.2.1, z14⟩⟩
    have d3 : v8.val.ok = true := (later prior h3).1
    have z17 : Free v8.val := (later prior h3).2
    exact ⟨⟨d3, z17⟩, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_freeze_5_3 v4 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] := projected (k:="spec_call_object_freeze_5") (xs:=[v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val]) r623 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) (first (rest (rest (inputs "spec_call_object_freeze_5" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] i3)))) z3.2.2.1
    have z8 : Free (@F.spec_call_object_freeze_2_2 v4 v3).val := assembled (k:="spec_call_object_freeze_2") (xs:=[v4.val,v3.val]) r620 ⟨z3.1, z3.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_call_object_freeze_2_2 v4 v3) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] (first (rest (rest (inputs "spec_call_object_freeze_5" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] i3)))))), i2, (@total_spec_call_object_freeze_2_2 v4 v3 (Witness.total v4 rfl) (first (rest (inputs "spec_call_object_freeze_5" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] i3)))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z11 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun v0 v1 _v2 v3 g1 _entry before _prior => by
    have z3 : FreeList [v3.val,(@F.nil_0 .t_string).val] := projected (k:="spec_call_object_freeze_2") (xs:=[v3.val,(@F.nil_0 .t_string).val]) r620 (@total_spec_call_object_freeze_2_2 v3 (@F.nil_0 .t_string) (Witness.total v3 rfl) (@total_nil_0 .t_string).2).2 before.2.2
    have z4 : Free v1.val := changedSlot (@F.false_0) v0 v3 v1 g1 before.1
    have z5 : Free (@F.value_object_1 v3).val := @make_value_object_1 v3 z3.1
    have z6 : Free (@F.resvalue_value_1 (@F.value_object_1 v3)).val := @make_resvalue_value_1 (@F.value_object_1 v3) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) z6
    have z8 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) z4 z7
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (rest (rest (rest (inputs "object_heap_set_extensible" [(@F.false_0).val,v0.val,v3.val,v1.val] (positive g1)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_prevent_extensions_0) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_object_prevent_extensions_0).val,v4.val,v5.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_object_prevent_extensions_0).val,v4.val,v5.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g1 z3.2.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.spec_call_object_prevent_extensions_1_1 v2).val := assembled (k:="spec_call_object_prevent_extensions_1") (xs:=[v2.val]) r637 ⟨z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_prevent_extensions_1_1 v2) v3) := ⟨⟨i1, i2, (@total_spec_call_object_prevent_extensions_1_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z9 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 _v2 v3 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z8 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 _v2 v3 v4 v5 g1 g2 g3 _entry before _prior => by
    have z3 : FreeList [(@F.value_object_1 v5).val] := projected (k:="spec_call_object_prevent_extensions_1") (xs:=[(@F.value_object_1 v5).val]) r637 (@total_spec_call_object_prevent_extensions_1_1 (@F.value_object_1 v5) (@total_value_object_1 v5 (Witness.total v5 rfl)).2).2 before.2.2
    have z4 : Free v5.val := bounded_object_loc v5 (Witness.total v5 rfl)
    have z5 : Free v3.val := objectBound v0 v5 v3 g1 before.1
    have z6 : Free (@F.object_with_extension_2 v3 (@F.false_0)).val := @make_object_with_extension_2 v3 (@F.false_0) z5
    have z7 : Free v4.val := moved g2 z6
    have z8 : Free (@F.object_write_3 v0 v5 v4).val := @make_object_write_3 v0 v5 v4 before.1 z4 z7
    have z9 : Free v1.val := moved g3 z8
    have z10 : Free (@F.resvalue_value_1 (@F.value_object_1 v5)).val := @make_resvalue_value_1 (@F.value_object_1 v5) z3.1
    have z11 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)) z10
    have z12 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) z9 z11
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) (transfer g3 (by exact (@total_object_write_3 v0 v5 v4 (first (inputs "object_binds" [v0.val,v5.val,v3.val] (positive g1))) (Witness.total v5 rfl) (transfer g2 (by exact (@total_object_with_extension_2 v3 (@F.false_0) (first (rest (rest (inputs "object_binds" [v0.val,v5.val,v3.val] (positive g1))))) (@total_false_0).2 (shapeObj v3 (Stored.objectFits v3 (first (rest (rest (inputs "object_binds" [v0.val,v5.val,v3.val] (positive g1)))))))).2)) (by rw [widthState v0 (Stored.stateFits v0 (first (inputs "object_binds" [v0.val,v5.val,v3.val] (positive g1))))]; decide)).2)) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)) (@total_resvalue_value_1 (@F.value_object_1 v5) (@total_value_object_1 v5 (Witness.total v5 rfl)).2).2).2).2, z12⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_is_sealed_0) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_object_is_sealed_0).val,v4.val,v5.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_object_is_sealed_0).val,v4.val,v5.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g1 z3.2.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.spec_call_object_is_sealed_1_1 v2).val := assembled (k:="spec_call_object_is_sealed_1") (xs:=[v2.val]) r633 ⟨z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_is_sealed_1_1 v2) v3) := ⟨⟨i1, i2, (@total_spec_call_object_is_sealed_1_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z9 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 _v2 v3 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z8 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free v2.val := bounded_object_loc v2 (Witness.total v2 rfl)
    have z5 : Free v3.val := bounded_strings v3 (first (rest (rest (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1)))))
    have z6 : Free (@F.spec_call_object_is_sealed_2_2 v2 v3).val := assembled (k:="spec_call_object_is_sealed_2") (xs:=[v2.val,v3.val]) r634 ⟨z4, z5, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_is_sealed_2_2 v2 v3) v4) := ⟨⟨(first (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1))), i2, (@total_spec_call_object_is_sealed_2_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1)))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z9 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_is_sealed_2_2 v2 (@F.sym47 .t_string v4 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.sym47 .t_string v4 v3).val] := projected (k:="spec_call_object_is_sealed_2") (xs:=[v2.val,(@F.sym47 .t_string v4 v3).val]) r634 i3 before.2.2
    have z4 : FreeList [v4.val,v3.val] := @expose_sym47 .t_string v4 v3 rfl (first (rest (inputs "spec_call_object_is_sealed_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3))) z3.2.1
    have z5 : Free (@F.spec_object_get_own_prop_2 v2 v4).val := assembled (k:="spec_object_get_own_prop") (xs:=[v2.val,v4.val]) r832 ⟨z3.1, z4.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := ⟨⟨i1, i2, (@total_spec_object_get_own_prop_2 v2 v4 (Witness.total v2 rfl) (first (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_is_sealed_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_call_object_is_sealed_3_3 v2 v3 v6).val := assembled (k:="spec_call_object_is_sealed_3") (xs:=[v2.val,v3.val,v6.val]) r635 ⟨z3.1, z4.2.1, z8, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_is_sealed_3_3 v2 v3 v6) v5) := ⟨⟨i1, i2, (@total_spec_call_object_is_sealed_3_3 v2 v3 v6 (Witness.total v2 rfl) (first (rest (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_is_sealed_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3)))))) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z12 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 entry before _prior => by
    have i3 : (@F.spec_call_object_is_sealed_3_3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    have z3 : FreeList [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] := projected (k:="spec_call_object_is_sealed_3") (xs:=[v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val]) r635 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_some_1 v3).val] := @expose_dret_2 v1 (@F.full_descriptor_some_1 v3) (first (rest (rest (inputs "spec_call_object_is_sealed_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))) z3.2.2.1
    have z8 : Free (@F.prim_bool_1 (@F.false_0)).val := bounded_prim (@F.prim_bool_1 (@F.false_0)) (SiteModel.Rep.clean (primBool (@F.false_0) (noRep)))
    have z9 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.false_0)) z8
    have z10 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) z9
    have z11 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) z10
    have z12 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) z4.1 z11
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (inputs "spec_call_object_is_sealed_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, z12⟩, noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_is_sealed_3_3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    have z3 : FreeList [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] := projected (k:="spec_call_object_is_sealed_3") (xs:=[v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val]) r635 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_some_1 v3).val] := @expose_dret_2 v1 (@F.full_descriptor_some_1 v3) (first (rest (rest (inputs "spec_call_object_is_sealed_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))) z3.2.2.1
    have z8 : Free (@F.spec_call_object_is_sealed_2_2 v5 v4).val := assembled (k:="spec_call_object_is_sealed_2") (xs:=[v5.val,v4.val]) r634 ⟨z3.1, z3.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_object_is_sealed_2_2 v5 v4) v6) := ⟨⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (inputs "spec_call_object_is_sealed_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))), i2, (@total_spec_call_object_is_sealed_2_2 v5 v4 (Witness.total v5 rfl) (first (rest (inputs "spec_call_object_is_sealed_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z11 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z11⟩, oneMore h2⟩)
  (fun v0 _v1 v2 v3 g1 _entry before _prior => by
    have z4 : Free (@F.prim_bool_1 (@F.negb_1 v3)).val := bounded_prim (@F.prim_bool_1 (@F.negb_1 v3)) (@total_prim_bool_1 (@F.negb_1 v3) (@total_negb_1 v3 (first (rest (rest (inputs "object_extensible" [v0.val,v2.val,v3.val] (positive g1)))))).2).2
    have z5 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)) z4
    have z6 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)))) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))))) before.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))))) (first (inputs "object_extensible" [v0.val,v2.val,v3.val] (positive g1))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))) (@total_value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)) (@total_prim_bool_1 (@F.negb_1 v3) (@total_negb_1 v3 (first (rest (rest (inputs "object_extensible" [v0.val,v2.val,v3.val] (positive g1)))))).2).2).2).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_is_frozen_0) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_object_is_frozen_0).val,v4.val,v5.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_object_is_frozen_0).val,v4.val,v5.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g1 z3.2.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.spec_call_object_is_frozen_1_1 v2).val := assembled (k:="spec_call_object_is_frozen_1") (xs:=[v2.val]) r628 ⟨z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_is_frozen_1_1 v2) v3) := ⟨⟨i1, i2, (@total_spec_call_object_is_frozen_1_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z9 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 _v2 v3 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z8 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free v2.val := bounded_object_loc v2 (Witness.total v2 rfl)
    have z5 : Free v3.val := bounded_strings v3 (first (rest (rest (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1)))))
    have z6 : Free (@F.spec_call_object_is_frozen_2_2 v2 v3).val := assembled (k:="spec_call_object_is_frozen_2") (xs:=[v2.val,v3.val]) r629 ⟨z4, z5, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_is_frozen_2_2 v2 v3) v4) := ⟨⟨(first (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1))), i2, (@total_spec_call_object_is_frozen_2_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1)))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z9 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_is_frozen_2_2 v2 (@F.sym47 .t_string v4 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.sym47 .t_string v4 v3).val] := projected (k:="spec_call_object_is_frozen_2") (xs:=[v2.val,(@F.sym47 .t_string v4 v3).val]) r629 i3 before.2.2
    have z4 : FreeList [v4.val,v3.val] := @expose_sym47 .t_string v4 v3 rfl (first (rest (inputs "spec_call_object_is_frozen_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3))) z3.2.1
    have z5 : Free (@F.spec_object_get_own_prop_2 v2 v4).val := assembled (k:="spec_object_get_own_prop") (xs:=[v2.val,v4.val]) r832 ⟨z3.1, z4.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := ⟨⟨i1, i2, (@total_spec_object_get_own_prop_2 v2 v4 (Witness.total v2 rfl) (first (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_is_frozen_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_call_object_is_frozen_3_3 v2 v3 v6).val := assembled (k:="spec_call_object_is_frozen_3") (xs:=[v2.val,v3.val,v6.val]) r630 ⟨z3.1, z4.2.1, z8, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_is_frozen_3_3 v2 v3 v6) v5) := ⟨⟨i1, i2, (@total_spec_call_object_is_frozen_3_3 v2 v3 v6 (Witness.total v2 rfl) (first (rest (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_is_frozen_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3)))))) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z12 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  step

theorem transferFamily27 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family27 cfg g xs) : Transfer g xs :=
  Execution.Family27.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_is_frozen_3_3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    have z3 : FreeList [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] := projected (k:="spec_call_object_is_frozen_3") (xs:=[v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val]) r630 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_some_1 v3).val] := @expose_dret_2 v1 (@F.full_descriptor_some_1 v3) (first (rest (rest (inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))) z3.2.2.1
    have z6 : Free (@F.spec_call_object_is_frozen_4_3 v5 v4 (@F.full_descriptor_some_1 v3)).val := assembled (k:="spec_call_object_is_frozen_4") (xs:=[v5.val,v4.val,(@F.full_descriptor_some_1 v3).val]) r631 ⟨z3.1, z3.2.1, z4.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_object_is_frozen_4_3 v5 v4 v3) v6) := ⟨⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))), i2, (@total_spec_call_object_is_frozen_4_3 v5 v4 (@F.full_descriptor_some_1 v3) (Witness.total v5 rfl) (first (rest (inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3))) (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z9 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_is_frozen_3_3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    have z3 : FreeList [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] := projected (k:="spec_call_object_is_frozen_3") (xs:=[v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val]) r630 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_some_1 v3).val] := @expose_dret_2 v1 (@F.full_descriptor_some_1 v3) (first (rest (rest (inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))) z3.2.2.1
    have z6 : Free (@F.spec_call_object_is_frozen_5_3 v5 v4 (@F.full_descriptor_some_1 v3)).val := assembled (k:="spec_call_object_is_frozen_5") (xs:=[v5.val,v4.val,(@F.full_descriptor_some_1 v3).val]) r632 ⟨z3.1, z3.2.1, z4.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_object_is_frozen_5_3 v5 v4 v3) v6) := ⟨⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))), i2, (@total_spec_call_object_is_frozen_5_3 v5 v4 (@F.full_descriptor_some_1 v3) (Witness.total v5 rfl) (first (rest (inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3))) (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z9 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 _v4 _g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z7 : Free (@F.prim_bool_1 (@F.false_0)).val := bounded_prim (@F.prim_bool_1 (@F.false_0)) (SiteModel.Rep.clean (primBool (@F.false_0) (noRep)))
    have z8 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.false_0)) z7
    have z9 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) z8
    have z10 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) z9
    have z11 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) before.1 z10
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, z11⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_is_frozen_4_3 v4 v3 (@F.full_descriptor_some_1 v2)).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v3.val,(@F.full_descriptor_some_1 v2).val] := projected (k:="spec_call_object_is_frozen_4") (xs:=[v4.val,v3.val,(@F.full_descriptor_some_1 v2).val]) r631 i3 before.2.2
    have z7 : Free (@F.spec_call_object_is_frozen_5_3 v4 v3 (@F.full_descriptor_some_1 v2)).val := assembled (k:="spec_call_object_is_frozen_5") (xs:=[v4.val,v3.val,(@F.full_descriptor_some_1 v2).val]) r632 ⟨z3.1, z3.2.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_is_frozen_5_3 v4 v3 v2) v5) := ⟨⟨i1, i2, (@total_spec_call_object_is_frozen_5_3 v4 v3 (@F.full_descriptor_some_1 v2) (Witness.total v4 rfl) (first (rest (inputs "spec_call_object_is_frozen_4" [v4.val,v3.val,(@F.full_descriptor_some_1 v2).val] i3))) (first (rest (rest (inputs "spec_call_object_is_frozen_4" [v4.val,v3.val,(@F.full_descriptor_some_1 v2).val] i3))))).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z10 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 _v4 _g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z7 : Free (@F.prim_bool_1 (@F.false_0)).val := bounded_prim (@F.prim_bool_1 (@F.false_0)) (SiteModel.Rep.clean (primBool (@F.false_0) (noRep)))
    have z8 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.false_0)) z7
    have z9 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) z8
    have z10 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) z9
    have z11 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) before.1 z10
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, z11⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_is_frozen_5_3 v4 v3 (@F.full_descriptor_some_1 v2)).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v3.val,(@F.full_descriptor_some_1 v2).val] := projected (k:="spec_call_object_is_frozen_5") (xs:=[v4.val,v3.val,(@F.full_descriptor_some_1 v2).val]) r632 i3 before.2.2
    have z7 : Free (@F.spec_call_object_is_frozen_2_2 v4 v3).val := assembled (k:="spec_call_object_is_frozen_2") (xs:=[v4.val,v3.val]) r629 ⟨z3.1, z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_is_frozen_2_2 v4 v3) v5) := ⟨⟨i1, i2, (@total_spec_call_object_is_frozen_2_2 v4 v3 (Witness.total v4 rfl) (first (rest (inputs "spec_call_object_is_frozen_5" [v4.val,v3.val,(@F.full_descriptor_some_1 v2).val] i3)))).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z10 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  (fun v0 _v1 v2 v3 g1 _entry before _prior => by
    have z4 : Free (@F.prim_bool_1 (@F.negb_1 v3)).val := bounded_prim (@F.prim_bool_1 (@F.negb_1 v3)) (@total_prim_bool_1 (@F.negb_1 v3) (@total_negb_1 v3 (first (rest (rest (inputs "object_extensible" [v0.val,v2.val,v3.val] (positive g1)))))).2).2
    have z5 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)) z4
    have z6 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)))) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))))) before.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))))) (first (inputs "object_extensible" [v0.val,v2.val,v3.val] (positive g1))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))) (@total_value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)) (@total_prim_bool_1 (@F.negb_1 v3) (@total_negb_1 v3 (first (rest (rest (inputs "object_extensible" [v0.val,v2.val,v3.val] (positive g1)))))).2).2).2).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_is_extensible_0) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_object_is_extensible_0).val,v4.val,v5.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_object_is_extensible_0).val,v4.val,v5.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g1 z3.2.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.spec_call_object_is_extensible_1_1 v2).val := assembled (k:="spec_call_object_is_extensible_1") (xs:=[v2.val]) r627 ⟨z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_is_extensible_1_1 v2) v3) := ⟨⟨i1, i2, (@total_spec_call_object_is_extensible_1_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z9 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 _v2 v3 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z8 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 _v1 v2 v3 g1 _entry before _prior => by
    have z4 : Free (@F.prim_bool_1 v3).val := bounded_prim (@F.prim_bool_1 v3) (@total_prim_bool_1 v3 (first (rest (rest (inputs "object_extensible" [v0.val,v2.val,v3.val] (positive g1)))))).2
    have z5 : Free (@F.value_prim_1 (@F.prim_bool_1 v3)).val := @make_value_prim_1 (@F.prim_bool_1 v3) z4
    have z6 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) before.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) (first (inputs "object_extensible" [v0.val,v2.val,v3.val] (positive g1))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)) (@total_value_prim_1 (@F.prim_bool_1 v3) (@total_prim_bool_1 v3 (first (rest (rest (inputs "object_extensible" [v0.val,v2.val,v3.val] (positive g1)))))).2).2).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_to_string_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_object_proto_to_string_0).val,v2.val,v3.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_object_proto_to_string_0).val,v2.val,v3.val]) r655 i3 before.2.2
    have z4 : Free (@F.spec_call_object_proto_to_string_1_1 v2).val := assembled (k:="spec_call_object_proto_to_string_1") (xs:=[v2.val]) r649 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_call_object_proto_to_string_1_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_call_object_proto_to_string_1_1 v2 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_to_string_0).val,v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 _v1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z5 : Free (@F.prim_string_1 (@F.sym37 (@F.lit16))).val := bounded_prim (@F.prim_string_1 (@F.sym37 (@F.lit16))) (@total_prim_string_1 (@F.sym37 (@F.lit16)) (@total_sym37 (@F.lit16) (@total_lit16).2).2).2
    have z6 : Free (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16)))).val := @make_value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16))) z5
    have z7 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16))))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16)))) z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16)))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16))))) z7
    have z9 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16))))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16)))))) before.1 z8
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16)))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16))))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16)))) (@total_value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16))) (@total_prim_string_1 (@F.sym37 (@F.lit16)) (@total_sym37 (@F.lit16) (@total_lit16).2).2).2).2).2).2).2, z9⟩, noMore⟩)
  (fun v0 _v1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z5 : Free (@F.prim_string_1 (@F.sym37 (@F.lit15))).val := bounded_prim (@F.prim_string_1 (@F.sym37 (@F.lit15))) (@total_prim_string_1 (@F.sym37 (@F.lit15)) (@total_sym37 (@F.lit15) (@total_lit15).2).2).2
    have z6 : Free (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15)))).val := @make_value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15))) z5
    have z7 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15))))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15)))) z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15)))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15))))) z7
    have z9 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15))))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15)))))) before.1 z8
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15)))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15))))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15)))) (@total_value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15))) (@total_prim_string_1 (@F.sym37 (@F.lit15)) (@total_sym37 (@F.lit15) (@total_lit15).2).2).2).2).2).2).2, z9⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_proto_to_string_1_1 v2).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val] := projected (k:="spec_call_object_proto_to_string_1") (xs:=[v2.val]) r649 i3 before.2.2
    have z4 : Free (@F.spec_to_object_1 v2).val := assembled (k:="spec_to_object") (xs:=[v2.val]) r894 ⟨z3.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_to_object_1 v2 (first (inputs "spec_call_object_proto_to_string_1" [v2.val] i3))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z7 : Free v4.val := (firstChild prior h2).2
    have z8 : Free (@F.spec_call_object_proto_to_string_2_1 v4).val := assembled (k:="spec_call_object_proto_to_string_2") (xs:=[v4.val]) r650 ⟨z7, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_call_object_proto_to_string_2_1 v4) v3) := ⟨⟨i1, i2, (@total_spec_call_object_proto_to_string_2_1 v4 d2).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d3 : v3.val.ok = true := (later prior h3).1
    have z11 : Free v3.val := (later prior h3).2
    exact ⟨⟨d3, z11⟩, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 v3 v4 v5 g1 g2 entry before _prior => by
    have i3 : (@F.spec_call_object_proto_to_string_2_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] := projected (k:="spec_call_object_proto_to_string_2") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val]) r650 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "spec_call_object_proto_to_string_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)) z3.1
    have z9 : Free (@F.prim_string_1 v4).val := bounded_prim (@F.prim_string_1 v4) (SiteModel.Rep.clean (primText v4 (transferRep g2 (joinRep (@F.lit14) (@F.alt3 v5 (@F.lit17)) (literalRep r14 (@total_lit14).2) (joinRep v5 (@F.lit17) (Stored.stringFits v5 (first (rest (rest (inputs "object_class" [v1.val,v3.val,v5.val] (positive g1)))))) (literalRep r17 (@total_lit17).2))))))
    have z10 : Free (@F.value_prim_1 (@F.prim_string_1 v4)).val := @make_value_prim_1 (@F.prim_string_1 v4) z9
    have z11 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) z10
    have z12 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) z11
    have z13 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) z4.1 z12
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (first (inputs "object_class" [v1.val,v3.val,v5.val] (positive g1))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (SiteModel.Rep.clean (primValue (@F.prim_string_1 v4) (primText v4 (transferRep g2 (joinRep (@F.lit14) (@F.alt3 v5 (@F.lit17)) (literalRep r14 (@total_lit14).2) (joinRep v5 (@F.lit17) (Stored.stringFits v5 (first (rest (rest (inputs "object_class" [v1.val,v3.val,v5.val] (positive g1)))))) (literalRep r17 (@total_lit17).2)))))))).2).2).2, z13⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_value_of_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_object_proto_value_of_0).val,v2.val,v3.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_object_proto_value_of_0).val,v2.val,v3.val]) r655 i3 before.2.2
    have z4 : Free (@F.spec_to_object_1 v2).val := assembled (k:="spec_to_object") (xs:=[v2.val]) r894 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_to_object_1 v2 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_value_of_0).val,v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_has_own_prop_0) v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_object_proto_has_own_prop_0).val,v3.val,v4.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_object_proto_has_own_prop_0).val,v3.val,v4.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g1 z3.2.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v4.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.spec_to_string_1 v2).val := assembled (k:="spec_to_string") (xs:=[v2.val]) r898 ⟨z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_to_string_1 v2) v6) := ⟨⟨i1, i2, (@total_spec_to_string_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v4.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z9 : Free v6.val := (firstChild prior h2).2
    have z10 : Free (@F.spec_call_object_proto_has_own_prop_1_2 v6 v3).val := assembled (k:="spec_call_object_proto_has_own_prop_1") (xs:=[v6.val,v3.val]) r638 ⟨z9, z3.2.1, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_call_object_proto_has_own_prop_1_2 v6 v3) v5) := ⟨⟨i1, i2, (@total_spec_call_object_proto_has_own_prop_1_2 v6 v3 d2 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_has_own_prop_0).val,v3.val,v4.val] i3)))).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d3 : v5.val.ok = true := (later prior h3).1
    have z13 : Free v5.val := (later prior h3).2
    exact ⟨⟨d3, z13⟩, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_proto_has_own_prop_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val] := projected (k:="spec_call_object_proto_has_own_prop_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val]) r638 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (first (inputs "spec_call_object_proto_has_own_prop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val] i3)) z3.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_object_proto_has_own_prop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val] i3))))) z4.2.1
    have z6 : FreeList [(@F.value_prim_1 (@F.prim_string_1 v4)).val] := @expose_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_object_proto_has_own_prop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val] i3))))))) z5.1
    have z7 : FreeList [(@F.prim_string_1 v4).val] := @expose_value_prim_1 (@F.prim_string_1 v4) (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_object_proto_has_own_prop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val] i3))))))))) z6.1
    have z8 : FreeList [v4.val] := @expose_prim_string_1 v4 (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_object_proto_has_own_prop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val] i3))))))))))) z7.1
    have z9 : Free (@F.spec_to_object_1 v3).val := assembled (k:="spec_to_object") (xs:=[v3.val]) r894 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_to_object_1 v3) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_object_proto_has_own_prop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val] i3)))), i2, (@total_spec_to_object_1 v3 (first (rest (inputs "spec_call_object_proto_has_own_prop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val] i3)))).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z12 : Free v6.val := (firstChild prior h1).2
    have z13 : Free (@F.spec_call_object_proto_has_own_prop_2_2 v6 v4).val := assembled (k:="spec_call_object_proto_has_own_prop_2") (xs:=[v6.val,v4.val]) r639 ⟨z12, z8.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_object_proto_has_own_prop_2_2 v6 v4) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_object_proto_has_own_prop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val] i3)))), i2, (@total_spec_call_object_proto_has_own_prop_2_2 v6 v4 d1 (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_object_proto_has_own_prop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val] i3)))))))))))))).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z16 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z16⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_proto_has_own_prop_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] := projected (k:="spec_call_object_proto_has_own_prop_2") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val]) r639 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "spec_call_object_proto_has_own_prop_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)) z3.1
    have z7 : Free v3.val := bounded_object_loc v3 (Witness.total v3 rfl)
    have z8 : Free (@F.spec_object_get_own_prop_2 v3 v4).val := assembled (k:="spec_object_get_own_prop") (xs:=[v3.val,v4.val]) r832 ⟨z7, z3.2.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_object_get_own_prop_2 v3 v4) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_object_proto_has_own_prop_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))), i2, (@total_spec_object_get_own_prop_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "spec_call_object_proto_has_own_prop_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z11 : Free v6.val := (firstChild prior h1).2
    have z12 : Free (@F.spec_call_object_proto_has_own_prop_3_1 v6).val := assembled (k:="spec_call_object_proto_has_own_prop_3") (xs:=[v6.val]) r640 ⟨z11, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_object_proto_has_own_prop_3_1 v6) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_object_proto_has_own_prop_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))), i2, (@total_spec_call_object_proto_has_own_prop_3_1 v6 d1).2⟩, ⟨z4.1, before.2.1, z12⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z15 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z15⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 entry before _prior => by
    have i3 : (@F.spec_call_object_proto_has_own_prop_3_1 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] := projected (k:="spec_call_object_proto_has_own_prop_3") (xs:=[(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val]) r640 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_undef_0).val] := @expose_ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0) (first (inputs "spec_call_object_proto_has_own_prop_3" [(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)) z3.1
    have z5 : Free (@F.prim_bool_1 (@F.false_0)).val := bounded_prim (@F.prim_bool_1 (@F.false_0)) (SiteModel.Rep.clean (primBool (@F.false_0) (noRep)))
    have z6 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.false_0)) z5
    have z7 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) z7
    have z9 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) z4.1 z8
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (first (inputs "ret" [v1.val,(@F.full_descriptor_undef_0).val] (first (inputs "spec_call_object_proto_has_own_prop_3" [(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, z9⟩, noMore⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.spec_call_object_proto_has_own_prop_3_1 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] := projected (k:="spec_call_object_proto_has_own_prop_3") (xs:=[(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val]) r640 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_some_1 v3).val] := @expose_dret_2 v1 (@F.full_descriptor_some_1 v3) (first (inputs "spec_call_object_proto_has_own_prop_3" [(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)) z3.1
    have z6 : Free (@F.prim_bool_1 (@F.true_0)).val := bounded_prim (@F.prim_bool_1 (@F.true_0)) (@total_prim_bool_1 (@F.true_0) (@total_true_0).2).2
    have z7 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.true_0)) z6
    have z8 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) z7
    have z9 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) z8
    have z10 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) z4.1 z9
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (inputs "spec_call_object_proto_has_own_prop_3" [(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, z10⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_is_prototype_of_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_object_proto_is_prototype_of_0).val,v2.val,v3.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_object_proto_is_prototype_of_0).val,v2.val,v3.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val := fromArgs v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)) g1 z3.2.2.1
    have z5 : FreeList [v4.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v4 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.spec_call_object_proto_is_prototype_of_2_1_2 v4 v2).val := assembled (k:="spec_call_object_proto_is_prototype_of_2_1") (xs:=[v4.val,v2.val]) r641 ⟨z5.1, z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_1_2 v4 v2) v5) := ⟨⟨i1, i2, (@total_spec_call_object_proto_is_prototype_of_2_1_2 v4 v2 (first (inputs "::" [v4.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] (positive g1)))))) (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_is_prototype_of_0).val,v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z9 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 _g1 entry before _prior => by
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
    have i3 : (@F.spec_call_object_proto_is_prototype_of_2_1_2 (@F.value_object_1 v2) v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.value_object_1 v2).val,v3.val] := projected (k:="spec_call_object_proto_is_prototype_of_2_1") (xs:=[(@F.value_object_1 v2).val,v3.val]) r641 i3 before.2.2
    have z4 : Free (@F.spec_to_object_1 v3).val := assembled (k:="spec_to_object") (xs:=[v3.val]) r894 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_object_1 v3) v4) := ⟨⟨i1, i2, (@total_spec_to_object_1 v3 (first (rest (inputs "spec_call_object_proto_is_prototype_of_2_1" [(@F.value_object_1 v2).val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    have z8 : Free v2.val := bounded_object_loc v2 (Witness.total v2 rfl)
    have z9 : Free (@F.spec_call_object_proto_is_prototype_of_2_2_2 v4 v2).val := assembled (k:="spec_call_object_proto_is_prototype_of_2_2") (xs:=[v4.val,v2.val]) r642 ⟨z7, z8, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_2_2 v4 v2) v5) := ⟨⟨i1, i2, (@total_spec_call_object_proto_is_prototype_of_2_2_2 v4 v2 d1 (Witness.total v2 rfl)).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z12 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  step

end JsProof.JSCert.Typed.NoSymbols
