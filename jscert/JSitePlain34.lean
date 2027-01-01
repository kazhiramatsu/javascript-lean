import JSitePlainTransfer

namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total Total.Site Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily34 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family34 cfg g xs) : Transfer g xs :=
  Execution.Family34.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_build_error_1_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_build_error_1") (xs:=[v2.val,v3.val]) r541 i3 before.2.2
    have z4 : Free (@F.spec_to_string_1 v3).val := assembled (k:="spec_to_string") (xs:=[v3.val]) r898 ⟨z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_to_string_1 v3) v4) := ⟨⟨i1, i2, (@total_spec_to_string_1 v3 (first (rest (inputs "spec_build_error_1" [v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z7 : Free v4.val := (firstChild prior h2).2
    have z8 : Free (@F.spec_build_error_2_2 v2 v4).val := assembled (k:="spec_build_error_2") (xs:=[v2.val,v4.val]) r542 ⟨z3.1, z7, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_build_error_2_2 v2 v4) v5) := ⟨⟨i1, i2, (@total_spec_build_error_2_2 v2 v4 (Witness.total v2 rfl) d2).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d3 : v5.val.ok = true := (later prior h3).1
    have z11 : Free v5.val := (later prior h3).2
    exact ⟨⟨d3, z11⟩, twoMore h2 h3⟩)
  (fun _v0 v1 v2 _v3 v4 v5 g1 entry before _prior => by
    have i3 : (@F.spec_build_error_2_2 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] := projected (k:="spec_build_error_2") (xs:=[v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val]) r542 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) (first (rest (inputs "spec_build_error_2" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))) z3.2.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (inputs "spec_build_error_2" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))) z4.2.1
    have z6 : FreeList [(@F.value_prim_1 (@F.prim_string_1 v5)).val] := @expose_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)) (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (inputs "spec_build_error_2" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))))) z5.1
    have z9 : Free (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0)).val := @make_attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0) (first (inputs "attributes_data_of" [(@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0)).val] (first (rest (rest (rest (inputs "object_set_property" [v1.val,v4.val,(@F.lit28).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0))).val,v2.val] (positive g1)))))))) z6.1
    have z10 : Free (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0))).val := @make_attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0)) z9
    have z11 : Free v2.val := written v1 v4 (@F.lit28) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0))) v2 g1 z4.1 z10
    have z12 : Free (@F.value_object_1 v4).val := @make_value_object_1 v4 z3.1
    have z13 : Free (@F.resvalue_value_1 (@F.value_object_1 v4)).val := @make_resvalue_value_1 (@F.value_object_1 v4) z12
    have z14 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)) z13
    have z15 : Free (@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val := @make_out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) z11 z14
    exact ⟨⟨(@total_out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) (first (rest (rest (rest (rest (inputs "object_set_property" [v1.val,v4.val,(@F.lit28).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0))).val,v2.val] (positive g1))))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)) (@total_resvalue_value_1 (@F.value_object_1 v4) (@total_value_object_1 v4 (Witness.total v4 rfl)).2).2).2).2, z15⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_error_0) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_error_0).val,v4.val,v5.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_error_0).val,v4.val,v5.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g1 z3.2.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.prealloc_error_proto_0).val := bounded_prealloc (@F.prealloc_error_proto_0) (@total_prealloc_error_proto_0).2
    have z7 : Free (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0))).val := @make_value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0)) z6
    have z8 : Free (@F.spec_build_error_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0))) v2).val := assembled (k:="spec_build_error") (xs:=[(@F.value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0))).val,v2.val]) r540 ⟨z7, z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_error_proto_0) v2) v3) := ⟨⟨i1, i2, (@total_spec_build_error_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0))) v2 (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0)) (@total_prealloc_error_proto_0).2).2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z11 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z11⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_error_0) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_error_0).val,v4.val] := projected (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_error_0).val,v4.val]) r666 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g1 z3.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v4.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.prealloc_error_proto_0).val := bounded_prealloc (@F.prealloc_error_proto_0) (@total_prealloc_error_proto_0).2
    have z7 : Free (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0))).val := @make_value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0)) z6
    have z8 : Free (@F.spec_build_error_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0))) v2).val := assembled (k:="spec_build_error") (xs:=[(@F.value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0))).val,v2.val]) r540 ⟨z7, z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_error_proto_0) v2) v3) := ⟨⟨i1, i2, (@total_spec_build_error_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0))) v2 (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0)) (@total_prealloc_error_proto_0).2).2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v4.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z11 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z11⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_error_proto_to_string_0) v3 v2).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_error_proto_to_string_0).val,v3.val,v2.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_error_proto_to_string_0).val,v3.val,v2.val]) r655 i3 before.2.2
    have z4 : Free (@F.spec_call_error_proto_to_string_1_1 v3).val := assembled (k:="spec_call_error_proto_to_string_1") (xs:=[v3.val]) r592 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_call_error_proto_to_string_1_1 v3) v4) := ⟨⟨i1, i2, (@total_spec_call_error_proto_to_string_1_1 v3 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_error_proto_to_string_0).val,v3.val,v2.val] i3)))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 v1 _v2 v3 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z8 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free v2.val := bounded_object_loc v2 (Witness.total v2 rfl)
    have z5 : Free (@F.lit29).val := bounded_string (@F.lit29) (@total_lit29).2
    have z6 : Free (@F.spec_object_get_2 v2 (@F.lit29)).val := assembled (k:="spec_object_get") (xs:=[v2.val,(@F.lit29).val]) r828 ⟨z4, z5, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit29)) v3) := ⟨⟨i1, i2, (@total_spec_object_get_2 v2 (@F.lit29) (Witness.total v2 rfl) (@total_lit29).2).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z9 : Free v3.val := (firstChild prior h1).2
    have z10 : Free (@F.spec_call_error_proto_to_string_2_2 v2 v3).val := assembled (k:="spec_call_error_proto_to_string_2") (xs:=[v2.val,v3.val]) r593 ⟨z4, z9, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_error_proto_to_string_2_2 v2 v3) v4) := ⟨⟨i1, i2, (@total_spec_call_error_proto_to_string_2_2 v2 v3 (Witness.total v2 rfl) d1).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z13 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_error_proto_to_string_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] := projected (k:="spec_call_error_proto_to_string_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val]) r593 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) (first (rest (inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3))) z3.2.1
    have z8 : Free (@F.prim_string_1 (@F.lit9)).val := bounded_prim (@F.prim_string_1 (@F.lit9)) (@total_prim_string_1 (@F.lit9) (@total_lit9).2).2
    have z9 : Free (@F.value_prim_1 (@F.prim_string_1 (@F.lit9))).val := @make_value_prim_1 (@F.prim_string_1 (@F.lit9)) z8
    have z10 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9))) z9
    have z11 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9)))) z10
    have z12 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9)))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9))))) z4.1 z11
    have z13 : Free (@F.spec_call_error_proto_to_string_3_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9))))))).val := assembled (k:="spec_call_error_proto_to_string_3") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9)))))).val]) r594 ⟨z3.1, z12, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_call_error_proto_to_string_3_2 v3 (F.out_ter_2 v1 (F.lit9))) v4) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val] (first (rest (inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3))))), i2, (@total_spec_call_error_proto_to_string_3_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9)))))) (Witness.total v3 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9))))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val] (first (rest (inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit9)) (@total_prim_string_1 (@F.lit9) (@total_lit9).2).2).2).2).2).2).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z16 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z16⟩, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_error_proto_to_string_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] := projected (k:="spec_call_error_proto_to_string_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val]) r593 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (rest (inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))) z3.2.1
    have z5 : FreeList [(@F.resvalue_value_1 v4).val] := @expose_res_normal_1 (@F.resvalue_value_1 v4) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))) z4.2.1
    have z6 : FreeList [v4.val] := @expose_resvalue_value_1 v4 (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))))) z5.1
    have z7 : Free (@F.spec_to_string_1 v4).val := assembled (k:="spec_to_string") (xs:=[v4.val]) r898 ⟨z6.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_to_string_1 v4) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))), i2, (@total_spec_to_string_1 v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z10 : Free v5.val := (firstChild prior h2).2
    have z11 : Free (@F.spec_call_error_proto_to_string_3_2 v3 v5).val := assembled (k:="spec_call_error_proto_to_string_3") (xs:=[v3.val,v5.val]) r594 ⟨z3.1, z10, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.spec_call_error_proto_to_string_3_2 v3 v5) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))), i2, (@total_spec_call_error_proto_to_string_3_2 v3 v5 (Witness.total v3 rfl) d2).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d3 : v6.val.ok = true := (later prior h3).1
    have z14 : Free v6.val := (later prior h3).2
    exact ⟨⟨d3, z14⟩, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_error_proto_to_string_3_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] := projected (k:="spec_call_error_proto_to_string_3") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val]) r594 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (first (rest (inputs "spec_call_error_proto_to_string_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))) z3.2.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_error_proto_to_string_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))) z4.2.1
    have z6 : FreeList [(@F.value_prim_1 (@F.prim_string_1 v4)).val] := @expose_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_error_proto_to_string_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))) z5.1
    have z7 : FreeList [(@F.prim_string_1 v4).val] := @expose_value_prim_1 (@F.prim_string_1 v4) (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_error_proto_to_string_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))) z6.1
    have z8 : FreeList [v4.val] := @expose_prim_string_1 v4 (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_error_proto_to_string_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))))) z7.1
    have z9 : Free (@F.lit28).val := bounded_string (@F.lit28) (@total_lit28).2
    have z10 : Free (@F.spec_object_get_2 v3 (@F.lit28)).val := assembled (k:="spec_object_get") (xs:=[v3.val,(@F.lit28).val]) r828 ⟨z3.1, z9, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit28)) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_error_proto_to_string_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_object_get_2 v3 (@F.lit28) (Witness.total v3 rfl) (@total_lit28).2).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z13 : Free v5.val := (firstChild prior h1).2
    have z14 : Free (@F.spec_call_error_proto_to_string_4_3 v3 v4 v5).val := assembled (k:="spec_call_error_proto_to_string_4") (xs:=[v3.val,v4.val,v5.val]) r595 ⟨z3.1, z8.1, z13, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_error_proto_to_string_4_3 v3 v4 v5) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_error_proto_to_string_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_call_error_proto_to_string_4_3 v3 v4 v5 (Witness.total v3 rfl) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_error_proto_to_string_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))))))) d1).2⟩, ⟨z4.1, before.2.1, z14⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z17 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z17⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_error_proto_to_string_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] := projected (k:="spec_call_error_proto_to_string_4") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val]) r595 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) (first (rest (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3)))) z3.2.2.1
    have z8 : Free (@F.prim_string_1 (@F.lit1)).val := bounded_prim (@F.prim_string_1 (@F.lit1)) (@total_prim_string_1 (@F.lit1) (@total_lit1).2).2
    have z9 : Free (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))).val := @make_value_prim_1 (@F.prim_string_1 (@F.lit1)) z8
    have z10 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))) z9
    have z11 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))) z10
    have z12 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) z4.1 z11
    have z13 : Free (@F.spec_call_error_proto_to_string_5_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))))).val := assembled (k:="spec_call_error_proto_to_string_5") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))).val]) r596 ⟨z3.1, z3.2.1, z12, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_call_error_proto_to_string_5_3 v3 v4 (F.out_ter_2 v1 (F.lit1))) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3)))))), i2, (@total_spec_call_error_proto_to_string_5_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))) (Witness.total v3 rfl) (first (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit1)) (@total_prim_string_1 (@F.lit1) (@total_lit1).2).2).2).2).2).2).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z16 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z16⟩, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_error_proto_to_string_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] := projected (k:="spec_call_error_proto_to_string_4") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val]) r595 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (first (rest (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))) z3.2.2.1
    have z5 : FreeList [(@F.resvalue_value_1 v5).val] := @expose_res_normal_1 (@F.resvalue_value_1 v5) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))))) z4.2.1
    have z6 : FreeList [v5.val] := @expose_resvalue_value_1 v5 (first (inputs "res_normal" [(@F.resvalue_value_1 v5).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))))))) z5.1
    have z7 : Free (@F.spec_to_string_1 v5).val := assembled (k:="spec_to_string") (xs:=[v5.val]) r898 ⟨z6.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_to_string_1 v5) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))), i2, (@total_spec_to_string_1 v5 (first (inputs "resvalue_value" [v5.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v5).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z10 : Free v6.val := (firstChild prior h2).2
    have z11 : Free (@F.spec_call_error_proto_to_string_5_3 v3 v4 v6).val := assembled (k:="spec_call_error_proto_to_string_5") (xs:=[v3.val,v4.val,v6.val]) r596 ⟨z3.1, z3.2.1, z10, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.spec_call_error_proto_to_string_5_3 v3 v4 v6) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))), i2, (@total_spec_call_error_proto_to_string_5_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))) d2).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d3 : v7.val.ok = true := (later prior h3).1
    have z14 : Free v7.val := (later prior h3).2
    exact ⟨⟨d3, z14⟩, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_error_proto_to_string_5_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] := projected (k:="spec_call_error_proto_to_string_5") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val]) r596 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) (first (rest (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3)))) z3.2.2.1
    have z8 : Free (@F.prim_string_1 (@F.lit1)).val := bounded_prim (@F.prim_string_1 (@F.lit1)) (@total_prim_string_1 (@F.lit1) (@total_lit1).2).2
    have z9 : Free (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))).val := @make_value_prim_1 (@F.prim_string_1 (@F.lit1)) z8
    have z10 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))) z9
    have z11 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))) z10
    have z12 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) z4.1 z11
    have z13 : Free (@F.spec_call_error_proto_to_string_6_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))))).val := assembled (k:="spec_call_error_proto_to_string_6") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))).val]) r597 ⟨z3.1, z3.2.1, z12, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_call_error_proto_to_string_6_3 v3 v4 (F.out_ter_2 v1 (F.lit1))) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3)))))), i2, (@total_spec_call_error_proto_to_string_6_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))) (Witness.total v3 rfl) (first (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit1)) (@total_prim_string_1 (@F.lit1) (@total_lit1).2).2).2).2).2).2).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z16 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z16⟩, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_error_proto_to_string_5_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] := projected (k:="spec_call_error_proto_to_string_5") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val]) r596 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (first (rest (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))) z3.2.2.1
    have z5 : FreeList [(@F.resvalue_value_1 v5).val] := @expose_res_normal_1 (@F.resvalue_value_1 v5) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))))) z4.2.1
    have z6 : FreeList [v5.val] := @expose_resvalue_value_1 v5 (first (inputs "res_normal" [(@F.resvalue_value_1 v5).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))))))) z5.1
    have z7 : Free (@F.spec_to_string_1 v5).val := assembled (k:="spec_to_string") (xs:=[v5.val]) r898 ⟨z6.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_to_string_1 v5) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))), i2, (@total_spec_to_string_1 v5 (first (inputs "resvalue_value" [v5.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v5).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z10 : Free v6.val := (firstChild prior h2).2
    have z11 : Free (@F.spec_call_error_proto_to_string_6_3 v3 v4 v6).val := assembled (k:="spec_call_error_proto_to_string_6") (xs:=[v3.val,v4.val,v6.val]) r597 ⟨z3.1, z3.2.1, z10, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.spec_call_error_proto_to_string_6_3 v3 v4 v6) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))), i2, (@total_spec_call_error_proto_to_string_6_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))) d2).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d3 : v7.val.ok = true := (later prior h3).1
    have z14 : Free v7.val := (later prior h3).2
    exact ⟨⟨d3, z14⟩, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 g1 entry before _prior => by
    have i3 : (@F.spec_call_error_proto_to_string_6_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] := projected (k:="spec_call_error_proto_to_string_6") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val]) r597 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) (first (rest (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))) z3.2.2.1
    have z13 : Free (@F.prim_string_1 v6).val := bounded_prim (@F.prim_string_1 v6) (@total_prim_string_1 v6 (transfer g1 (alternatives (v4 = (F.lit1)) v5 (choose (v5 = (F.lit1)) v4 (F.string_concat_2 (F.string_concat_2 v4 (F.lit4)) v5)) (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))))))))))))) (alternatives (v5 = (F.lit1)) v4 (@F.string_concat_2 (@F.string_concat_2 v4 (@F.lit4)) v5) (first (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))) (by obtain ⟨w_0_0, w_0_1⟩ := shapeString (@F.string_concat_2 v4 (@F.lit4)) (Stored.stringFits (@F.string_concat_2 v4 (@F.lit4)) (by obtain ⟨w_0_0, w_0_1⟩ := shapeString v4 (Stored.stringFits v4 (first (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))); obtain ⟨w_1_0, w_1_1⟩ := shapeString (@F.lit4) (literalRep r4 (@total_lit4).2); exact (@total_string_concat_2 v4 (@F.lit4) (first (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))) (@total_lit4).2 w_0_0 w_0_1 w_1_0 w_1_1).2)); obtain ⟨w_1_0, w_1_1⟩ := shapeString v5 (Stored.stringFits v5 (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))))))))))))); exact (@total_string_concat_2 (@F.string_concat_2 v4 (@F.lit4)) v5 (by obtain ⟨w_0_0, w_0_1⟩ := shapeString v4 (Stored.stringFits v4 (first (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))); obtain ⟨w_1_0, w_1_1⟩ := shapeString (@F.lit4) (literalRep r4 (@total_lit4).2); exact (@total_string_concat_2 v4 (@F.lit4) (first (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))) (@total_lit4).2 w_0_0 w_0_1 w_1_0 w_1_1).2) (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))))))))))))) w_0_0 w_0_1 w_1_0 w_1_1).2))))).2
    have z14 : Free (@F.value_prim_1 (@F.prim_string_1 v6)).val := @make_value_prim_1 (@F.prim_string_1 v6) z13
    have z15 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)) z14
    have z16 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))) z15
    have z17 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))) z4.1 z16
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)) (@total_value_prim_1 (@F.prim_string_1 v6) (@total_prim_string_1 v6 (transfer g1 (alternatives (v4 = (F.lit1)) v5 (choose (v5 = (F.lit1)) v4 (F.string_concat_2 (F.string_concat_2 v4 (F.lit4)) v5)) (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))))))))))))) (alternatives (v5 = (F.lit1)) v4 (@F.string_concat_2 (@F.string_concat_2 v4 (@F.lit4)) v5) (first (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))) (by obtain ⟨w_0_0, w_0_1⟩ := shapeString (@F.string_concat_2 v4 (@F.lit4)) (Stored.stringFits (@F.string_concat_2 v4 (@F.lit4)) (by obtain ⟨w_0_0, w_0_1⟩ := shapeString v4 (Stored.stringFits v4 (first (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))); obtain ⟨w_1_0, w_1_1⟩ := shapeString (@F.lit4) (literalRep r4 (@total_lit4).2); exact (@total_string_concat_2 v4 (@F.lit4) (first (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))) (@total_lit4).2 w_0_0 w_0_1 w_1_0 w_1_1).2)); obtain ⟨w_1_0, w_1_1⟩ := shapeString v5 (Stored.stringFits v5 (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))))))))))))); exact (@total_string_concat_2 (@F.string_concat_2 v4 (@F.lit4)) v5 (by obtain ⟨w_0_0, w_0_1⟩ := shapeString v4 (Stored.stringFits v4 (first (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))); obtain ⟨w_1_0, w_1_1⟩ := shapeString (@F.lit4) (literalRep r4 (@total_lit4).2); exact (@total_string_concat_2 v4 (@F.lit4) (first (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))) (@total_lit4).2 w_0_0 w_0_1 w_1_0 w_1_1).2) (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))))))))))))) w_0_0 w_0_1 w_1_0 w_1_1).2))))).2).2).2).2).2, z17⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_native_error_1 v4) v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_native_error_1 v4).val,v5.val,v6.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_native_error_1 v4).val,v5.val,v6.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v6 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g1 z3.2.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.prealloc_native_error_proto_1 v4).val := bounded_prealloc (@F.prealloc_native_error_proto_1 v4) (Stored.safeErrorProto v4 (Witness.total v4 rfl)).2
    have z7 : Free (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v4))).val := @make_value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v4)) z6
    have z8 : Free (@F.spec_build_error_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v4))) v2).val := assembled (k:="spec_build_error") (xs:=[(@F.value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v4))).val,v2.val]) r540 ⟨z7, z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_native_error_proto_1 v4) v2) v3) := ⟨⟨i1, i2, (@total_spec_build_error_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v4))) v2 (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v4)) (Stored.safeErrorProto v4 (Witness.total v4 rfl)).2).2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z11 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z11⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_native_error_1 v4) v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_native_error_1 v4).val,v5.val] := projected (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_native_error_1 v4).val,v5.val]) r666 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g1 z3.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.prealloc_native_error_proto_1 v4).val := bounded_prealloc (@F.prealloc_native_error_proto_1 v4) (Stored.safeErrorProto v4 (Witness.total v4 rfl)).2
    have z7 : Free (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v4))).val := @make_value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v4)) z6
    have z8 : Free (@F.spec_build_error_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v4))) v2).val := assembled (k:="spec_build_error") (xs:=[(@F.value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v4))).val,v2.val]) r540 ⟨z7, z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_native_error_proto_1 v4) v2) v3) := ⟨⟨i1, i2, (@total_spec_build_error_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v4))) v2 (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v4)) (Stored.safeErrorProto v4 (Witness.total v4 rfl)).2).2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z11 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z11⟩, oneMore h2⟩)
  (fun _v0 _v1 v2 _v3 _v4 g1 _entry _before _prior => by
    exact False.elim (Visible.disabled v2 g1))
  (fun _v0 _v1 v2 _v3 _v4 _v5 g1 _entry _before _prior => by
    exact False.elim (Visible.disabled v2 g1))
  (fun α _v0 _v1 v2 v4 g1 g2 _g3 _entry before _prior => by
    have z3 : Free (@F.out_of_ext_spec_1 α v2).val := @make_out_of_ext_spec_1 α v2 before.2.2
    have z4 : Free (@F.Some_1 .t_out v4).val := moved g1.symm z3
    have z5 : FreeList [v4.val] := projected (k:="Some") (xs:=[v4.val]) r70 (@total_Some_1 .t_out v4 (first (inputs "abort" [v4.val] (positive g2)))).2 z4
    have z6 : Free (abnormal α v4).val := node ⟨z5.1,trivial⟩
    exact ⟨⟨Visible.abort_reply α v2 v4 g1, z6⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_int32_1 v2).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val] := projected (k:="spec_to_int32") (xs:=[v2.val]) r886 i3 before.2.2
    have z4 : Free (@F.spec_to_number_1 v2).val := assembled (k:="spec_to_number") (xs:=[v2.val]) r891 ⟨z3.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_number_1 v2) v3) := ⟨⟨i1, i2, (@total_spec_to_number_1 v2 (first (inputs "spec_to_int32" [v2.val] i3))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z7 : Free v3.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_to_int32_1_1 v3).val := assembled (k:="spec_to_int32_1") (xs:=[v3.val]) r887 ⟨z7, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_to_int32_1_1 v3) v4) := ⟨⟨i1, i2, (@total_spec_to_int32_1_1 v3 d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z11 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.spec_to_int32_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] := projected (k:="spec_to_int32_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val]) r887 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))) (first (inputs "spec_to_int32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)) z3.1
    have z8 : Free (@F.JsNumber_to_int32_1 v3).val := bounded_int (@F.JsNumber_to_int32_1 v3) (by obtain ⟨w_0_0, w_0_1⟩ := shapeNumber v3 (Stored.numberFits v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_int32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))))))))))))); exact (@total_JsNumber_to_int32_1 v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_int32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3))))))))))))) w_0_0 w_0_1).2)
    have z9 : Free (@F.ret_2 .t_int v1 (@F.JsNumber_to_int32_1 v3)).val := @make_ret_2 .t_int v1 (@F.JsNumber_to_int32_1 v3) z4.1 z8
    exact ⟨⟨(@total_ret_2 .t_int v1 (@F.JsNumber_to_int32_1 v3) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_int32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))) (by obtain ⟨w_0_0, w_0_1⟩ := shapeNumber v3 (Stored.numberFits v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_int32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))))))))))))); exact (@total_JsNumber_to_int32_1 v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_int32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3))))))))))))) w_0_0 w_0_1).2)).2, z9⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_uint32_1 v2).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val] := projected (k:="spec_to_uint32") (xs:=[v2.val]) r901 i3 before.2.2
    have z4 : Free (@F.spec_to_number_1 v2).val := assembled (k:="spec_to_number") (xs:=[v2.val]) r891 ⟨z3.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_number_1 v2) v3) := ⟨⟨i1, i2, (@total_spec_to_number_1 v2 (first (inputs "spec_to_uint32" [v2.val] i3))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z7 : Free v3.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_to_uint32_1_1 v3).val := assembled (k:="spec_to_uint32_1") (xs:=[v3.val]) r902 ⟨z7, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_to_uint32_1_1 v3) v4) := ⟨⟨i1, i2, (@total_spec_to_uint32_1_1 v3 d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z11 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.spec_to_uint32_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] := projected (k:="spec_to_uint32_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val]) r902 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))) (first (inputs "spec_to_uint32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)) z3.1
    have z8 : Free (@F.JsNumber_to_uint32_1 v3).val := bounded_int (@F.JsNumber_to_uint32_1 v3) (by obtain ⟨w_0_0, w_0_1⟩ := shapeNumber v3 (Stored.numberFits v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_uint32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))))))))))))); exact (@total_JsNumber_to_uint32_1 v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_uint32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3))))))))))))) w_0_0 w_0_1).2)
    have z9 : Free (@F.ret_2 .t_int v1 (@F.JsNumber_to_uint32_1 v3)).val := @make_ret_2 .t_int v1 (@F.JsNumber_to_uint32_1 v3) z4.1 z8
    exact ⟨⟨(@total_ret_2 .t_int v1 (@F.JsNumber_to_uint32_1 v3) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_uint32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))) (by obtain ⟨w_0_0, w_0_1⟩ := shapeNumber v3 (Stored.numberFits v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_uint32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))))))))))))); exact (@total_JsNumber_to_uint32_1 v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_uint32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3))))))))))))) w_0_0 w_0_1).2)).2, z9⟩, noMore⟩)
  step

theorem transferFamily35 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family35 cfg g xs) : Transfer g xs :=
  Execution.Family35.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_convert_twice_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_convert_twice") (xs:=[v2.val,v3.val]) r669 i3 before.2.2
    have h1 : Ready (.expr v0 v1 v2 v4) := ⟨⟨i1, i2, (first (inputs "spec_convert_twice" [v2.val,v3.val] i3))⟩, ⟨before.1, before.2.1, z3.1⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z6 : Free v4.val := (firstChild prior h1).2
    have z7 : Free (@F.spec_convert_twice_1_2 v4 v3).val := assembled (k:="spec_convert_twice_1") (xs:=[v4.val,v3.val]) r670 ⟨z6, z3.2.1, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_convert_twice_1_2 v4 v3) v5) := ⟨⟨i1, i2, (@total_spec_convert_twice_1_2 v4 v3 d1 (first (rest (inputs "spec_convert_twice" [v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z10 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z10⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_convert_twice_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val] := projected (k:="spec_convert_twice_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val]) r670 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "spec_convert_twice_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val] i3)) z3.1
    have z5 : FreeList [(@F.resvalue_value_1 v3).val] := @expose_res_normal_1 (@F.resvalue_value_1 v3) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_convert_twice_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val] i3))))) z4.2.1
    have z6 : FreeList [v3.val] := @expose_resvalue_value_1 v3 (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_convert_twice_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val] i3))))))) z5.1
    have h1 : Ready (.expr v1 v2 v4 v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_convert_twice_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val] i3)))), i2, (first (rest (inputs "spec_convert_twice_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val] i3)))⟩, ⟨z4.1, before.2.1, z3.2.1⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z9 : Free v5.val := (firstChild prior h1).2
    have z10 : Free (@F.spec_convert_twice_2_2 v3 v5).val := assembled (k:="spec_convert_twice_2") (xs:=[v3.val,v5.val]) r671 ⟨z6.1, z9, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_convert_twice_2_2 v3 v5) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_convert_twice_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val] i3)))), i2, (@total_spec_convert_twice_2_2 v3 v5 (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_convert_twice_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val] i3))))))))) d1).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z13 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 entry before _prior => by
    have i3 : (@F.spec_convert_twice_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] := projected (k:="spec_convert_twice_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val]) r671 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (rest (inputs "spec_convert_twice_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))) z3.2.1
    have z5 : FreeList [(@F.resvalue_value_1 v4).val] := @expose_res_normal_1 (@F.resvalue_value_1 v4) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_convert_twice_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))) z4.2.1
    have z6 : FreeList [v4.val] := @expose_resvalue_value_1 v4 (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_convert_twice_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))))) z5.1
    have z7 : Free (@F.sym42 .t_value .t_value v3 v4).val := assembled (k:=",") (xs:=[v3.val,v4.val]) r42 ⟨z3.1, z6.1, trivial⟩
    have z8 : Free (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4)).val := @make_ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4) z4.1 z7
    exact ⟨⟨(@total_ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_convert_twice_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))) (@total_sym42 .t_value .t_value v3 v4 (first (inputs "spec_convert_twice_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)) (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_convert_twice_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))))))))).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_expr_get_value_conv_2 v3 v2).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v2.val] := projected (k:="spec_expr_get_value_conv") (xs:=[v3.val,v2.val]) r726 i3 before.2.2
    have z4 : Free (@F.spec_expr_get_value_1 v2).val := assembled (k:="spec_expr_get_value") (xs:=[v2.val]) r724 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_1 v2) v5) := ⟨⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (rest (inputs "spec_expr_get_value_conv" [v3.val,v2.val] i3)))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z7 : Free v5.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_expr_get_value_conv_1_2 v3 v5).val := assembled (k:="spec_expr_get_value_conv_1") (xs:=[v3.val,v5.val]) r727 ⟨z3.1, z7, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_expr_get_value_conv_1_2 v3 v5) v4) := ⟨⟨i1, i2, (@total_spec_expr_get_value_conv_1_2 v3 v5 (Witness.total v3 rfl) d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z11 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_expr_get_value_conv_1_2 v3 (@F.ret_2 .t_value v1 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.ret_2 .t_value v1 v4).val] := projected (k:="spec_expr_get_value_conv_1") (xs:=[v3.val,(@F.ret_2 .t_value v1 v4).val]) r727 i3 before.2.2
    have z4 : FreeList [v1.val,v4.val] := @expose_ret_2 .t_value v1 v4 (first (rest (inputs "spec_expr_get_value_conv_1" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))) z3.2.1
    have z5 : Free (@F.alt0 v3 v4).val := @make_alt0 v3 v4 (convertRequest v3 v4 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_expr_get_value_conv_1" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))))))).2 z4.2.1
    have h1 : Ready (.expr v1 v2 (F.alt0 v3 v4) v5) := ⟨⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_expr_get_value_conv_1" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))))), i2, (convertRequest v3 v4 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_expr_get_value_conv_1" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))))))).2⟩, ⟨z4.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_expr_get_value_conv_2_1 v5).val := assembled (k:="spec_expr_get_value_conv_2") (xs:=[v5.val]) r728 ⟨z8, trivial⟩
    have h2 : Ready (.spec v0 v2 (F.spec_expr_get_value_conv_2_1 v5) v6) := ⟨⟨i1, i2, (@total_spec_expr_get_value_conv_2_1 v5 d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z12 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.spec_expr_get_value_conv_2_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] := projected (k:="spec_expr_get_value_conv_2") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val]) r728 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "spec_expr_get_value_conv_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)) z3.1
    have z5 : FreeList [(@F.resvalue_value_1 v3).val] := @expose_res_normal_1 (@F.resvalue_value_1 v3) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_expr_get_value_conv_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3))))) z4.2.1
    have z6 : FreeList [v3.val] := @expose_resvalue_value_1 v3 (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_expr_get_value_conv_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3))))))) z5.1
    have z7 : Free (@F.vret_2 v1 v3).val := @make_vret_2 v1 v3 z4.1 z6.1
    exact ⟨⟨(@total_vret_2 v1 v3 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_expr_get_value_conv_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))) (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_expr_get_value_conv_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))))))))).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_list_expr_1 v2).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val] := projected (k:="spec_list_expr") (xs:=[v2.val]) r769 i3 before.2.2
    have z4 : Free (@F.nil_0 .t_value).val := @make_nil_0 .t_value
    have z5 : Free (@F.spec_list_expr_1_2 (@F.nil_0 .t_value) v2).val := assembled (k:="spec_list_expr_1") (xs:=[(@F.nil_0 .t_value).val,v2.val]) r770 ⟨z4, z3.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_list_expr_1_2 (F.nil_0) v2) v3) := ⟨⟨i1, i2, (@total_spec_list_expr_1_2 (@F.nil_0 .t_value) v2 (@total_nil_0 .t_value).2 (first (inputs "spec_list_expr" [v2.val] i3))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z8 : Free v3.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 _v1 v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_list_expr_1_2 v2 (@F.nil_0 .t_expr)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.nil_0 .t_expr).val] := projected (k:="spec_list_expr_1") (xs:=[v2.val,(@F.nil_0 .t_expr).val]) r770 i3 before.2.2
    have z4 : Free (@F.ret_2 (.seq .t_value) v0 v2).val := @make_ret_2 (.seq .t_value) v0 v2 before.1 z3.1
    exact ⟨⟨(@total_ret_2 (.seq .t_value) v0 v2 i1 (first (inputs "spec_list_expr_1" [v2.val,(@F.nil_0 .t_expr).val] i3))).2, z4⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_list_expr_1_2 v2 (@F.sym47 .t_expr v4 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.sym47 .t_expr v4 v3).val] := projected (k:="spec_list_expr_1") (xs:=[v2.val,(@F.sym47 .t_expr v4 v3).val]) r770 i3 before.2.2
    have z4 : FreeList [v4.val,v3.val] := @expose_sym47 .t_expr v4 v3 rfl (first (rest (inputs "spec_list_expr_1" [v2.val,(@F.sym47 .t_expr v4 v3).val] i3))) z3.2.1
    have z5 : Free (@F.spec_expr_get_value_1 v4).val := assembled (k:="spec_expr_get_value") (xs:=[v4.val]) r724 ⟨z4.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_1 v4) v5) := ⟨⟨i1, i2, (@total_spec_expr_get_value_1 v4 (first (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_list_expr_1" [v2.val,(@F.sym47 .t_expr v4 v3).val] i3)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_list_expr_2_3 v2 v5 v3).val := assembled (k:="spec_list_expr_2") (xs:=[v2.val,v5.val,v3.val]) r771 ⟨z3.1, z8, z4.2.1, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_list_expr_2_3 v2 v5 v3) v6) := ⟨⟨i1, i2, (@total_spec_list_expr_2_3 v2 v5 v3 (first (inputs "spec_list_expr_1" [v2.val,(@F.sym47 .t_expr v4 v3).val] i3)) d1 (first (rest (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_list_expr_1" [v2.val,(@F.sym47 .t_expr v4 v3).val] i3))))))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z12 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_list_expr_2_3 v4 (@F.ret_2 .t_value v1 v3) v5).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,(@F.ret_2 .t_value v1 v3).val,v5.val] := projected (k:="spec_list_expr_2") (xs:=[v4.val,(@F.ret_2 .t_value v1 v3).val,v5.val]) r771 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_ret_2 .t_value v1 v3 (first (rest (inputs "spec_list_expr_2" [v4.val,(@F.ret_2 .t_value v1 v3).val,v5.val] i3))) z3.2.1
    have z5 : Free (@F.sym38 .t_value v4 v3).val := @make_sym38 .t_value v4 v3 z3.1 z4.2.1
    have z6 : Free (@F.spec_list_expr_1_2 (@F.sym38 .t_value v4 v3) v5).val := assembled (k:="spec_list_expr_1") (xs:=[(@F.sym38 .t_value v4 v3).val,v5.val]) r770 ⟨z5, z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_list_expr_1_2 (F.sym38 v4 v3) v5) v6) := ⟨⟨(first (inputs "ret" [v1.val,v3.val] (first (rest (inputs "spec_list_expr_2" [v4.val,(@F.ret_2 .t_value v1 v3).val,v5.val] i3))))), i2, (@total_spec_list_expr_1_2 (@F.sym38 .t_value v4 v3) v5 (@total_sym38 .t_value v4 v3 (first (inputs "spec_list_expr_2" [v4.val,(@F.ret_2 .t_value v1 v3).val,v5.val] i3)) (first (rest (inputs "ret" [v1.val,v3.val] (first (rest (inputs "spec_list_expr_2" [v4.val,(@F.ret_2 .t_value v1 v3).val,v5.val] i3))))))).2 (first (rest (rest (inputs "spec_list_expr_2" [v4.val,(@F.ret_2 .t_value v1 v3).val,v5.val] i3))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z9 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 v1 _v2 v3 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_spec_1 .t_descriptor (@F.native_error_type_0)).val := assembled (k:="spec_error_spec") (xs:=[(@F.native_error_type_0).val]) r722 ⟨z4, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_error_spec_1 (F.native_error_type_0)) v3) := ⟨⟨i1, i2, (@total_spec_error_spec_1 .t_descriptor (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z8 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.descriptor_intro_empty_0).val := @make_descriptor_intro_empty_0
    have z5 : Free v3.val := moved g1 z4
    have z6 : Free v2.val := bounded_object_loc v2 (Witness.total v2 rfl)
    have z7 : Free (@F.spec_to_descriptor_1a_2 v2 v3).val := assembled (k:="spec_to_descriptor_1a") (xs:=[v2.val,v3.val]) r866 ⟨z6, z5, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_to_descriptor_1a_2 v2 v3) v4) := ⟨⟨i1, i2, (@total_spec_to_descriptor_1a_2 v2 v3 (Witness.total v2 rfl) (transfer g1 (@total_descriptor_intro_empty_0).2)).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z10 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_1a_2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val] := projected (k:="spec_to_descriptor_1a") (xs:=[v3.val,v4.val]) r866 i3 before.2.2
    have z4 : Free (@F.lit24).val := bounded_string (@F.lit24) (@total_lit24).2
    have z5 : Free (@F.spec_object_has_prop_2 v3 (@F.lit24)).val := assembled (k:="spec_object_has_prop") (xs:=[v3.val,(@F.lit24).val]) r841 ⟨z3.1, z4, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit24)) v2) := ⟨⟨i1, i2, (@total_spec_object_has_prop_2 v3 (@F.lit24) (Witness.total v3 rfl) (@total_lit24).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v2.val.ok = true := (firstChild prior h1).1
    have z8 : Free v2.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_to_descriptor_1b_3 v2 v3 v4).val := assembled (k:="spec_to_descriptor_1b") (xs:=[v2.val,v3.val,v4.val]) r867 ⟨z8, z3.1, z3.2.1, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_to_descriptor_1b_3 v2 v3 v4) v5) := ⟨⟨i1, i2, (@total_spec_to_descriptor_1b_3 v2 v3 v4 d1 (Witness.total v3 rfl) (first (rest (inputs "spec_to_descriptor_1a" [v3.val,v4.val] i3)))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z12 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_1b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] := projected (k:="spec_to_descriptor_1b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val]) r867 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (first (inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)) z3.1
    have z8 : Free (@F.spec_to_descriptor_2a_2 v3 v4).val := assembled (k:="spec_to_descriptor_2a") (xs:=[v3.val,v4.val]) r869 ⟨z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_to_descriptor_2a_2 v3 v4) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)))), i2, (@total_spec_to_descriptor_2a_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z11 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_1b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] := projected (k:="spec_to_descriptor_1b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val]) r867 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)) z3.1
    have z8 : Free (@F.lit24).val := bounded_string (@F.lit24) (@total_lit24).2
    have z9 : Free (@F.spec_object_get_2 v4 (@F.lit24)).val := assembled (k:="spec_object_get") (xs:=[v4.val,(@F.lit24).val]) r828 ⟨z3.2.1, z8, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit24)) v3) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_object_get_2 v4 (@F.lit24) (Witness.total v4 rfl) (@total_lit24).2).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z12 : Free v3.val := (firstChild prior h1).2
    have z13 : Free (@F.spec_to_descriptor_1c_3 v3 v4 v5).val := assembled (k:="spec_to_descriptor_1c") (xs:=[v3.val,v4.val,v5.val]) r868 ⟨z12, z3.2.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_to_descriptor_1c_3 v3 v4 v5) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_to_descriptor_1c_3 v3 v4 v5 d1 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3))))).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z16 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z16⟩, twoMore h1 h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 g2 entry before prior => by
    have scope : Visible.Scope (.spec v0 v2 (F.spec_to_descriptor_1c_3 (F.out_ter_2 v1 v4) v3 v6) v8) := before_scope before
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_1c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v6).val.ok = true := entry.2.2
    have z4 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] := projected (k:="spec_to_descriptor_1c") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val]) r868 i3 before.2.2
    have z5 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (inputs "spec_to_descriptor_1c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)) z4.1
    have z10 : Free (@F.descriptor_with_enumerable_2 v6 (@F.Some_1 .t_bool v5)).val := @make_descriptor_with_enumerable_2 v6 (@F.Some_1 .t_bool v5) (updateEnumerable v6 v5 (first (rest (rest (inputs "spec_to_descriptor_1c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)))) (transferRep g1 (Visible.convert v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_1c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3))))))))) (scope i3 rfl v1 v4 v3 v6 (.inl rfl))))).2 z4.2.2.1
    have z11 : Free v7.val := moved g2 z10
    have z12 : Free (@F.spec_to_descriptor_2a_2 v3 v7).val := assembled (k:="spec_to_descriptor_2a") (xs:=[v3.val,v7.val]) r869 ⟨z4.2.1, z11, trivial⟩
    have h3 : Ready (.spec v1 v2 (F.spec_to_descriptor_2a_2 v3 v7) v8) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_1c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)))), i2, (@total_spec_to_descriptor_2a_2 v3 v7 (Witness.total v3 rfl) (transfer g2 (updateEnumerable v6 v5 (first (rest (rest (inputs "spec_to_descriptor_1c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)))) (transferRep g1 (Visible.convert v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_1c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3))))))))) (scope i3 rfl v1 v4 v3 v6 (.inl rfl))))).2)).2⟩, ⟨z5.1, before.2.1, z12⟩⟩
    have d3 : v8.val.ok = true := (firstChild prior h3).1
    have z15 : Free v8.val := (firstChild prior h3).2
    exact ⟨⟨d3, z15⟩, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_2a_2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val] := projected (k:="spec_to_descriptor_2a") (xs:=[v3.val,v4.val]) r869 i3 before.2.2
    have z4 : Free (@F.lit22).val := bounded_string (@F.lit22) (@total_lit22).2
    have z5 : Free (@F.spec_object_has_prop_2 v3 (@F.lit22)).val := assembled (k:="spec_object_has_prop") (xs:=[v3.val,(@F.lit22).val]) r841 ⟨z3.1, z4, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit22)) v2) := ⟨⟨i1, i2, (@total_spec_object_has_prop_2 v3 (@F.lit22) (Witness.total v3 rfl) (@total_lit22).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v2.val.ok = true := (firstChild prior h1).1
    have z8 : Free v2.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_to_descriptor_2b_3 v2 v3 v4).val := assembled (k:="spec_to_descriptor_2b") (xs:=[v2.val,v3.val,v4.val]) r870 ⟨z8, z3.1, z3.2.1, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_to_descriptor_2b_3 v2 v3 v4) v5) := ⟨⟨i1, i2, (@total_spec_to_descriptor_2b_3 v2 v3 v4 d1 (Witness.total v3 rfl) (first (rest (inputs "spec_to_descriptor_2a" [v3.val,v4.val] i3)))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z12 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_2b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] := projected (k:="spec_to_descriptor_2b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val]) r870 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (first (inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)) z3.1
    have z8 : Free (@F.spec_to_descriptor_3a_2 v3 v4).val := assembled (k:="spec_to_descriptor_3a") (xs:=[v3.val,v4.val]) r872 ⟨z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_to_descriptor_3a_2 v3 v4) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)))), i2, (@total_spec_to_descriptor_3a_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z11 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_2b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] := projected (k:="spec_to_descriptor_2b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val]) r870 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)) z3.1
    have z8 : Free (@F.lit22).val := bounded_string (@F.lit22) (@total_lit22).2
    have z9 : Free (@F.spec_object_get_2 v4 (@F.lit22)).val := assembled (k:="spec_object_get") (xs:=[v4.val,(@F.lit22).val]) r828 ⟨z3.2.1, z8, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit22)) v3) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_object_get_2 v4 (@F.lit22) (Witness.total v4 rfl) (@total_lit22).2).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z12 : Free v3.val := (firstChild prior h1).2
    have z13 : Free (@F.spec_to_descriptor_2c_3 v3 v4 v5).val := assembled (k:="spec_to_descriptor_2c") (xs:=[v3.val,v4.val,v5.val]) r871 ⟨z12, z3.2.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_to_descriptor_2c_3 v3 v4 v5) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_to_descriptor_2c_3 v3 v4 v5 d1 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3))))).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z16 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z16⟩, twoMore h1 h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 g2 entry before prior => by
    have scope : Visible.Scope (.spec v0 v2 (F.spec_to_descriptor_2c_3 (F.out_ter_2 v1 v4) v3 v6) v8) := before_scope before
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_2c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v6).val.ok = true := entry.2.2
    have z4 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] := projected (k:="spec_to_descriptor_2c") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val]) r871 i3 before.2.2
    have z5 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (inputs "spec_to_descriptor_2c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)) z4.1
    have z10 : Free (@F.descriptor_with_configurable_2 v6 (@F.Some_1 .t_bool v5)).val := @make_descriptor_with_configurable_2 v6 (@F.Some_1 .t_bool v5) (updateConfigurable v6 v5 (first (rest (rest (inputs "spec_to_descriptor_2c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)))) (transferRep g1 (Visible.convert v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_2c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3))))))))) (scope i3 rfl v1 v4 v3 v6 (.inr (.inl rfl)))))).2 z4.2.2.1
    have z11 : Free v7.val := moved g2 z10
    have z12 : Free (@F.spec_to_descriptor_3a_2 v3 v7).val := assembled (k:="spec_to_descriptor_3a") (xs:=[v3.val,v7.val]) r872 ⟨z4.2.1, z11, trivial⟩
    have h3 : Ready (.spec v1 v2 (F.spec_to_descriptor_3a_2 v3 v7) v8) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_2c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)))), i2, (@total_spec_to_descriptor_3a_2 v3 v7 (Witness.total v3 rfl) (transfer g2 (updateConfigurable v6 v5 (first (rest (rest (inputs "spec_to_descriptor_2c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)))) (transferRep g1 (Visible.convert v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_2c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3))))))))) (scope i3 rfl v1 v4 v3 v6 (.inr (.inl rfl)))))).2)).2⟩, ⟨z5.1, before.2.1, z12⟩⟩
    have d3 : v8.val.ok = true := (firstChild prior h3).1
    have z15 : Free v8.val := (firstChild prior h3).2
    exact ⟨⟨d3, z15⟩, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_3a_2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val] := projected (k:="spec_to_descriptor_3a") (xs:=[v3.val,v4.val]) r872 i3 before.2.2
    have z4 : Free (@F.lit34).val := bounded_string (@F.lit34) (@total_lit34).2
    have z5 : Free (@F.spec_object_has_prop_2 v3 (@F.lit34)).val := assembled (k:="spec_object_has_prop") (xs:=[v3.val,(@F.lit34).val]) r841 ⟨z3.1, z4, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit34)) v2) := ⟨⟨i1, i2, (@total_spec_object_has_prop_2 v3 (@F.lit34) (Witness.total v3 rfl) (@total_lit34).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v2.val.ok = true := (firstChild prior h1).1
    have z8 : Free v2.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_to_descriptor_3b_3 v2 v3 v4).val := assembled (k:="spec_to_descriptor_3b") (xs:=[v2.val,v3.val,v4.val]) r873 ⟨z8, z3.1, z3.2.1, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_to_descriptor_3b_3 v2 v3 v4) v5) := ⟨⟨i1, i2, (@total_spec_to_descriptor_3b_3 v2 v3 v4 d1 (Witness.total v3 rfl) (first (rest (inputs "spec_to_descriptor_3a" [v3.val,v4.val] i3)))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z12 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_3b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] := projected (k:="spec_to_descriptor_3b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val]) r873 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (first (inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)) z3.1
    have z8 : Free (@F.spec_to_descriptor_4a_2 v3 v4).val := assembled (k:="spec_to_descriptor_4a") (xs:=[v3.val,v4.val]) r875 ⟨z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_to_descriptor_4a_2 v3 v4) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)))), i2, (@total_spec_to_descriptor_4a_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z11 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_3b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] := projected (k:="spec_to_descriptor_3b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val]) r873 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)) z3.1
    have z8 : Free (@F.lit34).val := bounded_string (@F.lit34) (@total_lit34).2
    have z9 : Free (@F.spec_object_get_2 v4 (@F.lit34)).val := assembled (k:="spec_object_get") (xs:=[v4.val,(@F.lit34).val]) r828 ⟨z3.2.1, z8, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit34)) v3) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_object_get_2 v4 (@F.lit34) (Witness.total v4 rfl) (@total_lit34).2).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z12 : Free v3.val := (firstChild prior h1).2
    have z13 : Free (@F.spec_to_descriptor_3c_3 v3 v4 v5).val := assembled (k:="spec_to_descriptor_3c") (xs:=[v3.val,v4.val,v5.val]) r874 ⟨z12, z3.2.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_to_descriptor_3c_3 v3 v4 v5) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_to_descriptor_3c_3 v3 v4 v5 d1 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3))))).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z16 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z16⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_3c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] := projected (k:="spec_to_descriptor_3c") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val]) r874 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (inputs "spec_to_descriptor_3c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)) z3.1
    have z5 : FreeList [(@F.resvalue_value_1 v4).val] := @expose_res_normal_1 (@F.resvalue_value_1 v4) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_3c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3))))) z4.2.1
    have z6 : FreeList [v4.val] := @expose_resvalue_value_1 v4 (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_3c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3))))))) z5.1
    have z7 : Free (@F.Some_1 .t_value v4).val := assembled (k:="Some") (xs:=[v4.val]) r70 ⟨z6.1, trivial⟩
    have z8 : Free (@F.descriptor_with_value_2 v5 (@F.Some_1 .t_value v4)).val := @make_descriptor_with_value_2 v5 (@F.Some_1 .t_value v4) (updateValue v5 v4 (first (rest (rest (inputs "spec_to_descriptor_3c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))) (Stored.valueFits v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_3c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3))))))))))).2 z7
    have z9 : Free v6.val := moved g1 z8
    have z10 : Free (@F.spec_to_descriptor_4a_2 v3 v6).val := assembled (k:="spec_to_descriptor_4a") (xs:=[v3.val,v6.val]) r875 ⟨z3.2.1, z9, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_to_descriptor_4a_2 v3 v6) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_3c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))), i2, (@total_spec_to_descriptor_4a_2 v3 v6 (Witness.total v3 rfl) (transfer g1 (updateValue v5 v4 (first (rest (rest (inputs "spec_to_descriptor_3c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))) (Stored.valueFits v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_3c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3))))))))))).2)).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z13 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z13⟩, oneMore h2⟩)
  step

end JsProof.JSCert.Typed.NoSymbols
