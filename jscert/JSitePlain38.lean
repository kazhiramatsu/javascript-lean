import JSitePlainTransfer

namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total Total.Site Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily38 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family38 cfg g xs) : Transfer g xs :=
  Execution.Family38.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_lexical_env_get_identifier_ref_1_4 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,v6.val] := projected (k:="spec_lexical_env_get_identifier_ref_1") (xs:=[v3.val,v4.val,v5.val,v6.val]) r767 i3 before.2.2
    have z4 : Free (@F.spec_env_record_has_binding_2 v3 v5).val := assembled (k:="spec_env_record_has_binding") (xs:=[v3.val,v5.val]) r706 ⟨z3.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_env_record_has_binding_2 v3 v5) v0) := ⟨⟨i1, i2, (@total_spec_env_record_has_binding_2 v3 v5 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_lexical_env_get_identifier_ref_1" [v3.val,v4.val,v5.val,v6.val] i3))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v0.val.ok = true := (firstChild prior h1).1
    have z7 : Free v0.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_lexical_env_get_identifier_ref_2_5 v3 v4 v5 v6 v0).val := assembled (k:="spec_lexical_env_get_identifier_ref_2") (xs:=[v3.val,v4.val,v5.val,v6.val,v0.val]) r768 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z7, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_lexical_env_get_identifier_ref_2_5 v3 v4 v5 v6 v0) v7) := ⟨⟨i1, i2, (@total_spec_lexical_env_get_identifier_ref_2_5 v3 v4 v5 v6 v0 (Witness.total v3 rfl) (first (rest (inputs "spec_lexical_env_get_identifier_ref_1" [v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_lexical_env_get_identifier_ref_1" [v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "spec_lexical_env_get_identifier_ref_1" [v3.val,v4.val,v5.val,v6.val] i3))))) d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z11 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 _v1 v2 v3 v4 v5 v6 v7 g1 entry before _prior => by
    have i3 : (@F.spec_lexical_env_get_identifier_ref_2_5 v2 v3 v4 v5 (@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] := projected (k:="spec_lexical_env_get_identifier_ref_2") (xs:=[v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r768 i3 before.2.2
    have z4 : FreeList [v6.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] := @expose_out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (rest (rest (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))) z3.2.2.2.2.1
    have z8 : Free (@F.ref_create_env_loc_3 v2 v4 v5).val := @make_ref_create_env_loc_3 v2 v4 v5 z3.1 z3.2.2.1 z3.2.2.2.1
    have z9 : Free v7.val := moved g1 z8
    have z10 : Free (@F.ret_2 .t_ref v6 v7).val := @make_ret_2 .t_ref v6 v7 z4.1 z9
    exact ⟨⟨(@total_ret_2 .t_ref v6 v7 (first (inputs "out_ter" [v6.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (rest (rest (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))) (transfer g1 (@total_ref_create_env_loc_3 v2 v4 v5 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))) (first (rest (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))).2)).2, z10⟩, noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_lexical_env_get_identifier_ref_2_5 v2 v3 v4 v5 (@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] := projected (k:="spec_lexical_env_get_identifier_ref_2") (xs:=[v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val]) r768 i3 before.2.2
    have z4 : FreeList [v6.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] := @expose_out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (first (rest (rest (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))) z3.2.2.2.2.1
    have z8 : Free (@F.spec_lexical_env_get_identifier_ref_3 v3 v4 v5).val := assembled (k:="spec_lexical_env_get_identifier_ref") (xs:=[v3.val,v4.val,v5.val]) r766 ⟨z3.2.1, z3.2.2.1, z3.2.2.2.1, trivial⟩
    have h1 : Ready (.spec v6 v1 (F.spec_lexical_env_get_identifier_ref_3 v3 v4 v5) v7) := ⟨⟨(first (inputs "out_ter" [v6.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (rest (rest (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))), i2, (@total_spec_lexical_env_get_identifier_ref_3 v3 v4 v5 (first (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))) (first (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))) (first (rest (rest (rest (inputs "spec_lexical_env_get_identifier_ref_2" [v2.val,v3.val,v4.val,v5.val,(@F.out_ter_2 v6 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z11 : Free v7.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun α v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have z3 : FreeList [v3.val] := projected (k:="spec_error_spec") (xs:=[v3.val]) r722 (@total_spec_error_spec_1 α v3 (Witness.total v3 rfl)).2 before.2.2
    have z4 : Free (@F.spec_error_1 v3).val := assembled (k:="spec_error") (xs:=[v3.val]) r718 ⟨z3.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_error_1 v3) v4) := ⟨⟨i1, i2, (@total_spec_error_1 v3 (Witness.total v3 rfl)).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_error_spec_1_1 α v4).val := assembled (k:="spec_error_spec_1") (xs:=[v4.val]) r723 ⟨z7, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_error_spec_1_1 v4) v5) := ⟨⟨i1, i2, (@total_spec_error_spec_1_1 α v4 d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z11 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_prop_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_object_get_prop") (xs:=[v2.val,v3.val]) r835 i3 before.2.2
    have z4 : Free v4.val := objectMethod (@F.object_get_prop__0) v0 v2 v4 g1 before.1
    have z5 : Free (@F.spec_object_get_prop_1_3 v4 v2 v3).val := assembled (k:="spec_object_get_prop_1") (xs:=[v4.val,v2.val,v3.val]) r836 ⟨z4, z3.1, z3.2.1, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_object_get_prop_1_3 v4 v2 v3) v5) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_get_prop__0).val,v0.val,v2.val,v4.val] (positive g1)))), i2, (@total_spec_object_get_prop_1_3 v4 v2 v3 (Witness.total v4 rfl) (Witness.total v2 rfl) (first (rest (inputs "spec_object_get_prop" [v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z8 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_prop_1_3 (@F.builtin_get_prop_default_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.builtin_get_prop_default_0).val,v2.val,v3.val] := projected (k:="spec_object_get_prop_1") (xs:=[(@F.builtin_get_prop_default_0).val,v2.val,v3.val]) r836 i3 before.2.2
    have z4 : Free (@F.spec_object_get_own_prop_2 v2 v3).val := assembled (k:="spec_object_get_own_prop") (xs:=[v2.val,v3.val]) r832 ⟨z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v4) := ⟨⟨i1, i2, (@total_spec_object_get_own_prop_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_get_prop_1" [(@F.builtin_get_prop_default_0).val,v2.val,v3.val] i3))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_object_get_prop_2_3 v2 v3 v4).val := assembled (k:="spec_object_get_prop_2") (xs:=[v2.val,v3.val,v4.val]) r837 ⟨z3.2.1, z3.2.2.1, z7, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_object_get_prop_2_3 v2 v3 v4) v5) := ⟨⟨i1, i2, (@total_spec_object_get_prop_2_3 v2 v3 v4 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_get_prop_1" [(@F.builtin_get_prop_default_0).val,v2.val,v3.val] i3)))) d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z11 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 entry before _prior => by
    have i3 : (@F.spec_object_get_prop_2_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val] := projected (k:="spec_object_get_prop_2") (xs:=[v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val]) r837 i3 before.2.2
    exact ⟨⟨(first (rest (rest (inputs "spec_object_get_prop_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val] i3)))), z3.2.2.1⟩, noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_prop_2_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] := projected (k:="spec_object_get_prop_2") (xs:=[v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val]) r837 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_undef_0).val] := @expose_ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0) (first (rest (rest (inputs "spec_object_get_prop_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))) z3.2.2.1
    have z5 : Free v5.val := objectProto v1 v3 v5 g1 z4.1
    have z6 : Free (@F.spec_object_get_prop_3_3 v3 v4 v5).val := assembled (k:="spec_object_get_prop_3") (xs:=[v3.val,v4.val,v5.val]) r838 ⟨z3.1, z3.2.1, z5, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_object_get_prop_3_3 v3 v4 v5) v6) := ⟨⟨(first (inputs "object_proto" [v1.val,v3.val,v5.val] (positive g1))), i2, (@total_spec_object_get_prop_3_3 v3 v4 v5 (Witness.total v3 rfl) (first (rest (inputs "spec_object_get_prop_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3))) (first (rest (rest (inputs "object_proto" [v1.val,v3.val,v5.val] (positive g1)))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z9 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z5 : Free (@F.full_descriptor_undef_0).val := assembled (k:="full_descriptor_undef") (xs:=[]) r288 trivial
    have z6 : Free (@F.dret_2 v0 (@F.full_descriptor_undef_0)).val := @make_dret_2 v0 (@F.full_descriptor_undef_0) before.1 z5
    exact ⟨⟨(@total_dret_2 v0 (@F.full_descriptor_undef_0) i1 (@total_full_descriptor_undef_0).2).2, z6⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_prop_3_3 v2 v3 (@F.value_object_1 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,(@F.value_object_1 v4).val] := projected (k:="spec_object_get_prop_3") (xs:=[v2.val,v3.val,(@F.value_object_1 v4).val]) r838 i3 before.2.2
    have z4 : Free v4.val := bounded_object_loc v4 (Witness.total v4 rfl)
    have z5 : Free (@F.spec_object_get_prop_2 v4 v3).val := assembled (k:="spec_object_get_prop") (xs:=[v4.val,v3.val]) r835 ⟨z4, z3.2.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_object_get_prop_2 v4 v3) v5) := ⟨⟨i1, i2, (@total_spec_object_get_prop_2 v4 v3 (Witness.total v4 rfl) (first (rest (inputs "spec_object_get_prop_3" [v2.val,v3.val,(@F.value_object_1 v4).val] i3)))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 _v1 _v2 _v3 _v4 _g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z4 : Free (@F.nil_0 .t_value).val := @make_nil_0 .t_value
    have z5 : Free (@F.ret_2 (.seq .t_value) v0 (@F.nil_0 .t_value)).val := @make_ret_2 (.seq .t_value) v0 (@F.nil_0 .t_value) before.1 z4
    exact ⟨⟨(@total_ret_2 (.seq .t_value) v0 (@F.nil_0 .t_value) i1 (@total_nil_0 .t_value).2).2, z5⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_apply_get_args_3 v2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val] := projected (k:="spec_function_proto_apply_get_args") (xs:=[v2.val,v3.val,v4.val]) r747 i3 before.2.2
    have z4 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 v3)).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 v3)) (SiteModel.Rep.clean (primNumber (@F.JsNumber_of_int_1 v3) (numberOfInt v3 (Stored.integerFits v3 (first (inputs "<" [v3.val,v4.val] (positive g1)))))))
    have z5 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3)) z4
    have z6 : Free (@F.spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3)))).val := assembled (k:="spec_to_string") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3))).val]) r898 ⟨z5, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_to_string_1 (F.JsNumber_of_int_1 v3)) v5) := ⟨⟨i1, i2, (@total_spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3))) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v3)) (primNumber (@F.JsNumber_of_int_1 v3) (numberOfInt v3 (Stored.integerFits v3 (first (inputs "<" [v3.val,v4.val] (positive g1))))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z9 : Free v5.val := (firstChild prior h2).2
    have z10 : Free (@F.spec_function_proto_apply_get_args_1_4 v2 v3 v4 v5).val := assembled (k:="spec_function_proto_apply_get_args_1") (xs:=[v2.val,v3.val,v4.val,v5.val]) r748 ⟨z3.1, z3.2.1, z3.2.2.1, z9, trivial⟩
    have h3 : Ready (.spec v0 v1 (F.spec_function_proto_apply_get_args_1_4 v2 v3 v4 v5) v6) := ⟨⟨i1, i2, (@total_spec_function_proto_apply_get_args_1_4 v2 v3 v4 v5 (Witness.total v2 rfl) (first (inputs "<" [v3.val,v4.val] (positive g1))) (first (rest (inputs "<" [v3.val,v4.val] (positive g1)))) d2).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d3 : v6.val.ok = true := (later prior h3).1
    have z13 : Free v6.val := (later prior h3).2
    exact ⟨⟨d3, z13⟩, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_apply_get_args_1_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] := projected (k:="spec_function_proto_apply_get_args_1") (xs:=[v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val]) r748 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))) (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3))))) z3.2.2.2.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3)))))))) z4.2.1
    have z6 : FreeList [(@F.value_prim_1 (@F.prim_string_1 v6)).val] := @expose_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)) (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3)))))))))) z5.1
    have z7 : FreeList [(@F.prim_string_1 v6).val] := @expose_value_prim_1 (@F.prim_string_1 v6) (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v6)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3)))))))))))) z6.1
    have z8 : FreeList [v6.val] := @expose_prim_string_1 v6 (first (inputs "value_prim" [(@F.prim_string_1 v6).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v6)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3)))))))))))))) z7.1
    have z9 : Free (@F.spec_object_get_2 v3 v6).val := assembled (k:="spec_object_get") (xs:=[v3.val,v6.val]) r828 ⟨z3.1, z8.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_get_2 v3 v6) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3))))))), i2, (@total_spec_object_get_2 v3 v6 (Witness.total v3 rfl) (first (inputs "prim_string" [v6.val] (first (inputs "value_prim" [(@F.prim_string_1 v6).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v6)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3))))))))))))))))).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z12 : Free v7.val := (firstChild prior h1).2
    have z13 : Free (@F.spec_function_proto_apply_get_args_2_4 v3 v4 v5 v7).val := assembled (k:="spec_function_proto_apply_get_args_2") (xs:=[v3.val,v4.val,v5.val,v7.val]) r749 ⟨z3.1, z3.2.1, z3.2.2.1, z12, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_function_proto_apply_get_args_2_4 v3 v4 v5 v7) v8) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3))))))), i2, (@total_spec_function_proto_apply_get_args_2_4 v3 v4 v5 v7 (Witness.total v3 rfl) (first (rest (inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3))) (first (rest (rest (inputs "spec_function_proto_apply_get_args_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3)))) d1).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d2 : v8.val.ok = true := (later prior h2).1
    have z16 : Free v8.val := (later prior h2).2
    exact ⟨⟨d2, z16⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_apply_get_args_2_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] := projected (k:="spec_function_proto_apply_get_args_2") (xs:=[v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val]) r749 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)) (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))) z3.2.2.2.1
    have z5 : FreeList [(@F.resvalue_value_1 v6).val] := @expose_res_normal_1 (@F.resvalue_value_1 v6) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3)))))))) z4.2.1
    have z6 : FreeList [v6.val] := @expose_resvalue_value_1 v6 (first (inputs "res_normal" [(@F.resvalue_value_1 v6).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3)))))))))) z5.1
    have z7 : Free (@F.sym40 v4 (@F.sym45)).val := bounded_int (@F.sym40 v4 (@F.sym45)) (SiteModel.Rep.clean (plusRep v4 (@F.sym45) (Stored.integerFits v4 (first (rest (inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3)))) (oneRep)))
    have z8 : Free (@F.spec_function_proto_apply_get_args_3 v3 (@F.sym40 v4 (@F.sym45)) v5).val := assembled (k:="spec_function_proto_apply_get_args") (xs:=[v3.val,(@F.sym40 v4 (@F.sym45)).val,v5.val]) r747 ⟨z3.1, z7, z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_function_proto_apply_get_args_3 v3 (F.sym40 v4 (F.sym45)) v5) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))))), i2, (@total_spec_function_proto_apply_get_args_3 v3 (@F.sym40 v4 (@F.sym45)) v5 (Witness.total v3 rfl) (SiteModel.Rep.clean (plusRep v4 (@F.sym45) (Stored.integerFits v4 (first (rest (inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3)))) (oneRep))) (first (rest (rest (inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z11 : Free v7.val := (firstChild prior h1).2
    have z12 : Free (@F.spec_function_proto_apply_get_args_3_2 v6 v7).val := assembled (k:="spec_function_proto_apply_get_args_3") (xs:=[v6.val,v7.val]) r750 ⟨z6.1, z11, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_function_proto_apply_get_args_3_2 v6 v7) v8) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))))), i2, (@total_spec_function_proto_apply_get_args_3_2 v6 v7 (first (inputs "resvalue_value" [v6.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v6).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_get_args_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3)))))))))))) d1).2⟩, ⟨z4.1, before.2.1, z12⟩⟩
    have d2 : v8.val.ok = true := (later prior h2).1
    have z15 : Free v8.val := (later prior h2).2
    exact ⟨⟨d2, z15⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 entry before _prior => by
    have i3 : (@F.spec_function_proto_apply_get_args_3_2 v3 (@F.ret_2 (.seq .t_value) v1 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.ret_2 (.seq .t_value) v1 v4).val] := projected (k:="spec_function_proto_apply_get_args_3") (xs:=[v3.val,(@F.ret_2 (.seq .t_value) v1 v4).val]) r750 i3 before.2.2
    have z4 : FreeList [v1.val,v4.val] := @expose_ret_2 (.seq .t_value) v1 v4 (first (rest (inputs "spec_function_proto_apply_get_args_3" [v3.val,(@F.ret_2 (.seq .t_value) v1 v4).val] i3))) z3.2.1
    have z5 : Free (@F.sym47 .t_value v3 v4).val := @make_sym47 .t_value v3 v4 z3.1 z4.2.1
    have z6 : Free (@F.ret_2 (.seq .t_value) v1 (@F.sym47 .t_value v3 v4)).val := @make_ret_2 (.seq .t_value) v1 (@F.sym47 .t_value v3 v4) z4.1 z5
    exact ⟨⟨(@total_ret_2 (.seq .t_value) v1 (@F.sym47 .t_value v3 v4) (first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_function_proto_apply_get_args_3" [v3.val,(@F.ret_2 (.seq .t_value) v1 v4).val] i3))))) (@total_sym47 .t_value v3 v4 (first (inputs "spec_function_proto_apply_get_args_3" [v3.val,(@F.ret_2 (.seq .t_value) v1 v4).val] i3)) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_function_proto_apply_get_args_3" [v3.val,(@F.ret_2 (.seq .t_value) v1 v4).val] i3))))))).2).2, z6⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_bind_length_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_function_proto_bind_length") (xs:=[v2.val,v3.val]) r758 i3 before.2.2
    have z5 : Free (@F.spec_function_proto_bind_length_1_2 v2 v3).val := assembled (k:="spec_function_proto_bind_length_1") (xs:=[v2.val,v3.val]) r759 ⟨z3.1, z3.2.1, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_function_proto_bind_length_1_2 v2 v3) v4) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_class__0).val,v0.val,v2.val,(@F.lit10).val] (positive g1)))), i2, (@total_spec_function_proto_bind_length_1_2 v2 v3 (Witness.total v2 rfl) (first (rest (inputs "spec_function_proto_bind_length" [v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z8 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 _v1 v2 _v3 v4 g1 _g2 _entry before _prior => by
    have z5 : Free (@F.sym36 (@F.sym44)).val := bounded_int (@F.sym36 (@F.sym44)) (@total_sym36 (@F.sym44) (@total_sym44).2).2
    have z6 : Free (@F.ret_2 .t_int v0 (@F.sym36 (@F.sym44))).val := @make_ret_2 .t_int v0 (@F.sym36 (@F.sym44)) before.1 z5
    exact ⟨⟨(@total_ret_2 .t_int v0 (@F.sym36 (@F.sym44)) (first (rest (inputs "object_method" [(@F.object_class__0).val,v0.val,v2.val,v4.val] (positive g1)))) (@total_sym36 (@F.sym44) (@total_sym44).2).2).2, z6⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_bind_length_1_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_function_proto_bind_length_1") (xs:=[v2.val,v3.val]) r759 i3 before.2.2
    have z4 : Free (@F.lit27).val := bounded_string (@F.lit27) (@total_lit27).2
    have z5 : Free (@F.spec_object_get_2 v2 (@F.lit27)).val := assembled (k:="spec_object_get") (xs:=[v2.val,(@F.lit27).val]) r828 ⟨z3.1, z4, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit27)) v4) := ⟨⟨i1, i2, (@total_spec_object_get_2 v2 (@F.lit27) (Witness.total v2 rfl) (@total_lit27).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z8 : Free v4.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_function_proto_bind_length_2_2 v3 v4).val := assembled (k:="spec_function_proto_bind_length_2") (xs:=[v3.val,v4.val]) r760 ⟨z3.2.1, z8, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_function_proto_bind_length_2_2 v3 v4) v5) := ⟨⟨i1, i2, (@total_spec_function_proto_bind_length_2_2 v3 v4 (first (rest (inputs "spec_function_proto_bind_length_1" [v2.val,v3.val] i3))) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z12 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_bind_length_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] := projected (k:="spec_function_proto_bind_length_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val]) r760 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))) (first (rest (inputs "spec_function_proto_bind_length_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))) z3.2.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (rest (inputs "spec_function_proto_bind_length_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3)))))) z4.2.1
    have z6 : FreeList [(@F.value_prim_1 (@F.prim_number_1 v6)).val] := @expose_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)) (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (rest (inputs "spec_function_proto_bind_length_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3)))))))) z5.1
    have z8 : Free (@F.spec_to_int32_1 (@F.value_prim_1 (@F.prim_number_1 v6))).val := assembled (k:="spec_to_int32") (xs:=[(@F.value_prim_1 (@F.prim_number_1 v6)).val]) r886 ⟨z6.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_to_int32_1 v6) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (rest (inputs "spec_function_proto_bind_length_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))))), i2, (@total_spec_to_int32_1 (@F.value_prim_1 (@F.prim_number_1 v6)) (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v6)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (rest (inputs "spec_function_proto_bind_length_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))))))))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z11 : Free v5.val := (firstChild prior h1).2
    have z12 : Free (@F.spec_function_proto_bind_length_3_2 v5 v3).val := assembled (k:="spec_function_proto_bind_length_3") (xs:=[v5.val,v3.val]) r761 ⟨z11, z3.1, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_function_proto_bind_length_3_2 v5 v3) v4) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (rest (inputs "spec_function_proto_bind_length_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))))), i2, (@total_spec_function_proto_bind_length_3_2 v5 v3 d1 (first (inputs "spec_function_proto_bind_length_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))).2⟩, ⟨z4.1, before.2.1, z12⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z15 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z15⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _g1 entry before _prior => by
    have i3 : (@F.spec_function_proto_bind_length_3_2 (@F.ret_2 .t_int v1 v3) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.ret_2 .t_int v1 v3).val,v4.val] := projected (k:="spec_function_proto_bind_length_3") (xs:=[(@F.ret_2 .t_int v1 v3).val,v4.val]) r761 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_ret_2 .t_int v1 v3 (first (inputs "spec_function_proto_bind_length_3" [(@F.ret_2 .t_int v1 v3).val,v4.val] i3)) z3.1
    have z5 : Free (@F.sym36 (@F.sym44)).val := bounded_int (@F.sym36 (@F.sym44)) (@total_sym36 (@F.sym44) (@total_sym44).2).2
    have z6 : Free (@F.ret_2 .t_int v1 (@F.sym36 (@F.sym44))).val := @make_ret_2 .t_int v1 (@F.sym36 (@F.sym44)) z4.1 z5
    exact ⟨⟨(@total_ret_2 .t_int v1 (@F.sym36 (@F.sym44)) (first (inputs "ret" [v1.val,v3.val] (first (inputs "spec_function_proto_bind_length_3" [(@F.ret_2 .t_int v1 v3).val,v4.val] i3)))) (@total_sym36 (@F.sym44) (@total_sym44).2).2).2, z6⟩, noMore⟩)
  (fun _v0 v1 _v2 v3 v4 _g1 entry before _prior => by
    have i3 : (@F.spec_function_proto_bind_length_3_2 (@F.ret_2 .t_int v1 v3) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.ret_2 .t_int v1 v3).val,v4.val] := projected (k:="spec_function_proto_bind_length_3") (xs:=[(@F.ret_2 .t_int v1 v3).val,v4.val]) r761 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_ret_2 .t_int v1 v3 (first (inputs "spec_function_proto_bind_length_3" [(@F.ret_2 .t_int v1 v3).val,v4.val] i3)) z3.1
    have z5 : Free (@F.sym36 (@F.sym43 v3 (@F.length_1 .t_value v4))).val := bounded_int (@F.sym36 (@F.sym43 v3 (@F.length_1 .t_value v4))) (SiteModel.Rep.clean (keepInt (@F.sym43 v3 (@F.length_1 .t_value v4)) (minusRep v3 (@F.length_1 .t_value v4) (Stored.integerFits v3 (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "spec_function_proto_bind_length_3" [(@F.ret_2 .t_int v1 v3).val,v4.val] i3)))))) (widthRep v4 (first (rest (inputs "spec_function_proto_bind_length_3" [(@F.ret_2 .t_int v1 v3).val,v4.val] i3)))))))
    have z6 : Free (@F.ret_2 .t_int v1 (@F.sym36 (@F.sym43 v3 (@F.length_1 .t_value v4)))).val := @make_ret_2 .t_int v1 (@F.sym36 (@F.sym43 v3 (@F.length_1 .t_value v4))) z4.1 z5
    exact ⟨⟨(@total_ret_2 .t_int v1 (@F.sym36 (@F.sym43 v3 (@F.length_1 .t_value v4))) (first (inputs "ret" [v1.val,v3.val] (first (inputs "spec_function_proto_bind_length_3" [(@F.ret_2 .t_int v1 v3).val,v4.val] i3)))) (SiteModel.Rep.clean (keepInt (@F.sym43 v3 (@F.length_1 .t_value v4)) (minusRep v3 (@F.length_1 .t_value v4) (Stored.integerFits v3 (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "spec_function_proto_bind_length_3" [(@F.ret_2 .t_int v1 v3).val,v4.val] i3)))))) (widthRep v4 (first (rest (inputs "spec_function_proto_bind_length_3" [(@F.ret_2 .t_int v1 v3).val,v4.val] i3)))))))).2, z6⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_vtsfj_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_call_array_proto_join_vtsfj") (xs:=[v2.val,v3.val]) r563 i3 before.2.2
    have z4 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 v3)).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 v3)) (SiteModel.Rep.clean (primNumber (@F.JsNumber_of_int_1 v3) (numberOfInt v3 (Stored.integerFits v3 (first (rest (inputs "spec_call_array_proto_join_vtsfj" [v2.val,v3.val] i3)))))))
    have z5 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3)) z4
    have z6 : Free (@F.spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3)))).val := assembled (k:="spec_to_string") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3))).val]) r898 ⟨z5, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_string_1 v3) v4) := ⟨⟨i1, i2, (@total_spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3))) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v3)) (primNumber (@F.JsNumber_of_int_1 v3) (numberOfInt v3 (Stored.integerFits v3 (first (rest (inputs "spec_call_array_proto_join_vtsfj" [v2.val,v3.val] i3))))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z9 : Free v4.val := (firstChild prior h1).2
    have z10 : Free (@F.spec_call_array_proto_join_vtsfj_1_2 v2 v4).val := assembled (k:="spec_call_array_proto_join_vtsfj_1") (xs:=[v2.val,v4.val]) r564 ⟨z3.1, z9, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_call_array_proto_join_vtsfj_1_2 v2 v4) v5) := ⟨⟨i1, i2, (@total_spec_call_array_proto_join_vtsfj_1_2 v2 v4 (Witness.total v2 rfl) d1).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z13 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_vtsfj_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] := projected (k:="spec_call_array_proto_join_vtsfj_1") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val]) r564 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (first (rest (inputs "spec_call_array_proto_join_vtsfj_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))) z3.2.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))) z4.2.1
    have z6 : FreeList [(@F.value_prim_1 (@F.prim_string_1 v4)).val] := @expose_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))) z5.1
    have z7 : FreeList [(@F.prim_string_1 v4).val] := @expose_value_prim_1 (@F.prim_string_1 v4) (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))) z6.1
    have z8 : FreeList [v4.val] := @expose_prim_string_1 v4 (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))))) z7.1
    have z9 : Free (@F.spec_object_get_2 v3 v4).val := assembled (k:="spec_object_get") (xs:=[v3.val,v4.val]) r828 ⟨z3.1, z8.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_get_2 v3 v4) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_object_get_2 v3 v4 (Witness.total v3 rfl) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))))))).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z12 : Free v5.val := (firstChild prior h1).2
    have z13 : Free (@F.spec_call_array_proto_join_vtsfj_2_2 v3 v5).val := assembled (k:="spec_call_array_proto_join_vtsfj_2") (xs:=[v3.val,v5.val]) r565 ⟨z3.1, z12, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_call_array_proto_join_vtsfj_2_2 v3 v5) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_call_array_proto_join_vtsfj_2_2 v3 v5 (Witness.total v3 rfl) d1).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z16 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z16⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _g1 entry before _prior => by
    have i3 : (@F.spec_call_array_proto_join_vtsfj_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] := projected (k:="spec_call_array_proto_join_vtsfj_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val]) r565 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (rest (inputs "spec_call_array_proto_join_vtsfj_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))) z3.2.1
    have z7 : Free (@F.lit1).val := bounded_string (@F.lit1) (@total_lit1).2
    have z8 : Free (@F.ret_2 .t_string v1 (@F.lit1)).val := @make_ret_2 .t_string v1 (@F.lit1) z4.1 z7
    exact ⟨⟨(@total_ret_2 .t_string v1 (@F.lit1) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))) (@total_lit1).2).2, z8⟩, noMore⟩)
  step

theorem transferFamily39 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family39 cfg g xs) : Transfer g xs :=
  Execution.Family39.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_join_vtsfj_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] := projected (k:="spec_call_array_proto_join_vtsfj_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val]) r565 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (rest (inputs "spec_call_array_proto_join_vtsfj_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))) z3.2.1
    have z5 : FreeList [(@F.resvalue_value_1 v4).val] := @expose_res_normal_1 (@F.resvalue_value_1 v4) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))) z4.2.1
    have z6 : FreeList [v4.val] := @expose_resvalue_value_1 v4 (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))))) z5.1
    have z7 : Free (@F.spec_to_string_1 v4).val := assembled (k:="spec_to_string") (xs:=[v4.val]) r898 ⟨z6.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_to_string_1 v4) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))), i2, (@total_spec_to_string_1 v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z10 : Free v5.val := (firstChild prior h2).2
    have z11 : Free (@F.spec_call_array_proto_join_vtsfj_3_1 v5).val := assembled (k:="spec_call_array_proto_join_vtsfj_3") (xs:=[v5.val]) r566 ⟨z10, trivial⟩
    have h3 : Ready (.spec v1 v2 (F.spec_call_array_proto_join_vtsfj_3_1 v5) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_vtsfj_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))), i2, (@total_spec_call_array_proto_join_vtsfj_3_1 v5 d2).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d3 : v6.val.ok = true := (later prior h3).1
    have z14 : Free v6.val := (later prior h3).2
    exact ⟨⟨d3, z14⟩, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 _v3 v4 entry before _prior => by
    have i3 : (@F.spec_call_array_proto_join_vtsfj_3_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] := projected (k:="spec_call_array_proto_join_vtsfj_3") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val]) r566 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (first (inputs "spec_call_array_proto_join_vtsfj_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)) z3.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_array_proto_join_vtsfj_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))) z4.2.1
    have z6 : FreeList [(@F.value_prim_1 (@F.prim_string_1 v4)).val] := @expose_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_array_proto_join_vtsfj_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))) z5.1
    have z7 : FreeList [(@F.prim_string_1 v4).val] := @expose_value_prim_1 (@F.prim_string_1 v4) (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_array_proto_join_vtsfj_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))) z6.1
    have z8 : FreeList [v4.val] := @expose_prim_string_1 v4 (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_array_proto_join_vtsfj_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))) z7.1
    have z9 : Free (@F.ret_2 .t_string v1 v4).val := @make_ret_2 .t_string v1 v4 z4.1 z8.1
    exact ⟨⟨(@total_ret_2 .t_string v1 v4 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_array_proto_join_vtsfj_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_array_proto_join_vtsfj_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))))))).2, z9⟩, noMore⟩)
  step

end JsProof.JSCert.Typed.NoSymbols
