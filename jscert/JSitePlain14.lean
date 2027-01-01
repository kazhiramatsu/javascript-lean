import JSitePlainTransfer

namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total Total.Site Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily14 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family14 cfg g xs) : Transfer g xs :=
  Execution.Family14.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z3 : FreeList [(@F.builtin_default_value_default_0).val,v2.val,v3.val] := projected (k:="spec_object_default_value_1") (xs:=[(@F.builtin_default_value_default_0).val,v2.val,v3.val]) r781 (@total_spec_object_default_value_1_3 (@F.builtin_default_value_default_0) v2 v3 (@total_builtin_default_value_default_0).2 (Witness.total v2 rfl) (Witness.total v3 rfl)).2 before.2.2
    have z4 : Free (@F.preftype_number_0).val := bounded_preftype (@F.preftype_number_0) (@total_preftype_number_0).2
    have z5 : Free (@F.unsome_default_2 .t_preftype (@F.preftype_number_0) v3).val := @make_unsome_default_2 .t_preftype (@F.preftype_number_0) v3 z4 z3.2.2.1
    have z6 : Free v4.val := moved g1 z5
    have z7 : Free (@F.other_preftypes_1 v4).val := bounded_preftype (@F.other_preftypes_1 v4) (@total_other_preftypes_1 v4 (Witness.total v4 rfl)).2
    have z8 : Free (@F.spec_object_default_value_2_3 v2 v4 (@F.other_preftypes_1 v4)).val := assembled (k:="spec_object_default_value_2") (xs:=[v2.val,v4.val,(@F.other_preftypes_1 v4).val]) r782 ⟨z3.2.1, z6, z7, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_default_value_2_3 v2 v4 (F.other_preftypes_1 v4)) v5) := ⟨⟨i1, i2, (@total_spec_object_default_value_2_3 v2 v4 (@F.other_preftypes_1 v4) (Witness.total v2 rfl) (Witness.total v4 rfl) (@total_other_preftypes_1 v4 (Witness.total v4 rfl)).2).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z11 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z11⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z3 : FreeList [v2.val,v3.val,v4.val] := projected (k:="spec_object_default_value_2") (xs:=[v2.val,v3.val,v4.val]) r782 (@total_spec_object_default_value_2_3 v2 v3 v4 (Witness.total v2 rfl) (Witness.total v3 rfl) (Witness.total v4 rfl)).2 before.2.2
    have z4 : Free (@F.method_of_preftype_1 v3).val := bounded_string (@F.method_of_preftype_1 v3) (@total_method_of_preftype_1 v3 (Witness.total v3 rfl)).2
    have z5 : Free (@F.spec_object_default_value_3_2 v2 v4).val := assembled (k:="spec_object_default_value_3") (xs:=[v2.val,v4.val]) r783 ⟨z3.1, z3.2.2.1, trivial⟩
    have z6 : Free (@F.spec_object_default_value_sub_1_3 v2 (@F.method_of_preftype_1 v3) (@F.spec_object_default_value_3_2 v2 v4)).val := assembled (k:="spec_object_default_value_sub_1") (xs:=[v2.val,(@F.method_of_preftype_1 v3).val,(@F.spec_object_default_value_3_2 v2 v4).val]) r785 ⟨z3.1, z4, z5, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_default_value_sub_1_3 v2 (F.method_of_preftype_1 v3) (F.spec_object_default_value_3_2 v2 v4)) v5) := ⟨⟨i1, i2, (@total_spec_object_default_value_sub_1_3 v2 (@F.method_of_preftype_1 v3) (@F.spec_object_default_value_3_2 v2 v4) (Witness.total v2 rfl) (@total_method_of_preftype_1 v3 (Witness.total v3 rfl)).2 (@total_spec_object_default_value_3_2 v2 v4 (Witness.total v2 rfl) (Witness.total v4 rfl)).2).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z9 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_object_default_value_3") (xs:=[v2.val,v3.val]) r783 (@total_spec_object_default_value_3_2 v2 v3 (Witness.total v2 rfl) (Witness.total v3 rfl)).2 before.2.2
    have z4 : Free (@F.method_of_preftype_1 v3).val := bounded_string (@F.method_of_preftype_1 v3) (@total_method_of_preftype_1 v3 (Witness.total v3 rfl)).2
    have z5 : Free (@F.spec_object_default_value_4_0).val := assembled (k:="spec_object_default_value_4") (xs:=[]) r784 trivial
    have z6 : Free (@F.spec_object_default_value_sub_1_3 v2 (@F.method_of_preftype_1 v3) (@F.spec_object_default_value_4_0)).val := assembled (k:="spec_object_default_value_sub_1") (xs:=[v2.val,(@F.method_of_preftype_1 v3).val,(@F.spec_object_default_value_4_0).val]) r785 ⟨z3.1, z4, z5, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_default_value_sub_1_3 v2 (F.method_of_preftype_1 v3) (F.spec_object_default_value_4_0)) v4) := ⟨⟨i1, i2, (@total_spec_object_default_value_sub_1_3 v2 (@F.method_of_preftype_1 v3) (@F.spec_object_default_value_4_0) (Witness.total v2 rfl) (@total_method_of_preftype_1 v3 (Witness.total v3 rfl)).2 (@total_spec_object_default_value_4_0).2).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z9 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 v1 v2 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z3 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z4 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z3, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v2) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v2.val.ok = true := (firstChild prior h1).1
    have z7 : Free v2.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_default_value_sub_1_3 v3 v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val] := projected (k:="spec_object_default_value_sub_1") (xs:=[v3.val,v4.val,v5.val]) r785 i3 before.2.2
    have z4 : Free (@F.spec_object_get_2 v3 v4).val := assembled (k:="spec_object_get") (xs:=[v3.val,v4.val]) r828 ⟨z3.1, z3.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_get_2 v3 v4) v0) := ⟨⟨i1, i2, (@total_spec_object_get_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "spec_object_default_value_sub_1" [v3.val,v4.val,v5.val] i3)))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v0.val.ok = true := (firstChild prior h1).1
    have z7 : Free v0.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_object_default_value_sub_2_3 v3 v0 v5).val := assembled (k:="spec_object_default_value_sub_2") (xs:=[v3.val,v0.val,v5.val]) r786 ⟨z3.1, z7, z3.2.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_object_default_value_sub_2_3 v3 v0 v5) v6) := ⟨⟨i1, i2, (@total_spec_object_default_value_sub_2_3 v3 v0 v5 (Witness.total v3 rfl) d1 (first (rest (rest (inputs "spec_object_default_value_sub_1" [v3.val,v4.val,v5.val] i3))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z11 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_default_value_sub_2_3 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v5).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v5.val] := projected (k:="spec_object_default_value_sub_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v5.val]) r786 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (rest (inputs "spec_object_default_value_sub_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v5.val] i3))) z3.2.1
    have h2 : Ready (.expr v1 v2 v5 v6) := ⟨⟨(first (inputs "callable" [v1.val,v4.val,(@F.None_0 .t_call).val] (positive g1))), i2, (first (rest (rest (inputs "spec_object_default_value_sub_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v5.val] i3))))⟩, ⟨z4.1, before.2.1, z3.2.2.1⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z10 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 _g2 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_default_value_sub_2_3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))) v6).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val,v6.val] := projected (k:="spec_object_default_value_sub_2") (xs:=[v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val,v6.val]) r786 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (first (rest (inputs "spec_object_default_value_sub_2" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val,v6.val] i3))) z3.2.1
    have z10 : Free v3.val := bounded_object_loc v3 (Witness.total v3 rfl)
    have z11 : Free (@F.value_object_1 v4).val := @make_value_object_1 v4 z3.1
    have z12 : Free (@F.nil_0 .t_value).val := @make_nil_0 .t_value
    have z13 : Free (@F.spec_call_3 v3 (@F.value_object_1 v4) (@F.nil_0 .t_value)).val := assembled (k:="spec_call") (xs:=[v3.val,(@F.value_object_1 v4).val,(@F.nil_0 .t_value).val]) r543 ⟨z10, z11, z12, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.spec_call_3 v3 v4 (F.nil_0)) v9) := ⟨⟨(first (inputs "callable" [v1.val,v5.val,(@F.Some_1 .t_call v8).val] (positive g1))), i2, (@total_spec_call_3 v3 (@F.value_object_1 v4) (@F.nil_0 .t_value) (Witness.total v3 rfl) (@total_value_object_1 v4 (Witness.total v4 rfl)).2 (@total_nil_0 .t_value).2).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d3 : v9.val.ok = true := (firstChild prior h3).1
    have z16 : Free v9.val := (firstChild prior h3).2
    have z17 : Free (@F.spec_object_default_value_sub_3_2 v9 v6).val := assembled (k:="spec_object_default_value_sub_3") (xs:=[v9.val,v6.val]) r787 ⟨z16, z3.2.2.1, trivial⟩
    have h4 : Ready (.expr v1 v2 (F.spec_object_default_value_sub_3_2 v9 v6) v7) := ⟨⟨(first (inputs "callable" [v1.val,v5.val,(@F.Some_1 .t_call v8).val] (positive g1))), i2, (@total_spec_object_default_value_sub_3_2 v9 v6 d3 (first (rest (rest (inputs "spec_object_default_value_sub_2" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val,v6.val] i3))))).2⟩, ⟨z4.1, before.2.1, z17⟩⟩
    have d4 : v7.val.ok = true := (later prior h4).1
    have z20 : Free v7.val := (later prior h4).2
    exact ⟨⟨d4, z20⟩, twoMore h3 h4⟩)
  (fun _v0 v1 _v2 v3 v4 entry before _prior => by
    have i3 : (@F.spec_object_default_value_sub_3_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v4)))) v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v4)))).val,v3.val] := projected (k:="spec_object_default_value_sub_3") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v4)))).val,v3.val]) r787 i3 before.2.2
    exact ⟨⟨(first (inputs "spec_object_default_value_sub_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v4)))).val,v3.val] i3)), z3.1⟩, noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_default_value_sub_3_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] := projected (k:="spec_object_default_value_sub_3") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val]) r787 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "spec_object_default_value_sub_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)) z3.1
    have h1 : Ready (.expr v1 v2 v4 v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_object_default_value_sub_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))), i2, (first (rest (inputs "spec_object_default_value_sub_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))⟩, ⟨z4.1, before.2.1, z3.2.1⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z9 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 v3 v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.builtin_define_own_prop_default_0).val,v2.val,v3.val,v4.val,v5.val] := projected (k:="spec_object_define_own_prop_1") (xs:=[(@F.builtin_define_own_prop_default_0).val,v2.val,v3.val,v4.val,v5.val]) r789 i3 before.2.2
    have z4 : Free (@F.spec_object_get_own_prop_2 v2 v3).val := assembled (k:="spec_object_get_own_prop") (xs:=[v2.val,v3.val]) r832 ⟨z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v7) := ⟨⟨i1, i2, (@total_spec_object_get_own_prop_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_define_own_prop_1" [(@F.builtin_define_own_prop_default_0).val,v2.val,v3.val,v4.val,v5.val] i3))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z7 : Free v7.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_object_define_own_prop_2_5 v2 v3 v4 v5 v7).val := assembled (k:="spec_object_define_own_prop_2") (xs:=[v2.val,v3.val,v4.val,v5.val,v7.val]) r790 ⟨z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z7, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_2_5 v2 v3 v4 v5 v7) v6) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_2_5 v2 v3 v4 v5 v7 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_define_own_prop_1" [(@F.builtin_define_own_prop_default_0).val,v2.val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_1" [(@F.builtin_define_own_prop_default_0).val,v2.val,v3.val,v4.val,v5.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_1" [(@F.builtin_define_own_prop_default_0).val,v2.val,v3.val,v4.val,v5.val] i3)))))) d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z11 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_2_5 v3 v4 v5 v6 (@F.ret_2 .t_full_descriptor v1 v7)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v1 v7).val] := projected (k:="spec_object_define_own_prop_2") (xs:=[v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v1 v7).val]) r790 i3 before.2.2
    have z4 : FreeList [v1.val,v7.val] := @expose_ret_2 .t_full_descriptor v1 v7 (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_2" [v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v1 v7).val] i3)))))) z3.2.2.2.2.1
    have z5 : Free v8.val := bounded_bool v8 (first (rest (rest (inputs "object_extensible" [v1.val,v3.val,v8.val] (positive g1)))))
    have z6 : Free (@F.spec_object_define_own_prop_3_6 v3 v4 v5 v6 v7 v8).val := assembled (k:="spec_object_define_own_prop_3") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val]) r791 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z4.2.1, z5, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_3_6 v3 v4 v5 v6 v7 v8) v9) := ⟨⟨(first (inputs "object_extensible" [v1.val,v3.val,v8.val] (positive g1))), i2, (@total_spec_object_define_own_prop_3_6 v3 v4 v5 v6 v7 v8 (Witness.total v3 rfl) (first (rest (inputs "spec_object_define_own_prop_2" [v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v1 v7).val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_2" [v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v1 v7).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_2" [v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v1 v7).val] i3))))) (first (rest (inputs "ret" [v1.val,v7.val] (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_2" [v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v1 v7).val] i3))))))))) (first (rest (rest (inputs "object_extensible" [v1.val,v3.val,v8.val] (positive g1)))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d2 : v9.val.ok = true := (firstChild prior h2).1
    have z9 : Free v9.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_3_6 v2 v3 v4 v5 (@F.full_descriptor_undef_0) (@F.false_0)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,(@F.full_descriptor_undef_0).val,(@F.false_0).val] := projected (k:="spec_object_define_own_prop_3") (xs:=[v2.val,v3.val,v4.val,v5.val,(@F.full_descriptor_undef_0).val,(@F.false_0).val]) r791 i3 before.2.2
    have z4 : Free (@F.spec_object_define_own_prop_reject_1 v5).val := assembled (k:="spec_object_define_own_prop_reject") (xs:=[v5.val]) r823 ⟨z3.2.2.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v5) v6) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_reject_1 v5 (first (rest (rest (rest (inputs "spec_object_define_own_prop_3" [v2.val,v3.val,v4.val,v5.val,(@F.full_descriptor_undef_0).val,(@F.false_0).val] i3)))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z7 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 g1 g2 entry before _prior => by
    have i3 : (@F.spec_object_define_own_prop_3_6 v2 v3 v4 v5 (@F.full_descriptor_undef_0) (@F.true_0)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,(@F.full_descriptor_undef_0).val,(@F.true_0).val] := projected (k:="spec_object_define_own_prop_3") (xs:=[v2.val,v3.val,v4.val,v5.val,(@F.full_descriptor_undef_0).val,(@F.true_0).val]) r791 i3 before.2.2
    have z4 : Free (@F.attributes_data_of_descriptor_1 v4).val := @make_attributes_data_of_descriptor_1 v4 (by obtain ⟨w_0_0, w_0_1⟩ := shapeDesc v4 (Stored.fieldsFits v4 (first (rest (rest (inputs "spec_object_define_own_prop_3" [v2.val,v3.val,v4.val,v5.val,(@F.full_descriptor_undef_0).val,(@F.true_0).val] i3))))); exact (@total_attributes_data_of_descriptor_1 v4 (first (rest (rest (inputs "spec_object_define_own_prop_3" [v2.val,v3.val,v4.val,v5.val,(@F.full_descriptor_undef_0).val,(@F.true_0).val] i3)))) w_0_0 w_0_1).2) z3.2.2.1
    have z5 : Free (@F.attributes_data_of_1 (@F.attributes_data_of_descriptor_1 v4)).val := @make_attributes_data_of_1 (@F.attributes_data_of_descriptor_1 v4) z4
    have z6 : Free (@F.attributes_accessor_of_descriptor_1 v4).val := bounded_attributes_accessor (@F.attributes_accessor_of_descriptor_1 v4) (by obtain ⟨w_0_0, w_0_1⟩ := shapeDesc v4 (Stored.fieldsFits v4 (first (rest (rest (inputs "spec_object_define_own_prop_3" [v2.val,v3.val,v4.val,v5.val,(@F.full_descriptor_undef_0).val,(@F.true_0).val] i3))))); exact (@total_attributes_accessor_of_descriptor_1 v4 (first (rest (rest (inputs "spec_object_define_own_prop_3" [v2.val,v3.val,v4.val,v5.val,(@F.full_descriptor_undef_0).val,(@F.true_0).val] i3)))) w_0_0 w_0_1).2)
    have z7 : Free (@F.attributes_accessor_of_1 (@F.attributes_accessor_of_descriptor_1 v4)).val := @make_attributes_accessor_of_1 (@F.attributes_accessor_of_descriptor_1 v4) z6
    have z8 : Free (choose (α := E .t_attributes) ((holds (F.descriptor_is_generic_1 v4)) ∨ (holds (F.descriptor_is_data_1 v4))) (F.attributes_data_of_descriptor_1 v4) (F.attributes_accessor_of_descriptor_1 v4)).val := eitherFree ((holds (F.descriptor_is_generic_1 v4)) ∨ (holds (F.descriptor_is_data_1 v4))) (@F.attributes_data_of_1 (@F.attributes_data_of_descriptor_1 v4)) (@F.attributes_accessor_of_1 (@F.attributes_accessor_of_descriptor_1 v4)) z5 z7
    have z9 : Free v6.val := moved g1 z8
    have z10 : Free v7.val := written v0 v2 v3 v6 v7 g2 before.1 z9
    have z11 : Free (@F.prim_bool_1 (@F.true_0)).val := bounded_prim (@F.prim_bool_1 (@F.true_0)) (@total_prim_bool_1 (@F.true_0) (@total_true_0).2).2
    have z12 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.true_0)) z11
    have z13 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) z12
    have z14 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) z13
    have z15 : Free (@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val := @make_out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) z10 z14
    exact ⟨⟨(@total_out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v2.val,v3.val,v6.val,v7.val] (positive g2))))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, z15⟩, noMore⟩)
  (fun v0 _v1 _v2 _v3 _v4 _v5 _v6 _v7 _g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z5 : Free (@F.prim_bool_1 (@F.true_0)).val := bounded_prim (@F.prim_bool_1 (@F.true_0)) (@total_prim_bool_1 (@F.true_0) (@total_true_0).2).2
    have z6 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.true_0)) z5
    have z7 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) z7
    have z9 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) before.1 z8
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, z9⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_3_6 v2 v3 v5 v6 (@F.full_descriptor_some_1 v4) v8).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v5.val,v6.val,(@F.full_descriptor_some_1 v4).val,v8.val] := projected (k:="spec_object_define_own_prop_3") (xs:=[v2.val,v3.val,v5.val,v6.val,(@F.full_descriptor_some_1 v4).val,v8.val]) r791 i3 before.2.2
    have z4 : FreeList [v4.val] := @expose_full_descriptor_some_1 v4 (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_3" [v2.val,v3.val,v5.val,v6.val,(@F.full_descriptor_some_1 v4).val,v8.val] i3)))))) z3.2.2.2.2.1
    have z5 : Free (@F.spec_object_define_own_prop_4_5 v2 v3 v4 v5 v6).val := assembled (k:="spec_object_define_own_prop_4") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r792 ⟨z3.1, z3.2.1, z4.1, z3.2.2.1, z3.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_4_5 v2 v3 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_4_5 v2 v3 v4 v5 v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_3" [v2.val,v3.val,v5.val,v6.val,(@F.full_descriptor_some_1 v4).val,v8.val] i3))) (first (inputs "full_descriptor_some" [v4.val] (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_3" [v2.val,v3.val,v5.val,v6.val,(@F.full_descriptor_some_1 v4).val,v8.val] i3)))))))) (first (rest (rest (inputs "spec_object_define_own_prop_3" [v2.val,v3.val,v5.val,v6.val,(@F.full_descriptor_some_1 v4).val,v8.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_3" [v2.val,v3.val,v5.val,v6.val,(@F.full_descriptor_some_1 v4).val,v8.val] i3)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z8 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_4_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="spec_object_define_own_prop_4") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r792 i3 before.2.2
    have z4 : Free (@F.spec_object_define_own_prop_reject_1 v6).val := assembled (k:="spec_object_define_own_prop_reject") (xs:=[v6.val]) r823 ⟨z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_reject_1 v6 (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z7 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z7⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_4_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="spec_object_define_own_prop_4") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r792 i3 before.2.2
    have z4 : Free (@F.spec_object_define_own_prop_5_5 v2 v3 v4 v5 v6).val := assembled (k:="spec_object_define_own_prop_5") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r793 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_5_5 v2 v3 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_5_5 v2 v3 v4 v5 v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z7 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z7⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_5_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="spec_object_define_own_prop_5") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r793 i3 before.2.2
    have z4 : Free (@F.spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6).val := assembled (k:="spec_object_define_own_prop_write") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r824 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (inputs "descriptor_is_generic" [v5.val] (positive g1))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z7 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z7⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _gextra1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_5_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="spec_object_define_own_prop_5") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r793 i3 before.2.2
    have z4 : Free (@F.spec_object_define_own_prop_6a_5 v2 v3 v4 v5 v6).val := assembled (k:="spec_object_define_own_prop_6a") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r794 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_6a_5 v2 v3 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_6a_5 v2 v3 v4 v5 v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z7 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z7⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_6a_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="spec_object_define_own_prop_6a") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r794 i3 before.2.2
    have z6 : Free (@F.spec_object_define_own_prop_reject_1 v6).val := assembled (k:="spec_object_define_own_prop_reject") (xs:=[v6.val]) r823 ⟨z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_reject_1 v6 (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_6a" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z9 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 g2 g3 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_6a_5 v3 v4 v5 v7 v8).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,v7.val,v8.val] := projected (k:="spec_object_define_own_prop_6a") (xs:=[v3.val,v4.val,v5.val,v7.val,v8.val]) r794 i3 before.2.2
    have z4 : Free v6.val := swapFree v5 v6 (first (inputs "attributes_configurable" [v5.val] (transfer g1 (@total_true_0).2))) g2
    have z7 : Free v1.val := written v0 v3 v4 v6 v1 g3 before.1 z4
    have z8 : Free (@F.spec_object_define_own_prop_write_5 v3 v4 v6 v7 v8).val := assembled (k:="spec_object_define_own_prop_write") (xs:=[v3.val,v4.val,v6.val,v7.val,v8.val]) r824 ⟨z3.1, z3.2.1, z4, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h4 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_write_5 v3 v4 v6 v7 v8) v9) := ⟨⟨(first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,v4.val,v6.val,v1.val] (positive g3))))))), i2, (@total_spec_object_define_own_prop_write_5 v3 v4 v6 v7 v8 (Witness.total v3 rfl) (first (rest (rest (inputs "object_set_property" [v0.val,v3.val,v4.val,v6.val,v1.val] (positive g3))))) (first (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,v4.val,v6.val,v1.val] (positive g3)))))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_6a" [v3.val,v4.val,v5.val,v7.val,v8.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_6a" [v3.val,v4.val,v5.val,v7.val,v8.val] i3))))))).2⟩, ⟨z7, before.2.1, z8⟩⟩
    have d4 : v9.val.ok = true := (firstChild prior h4).1
    have z11 : Free v9.val := (firstChild prior h4).2
    exact ⟨⟨d4, z11⟩, oneMore h4⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_5_5 v2 v3 (@F.attributes_data_of_1 v4) v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val] := projected (k:="spec_object_define_own_prop_5") (xs:=[v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val]) r793 i3 before.2.2
    have z5 : Free (@F.spec_object_define_own_prop_6b_5 v2 v3 (@F.attributes_data_of_1 v4) v5 v6).val := assembled (k:="spec_object_define_own_prop_6b") (xs:=[v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val]) r795 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_6b_5 v2 v3 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_6b_5 v2 v3 (@F.attributes_data_of_1 v4) v5 v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val] i3)))) (first (inputs "descriptor_is_data" [v5.val] (positive g1))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z8 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_6b_5 v2 v3 (@F.attributes_data_of_1 v4) v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val] := projected (k:="spec_object_define_own_prop_6b") (xs:=[v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val]) r795 i3 before.2.2
    have z5 : Free (@F.spec_object_define_own_prop_reject_1 v6).val := assembled (k:="spec_object_define_own_prop_reject") (xs:=[v6.val]) r823 ⟨z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_reject_1 v6 (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_6b" [v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z8 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_6b_5 v2 v3 (@F.attributes_data_of_1 v4) v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val] := projected (k:="spec_object_define_own_prop_6b") (xs:=[v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val]) r795 i3 before.2.2
    have z5 : Free (@F.spec_object_define_own_prop_write_5 v2 v3 (@F.attributes_data_of_1 v4) v5 v6).val := assembled (k:="spec_object_define_own_prop_write") (xs:=[v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val]) r824 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_write_5 v2 v3 (@F.attributes_data_of_1 v4) v5 v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_6b" [v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_6b" [v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_6b" [v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_6b" [v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z8 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  step

theorem transferFamily15 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family15 cfg g xs) : Transfer g xs :=
  Execution.Family15.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_5_5 v2 v3 (@F.attributes_accessor_of_1 v4) v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val] := projected (k:="spec_object_define_own_prop_5") (xs:=[v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val]) r793 i3 before.2.2
    have z4 : Free (@F.spec_object_define_own_prop_6c_5 v2 v3 (@F.attributes_accessor_of_1 v4) v5 v6).val := assembled (k:="spec_object_define_own_prop_6c") (xs:=[v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val]) r796 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_6c_5 v2 v3 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_6c_5 v2 v3 (@F.attributes_accessor_of_1 v4) v5 v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val] i3)))) (first (inputs "descriptor_is_accessor" [v5.val] (positive g1))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_5" [v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z7 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z7⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_6c_5 v2 v3 (@F.attributes_accessor_of_1 v4) v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val] := projected (k:="spec_object_define_own_prop_6c") (xs:=[v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val]) r796 i3 before.2.2
    have z4 : Free (@F.spec_object_define_own_prop_reject_1 v6).val := assembled (k:="spec_object_define_own_prop_reject") (xs:=[v6.val]) r823 ⟨z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_reject_1 v6 (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_6c" [v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z7 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z7⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_6c_5 v2 v3 (@F.attributes_accessor_of_1 v4) v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val] := projected (k:="spec_object_define_own_prop_6c") (xs:=[v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val]) r796 i3 before.2.2
    have z4 : Free (@F.spec_object_define_own_prop_write_5 v2 v3 (@F.attributes_accessor_of_1 v4) v5 v6).val := assembled (k:="spec_object_define_own_prop_write") (xs:=[v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val]) r824 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_write_5 v2 v3 (@F.attributes_accessor_of_1 v4) v5 v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_6c" [v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_6c" [v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_6c" [v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_6c" [v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z7 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z7⟩, oneMore h2⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 v8 g1 g2 entry before _prior => by
    have i3 : (@F.spec_object_define_own_prop_write_5 v3 v4 v5 v6 v7).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,v6.val,v7.val] := projected (k:="spec_object_define_own_prop_write") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val]) r824 i3 before.2.2
    have z4 : Free (@F.attributes_update_2 v5 v6).val := @make_attributes_update_2 v5 v6 (transfer g1.symm (first (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,v4.val,v8.val,v1.val] (positive g2))))))) z3.2.2.1 z3.2.2.2.1
    have z5 : Free v8.val := moved g1 z4
    have z6 : Free v1.val := written v0 v3 v4 v8 v1 g2 before.1 z5
    have z7 : Free (@F.prim_bool_1 (@F.true_0)).val := bounded_prim (@F.prim_bool_1 (@F.true_0)) (@total_prim_bool_1 (@F.true_0) (@total_true_0).2).2
    have z8 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.true_0)) z7
    have z9 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) z8
    have z10 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) z9
    have z11 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) z6 z10
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,v4.val,v8.val,v1.val] (positive g2))))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, z11⟩, noMore⟩)
  (fun v0 v1 v2 v3 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_reject_1 v2).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val] := projected (k:="spec_object_define_own_prop_reject") (xs:=[v2.val]) r823 i3 before.2.2
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.prim_bool_1 (@F.false_0)).val := bounded_prim (@F.prim_bool_1 (@F.false_0)) (SiteModel.Rep.clean (primBool (@F.false_0) (noRep)))
    have z6 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.false_0)) z5
    have z7 : Free (@F.spec_error_or_cst_3 v2 (@F.native_error_type_0) (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val := assembled (k:="spec_error_or_cst") (xs:=[v2.val,(@F.native_error_type_0).val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val]) r720 ⟨z3.1, z4, z6, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_error_or_cst_3 v2 (F.native_error_type_0) (F.false_0)) v3) := ⟨⟨i1, i2, (@total_spec_error_or_cst_3 v2 (@F.native_error_type_0) (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (first (inputs "spec_object_define_own_prop_reject" [v2.val] i3)) (@total_native_error_type_0).2 (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z10 : Free v3.val := (firstChild prior h1).2
    exact ⟨⟨d1, z10⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_array_0) v2 v4 v3 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.builtin_define_own_prop_array_0).val,v2.val,v4.val,v3.val,v5.val] := projected (k:="spec_object_define_own_prop_1") (xs:=[(@F.builtin_define_own_prop_array_0).val,v2.val,v4.val,v3.val,v5.val]) r789 i3 before.2.2
    have z4 : Free (@F.lit27).val := bounded_string (@F.lit27) (@total_lit27).2
    have z5 : Free (@F.spec_object_get_own_prop_2 v2 (@F.lit27)).val := assembled (k:="spec_object_get_own_prop") (xs:=[v2.val,(@F.lit27).val]) r832 ⟨z3.2.1, z4, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 (F.lit27)) v7) := ⟨⟨i1, i2, (@total_spec_object_get_own_prop_2 v2 (@F.lit27) (Witness.total v2 rfl) (@total_lit27).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z8 : Free v7.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_object_define_own_prop_array_2_5 v2 v4 v3 v5 v7).val := assembled (k:="spec_object_define_own_prop_array_2") (xs:=[v2.val,v4.val,v3.val,v5.val,v7.val]) r797 ⟨z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z8, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_array_2_5 v2 v4 v3 v5 v7) v6) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_array_2_5 v2 v4 v3 v5 v7 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_define_own_prop_1" [(@F.builtin_define_own_prop_array_0).val,v2.val,v4.val,v3.val,v5.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_1" [(@F.builtin_define_own_prop_array_0).val,v2.val,v4.val,v3.val,v5.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_1" [(@F.builtin_define_own_prop_array_0).val,v2.val,v4.val,v3.val,v5.val] i3)))))) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z12 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_2_5 v3 v5 v4 v6 (@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] := projected (k:="spec_object_define_own_prop_array_2") (xs:=[v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val]) r797 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] := @expose_specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))))) z3.2.2.2.2.1
    have z5 : FreeList [(@F.attributes_data_of_1 v8).val] := @expose_full_descriptor_some_1 (@F.attributes_data_of_1 v8) (first (rest (inputs "specret_val" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))))))) z4.2.1
    have z6 : FreeList [v8.val] := @expose_attributes_data_of_1 v8 (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v8).val] (first (rest (inputs "specret_val" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))))))))) z5.1
    have z7 : Free (@F.attributes_data_value_1 v8).val := @make_attributes_data_value_1 v8 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeData v8 (Stored.dataFits v8 (first (inputs "attributes_data_of" [v8.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v8).val] (first (rest (inputs "specret_val" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))))))))))))); exact (@total_attributes_data_value_1 v8 (first (inputs "attributes_data_of" [v8.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v8).val] (first (rest (inputs "specret_val" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))))))))))) w_0_0 w_0_1 w_0_2 w_0_3 w_0_4).2) z6.1
    have z8 : Free v9.val := moved g1 z7
    have z9 : Free (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val := @make_descriptor_of_attributes_1 (@F.attributes_data_of_1 v8) (SiteModel.Rep.clean (description (@F.attributes_data_of_1 v8) (Stored.attrFits (@F.attributes_data_of_1 v8) (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v8).val] (first (rest (inputs "specret_val" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))))))))))))) z5.1
    have z10 : Free (@F.spec_object_define_own_prop_array_2_1_6 v3 v5 v4 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9).val := assembled (k:="spec_object_define_own_prop_array_2_1") (xs:=[v3.val,v5.val,v4.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val]) r798 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z9, z8, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_array_2_1_6 v3 v5 v4 v6 v8 v9) v7) := ⟨⟨(first (inputs "specret_val" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))))))), i2, (@total_spec_object_define_own_prop_array_2_1_6 v3 v5 v4 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9 (Witness.total v3 rfl) (first (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))) (SiteModel.Rep.clean (description (@F.attributes_data_of_1 v8) (Stored.attrFits (@F.attributes_data_of_1 v8) (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v8).val] (first (rest (inputs "specret_val" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))))))))))))) (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeData v8 (Stored.dataFits v8 (first (inputs "attributes_data_of" [v8.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v8).val] (first (rest (inputs "specret_val" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))))))))))))); exact (@total_attributes_data_value_1 v8 (first (inputs "attributes_data_of" [v8.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v8).val] (first (rest (inputs "specret_val" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))))))))))) w_0_0 w_0_1 w_0_2 w_0_3 w_0_4).2))).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z13 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z13⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _v7 v8 v9 v10 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_2_1_6 v2 v4 v3 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)) v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v4.val,v3.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v6.val] := projected (k:="spec_object_define_own_prop_array_2_1") (xs:=[v2.val,v4.val,v3.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v6.val]) r798 i3 before.2.2
    have z6 : Free (@F.spec_to_uint32_1 v6).val := assembled (k:="spec_to_uint32") (xs:=[v6.val]) r901 ⟨z3.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_to_uint32_1 v6) v8) := ⟨⟨i1, i2, (@total_spec_to_uint32_1 v6 (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_2_1" [v2.val,v4.val,v3.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v6.val] i3)))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v8.val.ok = true := (firstChild prior h2).1
    have z9 : Free v8.val := (firstChild prior h2).2
    have z10 : Free (@F.spec_object_define_own_prop_array_branch_3_4_6 v2 v4 v3 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)) v8).val := assembled (k:="spec_object_define_own_prop_array_branch_3_4") (xs:=[v2.val,v4.val,v3.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v8.val]) r819 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z9, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_3_4_6 v2 v4 v3 v5 v10 v8) v9) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_array_branch_3_4_6 v2 v4 v3 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)) v8 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_array_2_1" [v2.val,v4.val,v3.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v6.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_2_1" [v2.val,v4.val,v3.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v6.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_2_1" [v2.val,v4.val,v3.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_2_1" [v2.val,v4.val,v3.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v6.val] i3)))))) d2).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d3 : v9.val.ok = true := (later prior h3).1
    have z13 : Free v9.val := (later prior h3).2
    exact ⟨⟨d3, z13⟩, twoMore h2 h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_branch_3_4_6 v2 (@F.lit27) v3 v4 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) (@F.ret_2 .t_int v0 v5)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.lit27).val,v3.val,v4.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,(@F.ret_2 .t_int v0 v5).val] := projected (k:="spec_object_define_own_prop_array_branch_3_4") (xs:=[v2.val,(@F.lit27).val,v3.val,v4.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,(@F.ret_2 .t_int v0 v5).val]) r819 i3 before.2.2
    have z4 : FreeList [v0.val,v5.val] := @expose_ret_2 .t_int v0 v5 (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,(@F.lit27).val,v3.val,v4.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,(@F.ret_2 .t_int v0 v5).val] i3))))))) z3.2.2.2.2.2.1
    have z5 : Free (@F.spec_object_define_own_prop_array_3_5 v2 v3 v4 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) v5).val := assembled (k:="spec_object_define_own_prop_array_3") (xs:=[v2.val,v3.val,v4.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v5.val]) r799 ⟨z3.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z4.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_array_3_5 v2 v3 v4 v7 v5) v6) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_array_3_5 v2 v3 v4 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) v5 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,(@F.lit27).val,v3.val,v4.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,(@F.ret_2 .t_int v0 v5).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,(@F.lit27).val,v3.val,v4.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,(@F.ret_2 .t_int v0 v5).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,(@F.lit27).val,v3.val,v4.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,(@F.ret_2 .t_int v0 v5).val] i3)))))) (first (rest (inputs "ret" [v0.val,v5.val] (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,(@F.lit27).val,v3.val,v4.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,(@F.ret_2 .t_int v0 v5).val] i3))))))))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_branch_3_4_6 v2 v3 v4 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) (@F.ret_2 .t_int v0 v6)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.ret_2 .t_int v0 v6).val] := projected (k:="spec_object_define_own_prop_array_branch_3_4") (xs:=[v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.ret_2 .t_int v0 v6).val]) r819 i3 before.2.2
    have z4 : FreeList [v0.val,v6.val] := @expose_ret_2 .t_int v0 v6 (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.ret_2 .t_int v0 v6).val] i3))))))) z3.2.2.2.2.2.1
    have z5 : Free (@F.spec_object_define_own_prop_array_branch_4_5_6 v2 v3 v4 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v6).val := assembled (k:="spec_object_define_own_prop_array_branch_4_5") (xs:=[v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v6.val]) r820 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z4.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_4_5_6 v2 v3 v4 v5 v8 v6) v7) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_array_branch_4_5_6 v2 v3 v4 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.ret_2 .t_int v0 v6).val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.ret_2 .t_int v0 v6).val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.ret_2 .t_int v0 v6).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.ret_2 .t_int v0 v6).val] i3)))))) (first (rest (inputs "ret" [v0.val,v6.val] (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_3_4" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.ret_2 .t_int v0 v6).val] i3))))))))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z8 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_branch_4_5_6 v2 v3 v4 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v6.val] := projected (k:="spec_object_define_own_prop_array_branch_4_5") (xs:=[v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v6.val]) r820 i3 before.2.2
    have z4 : Free (@F.prim_string_1 v3).val := bounded_prim (@F.prim_string_1 v3) (@total_prim_string_1 v3 (first (rest (inputs "spec_object_define_own_prop_array_branch_4_5" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v6.val] i3)))).2
    have z5 : Free (@F.value_prim_1 (@F.prim_string_1 v3)).val := @make_value_prim_1 (@F.prim_string_1 v3) z4
    have z6 : Free (@F.spec_to_uint32_1 (@F.value_prim_1 (@F.prim_string_1 v3))).val := assembled (k:="spec_to_uint32") (xs:=[(@F.value_prim_1 (@F.prim_string_1 v3)).val]) r901 ⟨z5, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_to_uint32_1 v3) v9) := ⟨⟨i1, i2, (@total_spec_to_uint32_1 (@F.value_prim_1 (@F.prim_string_1 v3)) (@total_value_prim_1 (@F.prim_string_1 v3) (@total_prim_string_1 v3 (first (rest (inputs "spec_object_define_own_prop_array_branch_4_5" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v6.val] i3)))).2).2).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v9.val.ok = true := (firstChild prior h1).1
    have z9 : Free v9.val := (firstChild prior h1).2
    have z10 : Free (@F.spec_object_define_own_prop_array_branch_4_5_a_7 v2 v3 v9 v4 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) v6).val := assembled (k:="spec_object_define_own_prop_array_branch_4_5_a") (xs:=[v2.val,v3.val,v9.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v6.val]) r821 ⟨z3.1, z3.2.1, z9, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_4_5_a_7 v2 v3 v9 v4 v5 v7 v6) v8) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_array_branch_4_5_a_7 v2 v3 v9 v4 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) v6 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_array_branch_4_5" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v6.val] i3))) d1 (first (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v6.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v6.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v6.val] i3)))))))).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v8.val.ok = true := (later prior h2).1
    have z13 : Free v8.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_branch_4_5_a_7 v3 v4 (@F.ret_2 .t_int v1 v5) v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)) v9).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] := projected (k:="spec_object_define_own_prop_array_branch_4_5_a") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val]) r821 i3 before.2.2
    have z4 : FreeList [v1.val,v5.val] := @expose_ret_2 .t_int v1 v5 (first (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3)))) z3.2.2.1
    have z5 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 v5)).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 v5)) (SiteModel.Rep.clean (primNumber (@F.JsNumber_of_int_1 v5) (numberOfInt v5 (Stored.integerFits v5 (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3)))))))))))
    have z6 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v5))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v5)) z5
    have z7 : Free (@F.spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v5)))).val := assembled (k:="spec_to_string") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v5))).val]) r898 ⟨z6, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_to_string_1 (F.JsNumber_of_int_1 v5)) v6) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3)))))), i2, (@total_spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v5))) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v5)) (primNumber (@F.JsNumber_of_int_1 v5) (numberOfInt v5 (Stored.integerFits v5 (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3))))))))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z10 : Free v6.val := (firstChild prior h1).2
    have z11 : Free (@F.spec_object_define_own_prop_array_branch_4_5_b_8 v3 v4 v5 v6 v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)) v9).val := assembled (k:="spec_object_define_own_prop_array_branch_4_5_b") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val]) r822 ⟨z3.1, z3.2.1, z4.2.1, z10, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, z3.2.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_array_branch_4_5_b_8 v3 v4 v5 v6 v7 v8 v10 v9) v11) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3)))))), i2, (@total_spec_object_define_own_prop_array_branch_4_5_b_8 v3 v4 v5 v6 v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)) v9 (Witness.total v3 rfl) (first (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3))) (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3))))))) d1 (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3))))))) (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3))))))))).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d2 : v11.val.ok = true := (later prior h2).1
    have z14 : Free v11.val := (later prior h2).2
    exact ⟨⟨d2, z14⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_branch_4_5_b_8 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))) v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)) v10).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] := projected (k:="spec_object_define_own_prop_array_branch_4_5_b") (xs:=[v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val]) r822 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3))))) z3.2.2.2.1
    have z9 : Free (@F.spec_object_define_own_prop_array_4a_6 v3 v4 v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)) v10).val := assembled (k:="spec_object_define_own_prop_array_4a") (xs:=[v3.val,v4.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val]) r815 ⟨z3.1, z3.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, z3.2.2.2.2.2.2.1, z3.2.2.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_array_4a_6 v3 v4 v7 v8 v9 v10) v11) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3))))))), i2, (@total_spec_object_define_own_prop_array_4a_6 v3 v4 v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)) v10 (Witness.total v3 rfl) (first (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3))))))) (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3)))))))) (first (rest (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3)))))))))).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d2 : v11.val.ok = true := (firstChild prior h2).1
    have z12 : Free v11.val := (firstChild prior h2).2
    exact ⟨⟨d2, z12⟩, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_branch_4_5_b_8 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))) v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)) v10).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] := projected (k:="spec_object_define_own_prop_array_branch_4_5_b") (xs:=[v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val]) r822 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3))))) z3.2.2.2.1
    have z9 : Free (@F.spec_object_define_own_prop_array_5_4 v3 v4 v7 v8).val := assembled (k:="spec_object_define_own_prop_array_5") (xs:=[v3.val,v4.val,v7.val,v8.val]) r818 ⟨z3.1, z3.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_array_5_4 v3 v4 v7 v8) v11) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3))))))), i2, (@total_spec_object_define_own_prop_array_5_4 v3 v4 v7 v8 (Witness.total v3 rfl) (first (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3)))))))).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d2 : v11.val.ok = true := (firstChild prior h2).1
    have z12 : Free v11.val := (firstChild prior h2).2
    exact ⟨⟨d2, z12⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_4a_6 v2 v3 v4 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)) v7).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)).val,v7.val] := projected (k:="spec_object_define_own_prop_array_4a") (xs:=[v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)).val,v7.val]) r815 i3 before.2.2
    have z4 : Free (@F.prim_string_1 v3).val := bounded_prim (@F.prim_string_1 v3) (@total_prim_string_1 v3 (first (rest (inputs "spec_object_define_own_prop_array_4a" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)).val,v7.val] i3)))).2
    have z5 : Free (@F.value_prim_1 (@F.prim_string_1 v3)).val := @make_value_prim_1 (@F.prim_string_1 v3) z4
    have z6 : Free (@F.spec_to_uint32_1 (@F.value_prim_1 (@F.prim_string_1 v3))).val := assembled (k:="spec_to_uint32") (xs:=[(@F.value_prim_1 (@F.prim_string_1 v3)).val]) r901 ⟨z5, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_to_uint32_1 v3) v8) := ⟨⟨i1, i2, (@total_spec_to_uint32_1 (@F.value_prim_1 (@F.prim_string_1 v3)) (@total_value_prim_1 (@F.prim_string_1 v3) (@total_prim_string_1 v3 (first (rest (inputs "spec_object_define_own_prop_array_4a" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)).val,v7.val] i3)))).2).2).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v8.val.ok = true := (firstChild prior h1).1
    have z9 : Free v8.val := (firstChild prior h1).2
    have z10 : Free (@F.spec_object_define_own_prop_array_4b_7 v2 v3 v8 v4 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)) v7).val := assembled (k:="spec_object_define_own_prop_array_4b") (xs:=[v2.val,v3.val,v8.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)).val,v7.val]) r816 ⟨z3.1, z3.2.1, z9, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_array_4b_7 v2 v3 v8 v4 v5 v6 v7) v9) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_array_4b_7 v2 v3 v8 v4 v5 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)) v7 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_array_4a" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)).val,v7.val] i3))) d1 (first (rest (rest (inputs "spec_object_define_own_prop_array_4a" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)).val,v7.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_4a" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)).val,v7.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4a" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)).val,v7.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4a" [v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)).val,v7.val] i3)))))))).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v9.val.ok = true := (later prior h2).1
    have z13 : Free v9.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_4b_7 v3 v4 (@F.ret_2 .t_int v1 v5) v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] := projected (k:="spec_object_define_own_prop_array_4b") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val]) r816 i3 before.2.2
    have z4 : FreeList [v1.val,v5.val] := @expose_ret_2 .t_int v1 v5 (first (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))) z3.2.2.1
    have z5 : Free (@F.spec_object_define_own_prop_reject_1 v7).val := assembled (k:="spec_object_define_own_prop_reject") (xs:=[v7.val]) r823 ⟨z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_reject_1 v7) v10) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))), i2, (@total_spec_object_define_own_prop_reject_1 v7 (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))))).2⟩, ⟨z4.1, before.2.1, z5⟩⟩
    have d2 : v10.val.ok = true := (firstChild prior h2).1
    have z8 : Free v10.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_4b_7 v3 v4 (@F.ret_2 .t_int v1 v5) v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] := projected (k:="spec_object_define_own_prop_array_4b") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val]) r816 i3 before.2.2
    have z4 : FreeList [v1.val,v5.val] := @expose_ret_2 .t_int v1 v5 (first (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))) z3.2.2.1
    have z5 : Free (@F.builtin_define_own_prop_default_0).val := assembled (k:="builtin_define_own_prop_default") (xs:=[]) r125 trivial
    have z6 : Free (@F.false_0).val := bounded_bool (@F.false_0) (@total_false_0).2
    have z7 : Free (@F.spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v3 v4 v6 (@F.false_0)).val := assembled (k:="spec_object_define_own_prop_1") (xs:=[(@F.builtin_define_own_prop_default_0).val,v3.val,v4.val,v6.val,(@F.false_0).val]) r789 ⟨z5, z3.1, z3.2.1, z3.2.2.2.1, z6, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v3 v4 v6 (F.false_0)) v10) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))), i2, (@total_spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v3 v4 v6 (@F.false_0) (@total_builtin_define_own_prop_default_0).2 (Witness.total v3 rfl) (first (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))) (@total_false_0).2).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d2 : v10.val.ok = true := (firstChild prior h2).1
    have z10 : Free v10.val := (firstChild prior h2).2
    have z11 : Free (@F.spec_object_define_own_prop_array_4c_7 v3 v5 v6 v7 v9 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v10).val := assembled (k:="spec_object_define_own_prop_array_4c") (xs:=[v3.val,v5.val,v6.val,v7.val,v9.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v10.val]) r817 ⟨z3.1, z4.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.2.1, z3.2.2.2.2.2.1, z10, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_array_4c_7 v3 v5 v6 v7 v9 v8 v10) v11) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))), i2, (@total_spec_object_define_own_prop_array_4c_7 v3 v5 v6 v7 v9 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v10 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))) (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))))) d2).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d3 : v11.val.ok = true := (later prior h3).1
    have z14 : Free v11.val := (later prior h3).2
    exact ⟨⟨d3, z14⟩, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_4c_7 v3 v4 v5 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] := projected (k:="spec_object_define_own_prop_array_4c") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val]) r817 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4c" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))) z3.2.2.2.2.2.2.1
    have z8 : Free (@F.spec_object_define_own_prop_reject_1 v6).val := assembled (k:="spec_object_define_own_prop_reject") (xs:=[v6.val]) r823 ⟨z3.2.2.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_reject_1 v6) v9) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4c" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))))), i2, (@total_spec_object_define_own_prop_reject_1 v6 (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_4c" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v9.val.ok = true := (firstChild prior h1).1
    have z11 : Free v9.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 g1 g2 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_4c_7 v3 v4 v5 v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] := projected (k:="spec_object_define_own_prop_array_4c") (xs:=[v3.val,v4.val,v5.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r817 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4c" [v3.val,v4.val,v5.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))) z3.2.2.2.2.2.2.1
    have z8 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v4 (@F.sym45)))).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v4 (@F.sym45)))) (SiteModel.Rep.clean (primNumber (@F.JsNumber_of_int_1 (@F.sym40 v4 (@F.sym45))) (numberOfInt (@F.sym40 v4 (@F.sym45)) (plusRep v4 (@F.sym45) (Stored.integerFits v4 (first (rest (inputs "<=" [v8.val,v4.val] (positive g1))))) (oneRep)))))
    have z9 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v4 (@F.sym45))))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v4 (@F.sym45)))) z8
    have z10 : Free (@F.Some_1 .t_value (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v4 (@F.sym45)))))).val := assembled (k:="Some") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v4 (@F.sym45))))).val]) r70 ⟨z9, trivial⟩
    have z11 : Free (@F.descriptor_with_value_2 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)) (@F.Some_1 .t_value (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v4 (@F.sym45))))))).val := @make_descriptor_with_value_2 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)) (@F.Some_1 .t_value (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v4 (@F.sym45)))))) (updateValue (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)) (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v4 (@F.sym45))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4c" [v3.val,v4.val,v5.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v4 (@F.sym45)))) (primNumber (@F.JsNumber_of_int_1 (@F.sym40 v4 (@F.sym45))) (numberOfInt (@F.sym40 v4 (@F.sym45)) (plusRep v4 (@F.sym45) (Stored.integerFits v4 (first (rest (inputs "<=" [v8.val,v4.val] (positive g1))))) (oneRep)))))).2 z10
    have z12 : Free v6.val := moved g2 z11
    have z13 : Free (@F.builtin_define_own_prop_default_0).val := assembled (k:="builtin_define_own_prop_default") (xs:=[]) r125 trivial
    have z14 : Free (@F.lit27).val := bounded_string (@F.lit27) (@total_lit27).2
    have z15 : Free (@F.false_0).val := bounded_bool (@F.false_0) (@total_false_0).2
    have z16 : Free (@F.spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v3 (@F.lit27) v6 (@F.false_0)).val := assembled (k:="spec_object_define_own_prop_1") (xs:=[(@F.builtin_define_own_prop_default_0).val,v3.val,(@F.lit27).val,v6.val,(@F.false_0).val]) r789 ⟨z13, z3.1, z14, z12, z15, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v3 (F.lit27) v6 (F.false_0)) v10) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4c" [v3.val,v4.val,v5.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))))), i2, (@total_spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v3 (@F.lit27) v6 (@F.false_0) (@total_builtin_define_own_prop_default_0).2 (Witness.total v3 rfl) (@total_lit27).2 (transfer g2 (updateValue (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)) (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v4 (@F.sym45))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4c" [v3.val,v4.val,v5.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v4 (@F.sym45)))) (primNumber (@F.JsNumber_of_int_1 (@F.sym40 v4 (@F.sym45))) (numberOfInt (@F.sym40 v4 (@F.sym45)) (plusRep v4 (@F.sym45) (Stored.integerFits v4 (first (rest (inputs "<=" [v8.val,v4.val] (positive g1))))) (oneRep)))))).2) (@total_false_0).2).2⟩, ⟨z4.1, before.2.1, z16⟩⟩
    have d3 : v10.val.ok = true := (firstChild prior h3).1
    have z19 : Free v10.val := (firstChild prior h3).2
    exact ⟨⟨d3, z19⟩, oneMore h3⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 v7 v8 _g1 entry before _prior => by
    have i3 : (@F.spec_object_define_own_prop_array_4c_7 v3 v4 v5 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] := projected (k:="spec_object_define_own_prop_array_4c") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r817 i3 before.2.2
    exact ⟨⟨(first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_4c" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))), z3.2.2.2.2.2.2.1⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_5_4 v2 v3 v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val] := projected (k:="spec_object_define_own_prop_array_5") (xs:=[v2.val,v3.val,v4.val,v5.val]) r818 i3 before.2.2
    have z4 : Free (@F.builtin_define_own_prop_default_0).val := assembled (k:="builtin_define_own_prop_default") (xs:=[]) r125 trivial
    have z5 : Free (@F.spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 v3 v4 v5).val := assembled (k:="spec_object_define_own_prop_1") (xs:=[(@F.builtin_define_own_prop_default_0).val,v2.val,v3.val,v4.val,v5.val]) r789 ⟨z4, z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 v3 v4 v5) v6) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 v3 v4 v5 (@total_builtin_define_own_prop_default_0).2 (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop_array_5" [v2.val,v3.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_5" [v2.val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_5" [v2.val,v3.val,v4.val,v5.val] i3)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3_5 v2 v3 v4 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) v5).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v5.val] := projected (k:="spec_object_define_own_prop_array_3") (xs:=[v2.val,v3.val,v4.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v5.val]) r799 i3 before.2.2
    have z6 : Free (@F.builtin_define_own_prop_default_0).val := assembled (k:="builtin_define_own_prop_default") (xs:=[]) r125 trivial
    have z7 : Free (@F.lit27).val := bounded_string (@F.lit27) (@total_lit27).2
    have z8 : Free (@F.spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 (@F.lit27) v3 v4).val := assembled (k:="spec_object_define_own_prop_1") (xs:=[(@F.builtin_define_own_prop_default_0).val,v2.val,(@F.lit27).val,v3.val,v4.val]) r789 ⟨z6, z3.1, z7, z3.2.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v3 v4) v6) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_1_5 (@F.builtin_define_own_prop_default_0) v2 (@F.lit27) v3 v4 (@total_builtin_define_own_prop_default_0).2 (Witness.total v2 rfl) (@total_lit27).2 (first (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v3.val,v4.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v5.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v3.val,v4.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v5.val] i3))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z11 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z11⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3_5 v2 v5 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) v8).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] := projected (k:="spec_object_define_own_prop_array_3") (xs:=[v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val]) r799 i3 before.2.2
    have z4 : Free (@F.descriptor_value_1 v5).val := @make_descriptor_value_1 v5 (by obtain ⟨w_0_0, w_0_1⟩ := shapeDesc v5 (Stored.fieldsFits v5 (first (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3)))); exact (@total_descriptor_value_1 v5 (first (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3))) w_0_0 w_0_1).2) z3.2.1
    have z5 : Free (@F.Some_1 .t_value v3).val := moved g1.symm z4
    have z6 : FreeList [v3.val] := projected (k:="Some") (xs:=[v3.val]) r70 (transfer g1.symm (by obtain ⟨w_0_0, w_0_1⟩ := shapeDesc v5 (Stored.fieldsFits v5 (first (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3)))); exact (@total_descriptor_value_1 v5 (first (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3))) w_0_0 w_0_1).2)) z5
    have z7 : Free (@F.spec_to_uint32_1 v3).val := assembled (k:="spec_to_uint32") (xs:=[v3.val]) r901 ⟨z6.1, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_to_uint32_1 v3) v4) := ⟨⟨i1, i2, (@total_spec_to_uint32_1 v3 (first (inputs "Some" [v3.val] (transfer g1.symm (by obtain ⟨w_0_0, w_0_1⟩ := shapeDesc v5 (Stored.fieldsFits v5 (first (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3)))); exact (@total_descriptor_value_1 v5 (first (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3))) w_0_0 w_0_1).2))))).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z10 : Free v4.val := (firstChild prior h2).2
    have z11 : Free (@F.spec_object_define_own_prop_array_3c_7 v2 v3 v4 v5 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) v8).val := assembled (k:="spec_object_define_own_prop_array_3c") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val]) r800 ⟨z3.1, z6.1, z10, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_array_3c_7 v2 v3 v4 v5 v6 v7 v8) v9) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_array_3c_7 v2 v3 v4 v5 v6 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)) v8 (Witness.total v2 rfl) (first (inputs "Some" [v3.val] (transfer g1.symm (by obtain ⟨w_0_0, w_0_1⟩ := shapeDesc v5 (Stored.fieldsFits v5 (first (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3)))); exact (@total_descriptor_value_1 v5 (first (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3))) w_0_0 w_0_1).2)))) d2 (first (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3" [v2.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val] i3))))))).2⟩, ⟨before.1, before.2.1, z11⟩⟩
    have d3 : v9.val.ok = true := (later prior h3).1
    have z14 : Free v9.val := (later prior h3).2
    exact ⟨⟨d3, z14⟩, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_array_3c_7 v3 v4 (@F.ret_2 .t_int v1 v5) v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] := projected (k:="spec_object_define_own_prop_array_3c") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val]) r800 i3 before.2.2
    have z4 : FreeList [v1.val,v5.val] := @expose_ret_2 .t_int v1 v5 (first (rest (rest (inputs "spec_object_define_own_prop_array_3c" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))) z3.2.2.1
    have z5 : Free (@F.spec_to_number_1 v4).val := assembled (k:="spec_to_number") (xs:=[v4.val]) r891 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_to_number_1 v4) v11) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_3c" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))), i2, (@total_spec_to_number_1 v4 (first (rest (inputs "spec_object_define_own_prop_array_3c" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))).2⟩, ⟨z4.1, before.2.1, z5⟩⟩
    have d1 : v11.val.ok = true := (firstChild prior h1).1
    have z8 : Free v11.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_object_define_own_prop_array_3d_e_7 v3 v11 v5 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9).val := assembled (k:="spec_object_define_own_prop_array_3d_e") (xs:=[v3.val,v11.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val]) r801 ⟨z3.1, z8, z4.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, z3.2.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_array_3d_e_7 v3 v11 v5 v6 v7 v8 v9) v10) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_3c" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))), i2, (@total_spec_object_define_own_prop_array_3d_e_7 v3 v11 v5 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9 (Witness.total v3 rfl) d1 (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_object_define_own_prop_array_3c" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))))) (first (rest (rest (rest (inputs "spec_object_define_own_prop_array_3c" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3c" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3c" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))))) (first (rest (rest (rest (rest (rest (rest (inputs "spec_object_define_own_prop_array_3c" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))))))).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d2 : v10.val.ok = true := (later prior h2).1
    have z12 : Free v10.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  step

end JsProof.JSCert.Typed.NoSymbols
