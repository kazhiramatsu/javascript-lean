import JSitePlainTransfer

namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total Total.Site Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily32 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family32 cfg g xs) : Transfer g xs :=
  Execution.Family32.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_pop_3_nonempty_3_3 v3 (@F.value_prim_1 (@F.prim_string_1 v4)) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] := projected (k:="spec_call_array_proto_pop_3_nonempty_3") (xs:=[v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val]) r574 i3 before.2.2
    have z4 : FreeList [(@F.prim_string_1 v4).val] := @expose_value_prim_1 (@F.prim_string_1 v4) (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))) z3.2.1
    have z5 : FreeList [v4.val] := @expose_prim_string_1 v4 (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))) z4.1
    have z6 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (first (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))) z3.2.2.1
    have z7 : FreeList [(@F.resvalue_value_1 v5).val] := @expose_res_normal_1 (@F.resvalue_value_1 v5) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))))) z6.2.1
    have z8 : FreeList [v5.val] := @expose_resvalue_value_1 v5 (first (inputs "res_normal" [(@F.resvalue_value_1 v5).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))))))) z7.1
    have z9 : Free (@F.builtin_delete_default_0).val := assembled (k:="builtin_delete_default") (xs:=[]) r127 trivial
    have z10 : Free (@F.throw_true_0).val := bounded_bool (@F.throw_true_0) (@total_throw_true_0).2
    have z11 : Free (@F.spec_object_delete_1_4 (@F.builtin_delete_default_0) v3 v4 (@F.throw_true_0)).val := assembled (k:="spec_object_delete_1") (xs:=[(@F.builtin_delete_default_0).val,v3.val,v4.val,(@F.throw_true_0).val]) r826 ⟨z9, z3.1, z5.1, z10, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_delete_1_4 (F.builtin_delete_default_0) v3 v4 (F.throw_true_0)) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))), i2, (@total_spec_object_delete_1_4 (@F.builtin_delete_default_0) v3 v4 (@F.throw_true_0) (@total_builtin_delete_default_0).2 (Witness.total v3 rfl) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))))) (@total_throw_true_0).2).2⟩, ⟨z6.1, before.2.1, z11⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z14 : Free v7.val := (firstChild prior h1).2
    have z15 : Free (@F.spec_call_array_proto_pop_3_nonempty_4_4 v3 (@F.value_prim_1 (@F.prim_string_1 v4)) v5 v7).val := assembled (k:="spec_call_array_proto_pop_3_nonempty_4") (xs:=[v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,v5.val,v7.val]) r575 ⟨z3.1, z3.2.1, z8.1, z14, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_4_4 v3 v4 v5 v7) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))), i2, (@total_spec_call_array_proto_pop_3_nonempty_4_4 v3 (@F.value_prim_1 (@F.prim_string_1 v4)) v5 v7 (Witness.total v3 rfl) (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))) (first (inputs "resvalue_value" [v5.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v5).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))))))))) d1).2⟩, ⟨z6.1, before.2.1, z15⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z18 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z18⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _gextra1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_pop_3_nonempty_4_4 v3 v4 v5 (@F.out_ter_2 v1 v8)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 v8).val] := projected (k:="spec_call_array_proto_pop_3_nonempty_4") (xs:=[v3.val,v4.val,v5.val,(@F.out_ter_2 v1 v8).val]) r575 i3 before.2.2
    have z4 : FreeList [v1.val,v8.val] := @expose_out_ter_2 v1 v8 (first (rest (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_4" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 v8).val] i3))))) z3.2.2.2.1
    have z5 : Free (@F.lit27).val := bounded_string (@F.lit27) (@total_lit27).2
    have z6 : Free (@F.throw_true_0).val := bounded_bool (@F.throw_true_0) (@total_throw_true_0).2
    have z7 : Free (@F.spec_object_put_4 v3 (@F.lit27) v4 (@F.throw_true_0)).val := assembled (k:="spec_object_put") (xs:=[v3.val,(@F.lit27).val,v4.val,(@F.throw_true_0).val]) r844 ⟨z3.1, z5, z3.2.1, z6, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_put_4 v3 (F.lit27) v4 (F.throw_true_0)) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,v8.val] (first (rest (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_4" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 v8).val] i3))))))), i2, (@total_spec_object_put_4 v3 (@F.lit27) v4 (@F.throw_true_0) (Witness.total v3 rfl) (@total_lit27).2 (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_4" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 v8).val] i3))) (@total_throw_true_0).2).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z10 : Free v7.val := (firstChild prior h1).2
    have z11 : Free (@F.spec_call_array_proto_pop_3_nonempty_5_2 v5 v7).val := assembled (k:="spec_call_array_proto_pop_3_nonempty_5") (xs:=[v5.val,v7.val]) r576 ⟨z3.2.2.1, z10, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_5_2 v5 v7) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,v8.val] (first (rest (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_4" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 v8).val] i3))))))), i2, (@total_spec_call_array_proto_pop_3_nonempty_5_2 v5 v7 (first (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_4" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 v8).val] i3)))) d1).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z14 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z14⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _gextra1 entry before _prior => by
    have i3 : (@F.spec_call_array_proto_pop_3_nonempty_5_2 v3 (@F.out_ter_2 v1 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 v4).val] := projected (k:="spec_call_array_proto_pop_3_nonempty_5") (xs:=[v3.val,(@F.out_ter_2 v1 v4).val]) r576 i3 before.2.2
    have z4 : FreeList [v1.val,v4.val] := @expose_out_ter_2 v1 v4 (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_5" [v3.val,(@F.out_ter_2 v1 v4).val] i3))) z3.2.1
    have z5 : Free (@F.resvalue_value_1 v3).val := @make_resvalue_value_1 v3 z3.1
    have z6 : Free (@F.res_normal_1 (@F.resvalue_value_1 v3)).val := @make_res_normal_1 (@F.resvalue_value_1 v3) z5
    have z7 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) z4.1 z6
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "out_ter" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_5" [v3.val,(@F.out_ter_2 v1 v4).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (inputs "spec_call_array_proto_pop_3_nonempty_5" [v3.val,(@F.out_ter_2 v1 v4).val] i3))).2).2).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_array_proto_push_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_array_proto_push_0).val,v2.val,v3.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_array_proto_push_0).val,v2.val,v3.val]) r655 i3 before.2.2
    have z4 : Free (@F.spec_to_object_1 v2).val := assembled (k:="spec_to_object") (xs:=[v2.val]) r894 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_object_1 v2) v5) := ⟨⟨i1, i2, (@total_spec_to_object_1 v2 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_push_0).val,v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z7 : Free v5.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_call_array_proto_push_1_2 v5 v3).val := assembled (k:="spec_call_array_proto_push_1") (xs:=[v5.val,v3.val]) r577 ⟨z7, z3.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_array_proto_push_1_2 v5 v3) v4) := ⟨⟨i1, i2, (@total_spec_call_array_proto_push_1_2 v5 v3 d1 (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_push_0).val,v2.val,v3.val] i3))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z11 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_push_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] := projected (k:="spec_call_array_proto_push_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val]) r577 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "spec_call_array_proto_push_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)) z3.1
    have z7 : Free v3.val := bounded_object_loc v3 (Witness.total v3 rfl)
    have z8 : Free (@F.lit27).val := bounded_string (@F.lit27) (@total_lit27).2
    have z9 : Free (@F.spec_object_get_2 v3 (@F.lit27)).val := assembled (k:="spec_object_get") (xs:=[v3.val,(@F.lit27).val]) r828 ⟨z7, z8, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_push_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))), i2, (@total_spec_object_get_2 v3 (@F.lit27) (Witness.total v3 rfl) (@total_lit27).2).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z12 : Free v6.val := (firstChild prior h1).2
    have z13 : Free (@F.spec_call_array_proto_push_2_3 v3 v4 v6).val := assembled (k:="spec_call_array_proto_push_2") (xs:=[v3.val,v4.val,v6.val]) r578 ⟨z7, z3.2.1, z12, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_array_proto_push_2_3 v3 v4 v6) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_push_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))), i2, (@total_spec_call_array_proto_push_2_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "spec_call_array_proto_push_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3))) d1).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z16 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z16⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_push_2_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] := projected (k:="spec_call_array_proto_push_2") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val]) r578 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (first (rest (rest (inputs "spec_call_array_proto_push_2" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))) z3.2.2.1
    have z5 : FreeList [(@F.resvalue_value_1 v5).val] := @expose_res_normal_1 (@F.resvalue_value_1 v5) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_push_2" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))))) z4.2.1
    have z6 : FreeList [v5.val] := @expose_resvalue_value_1 v5 (first (inputs "res_normal" [(@F.resvalue_value_1 v5).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_push_2" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))))))) z5.1
    have z7 : Free (@F.spec_to_uint32_1 v5).val := assembled (k:="spec_to_uint32") (xs:=[v5.val]) r901 ⟨z6.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_to_uint32_1 v5) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_push_2" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))), i2, (@total_spec_to_uint32_1 v5 (first (inputs "resvalue_value" [v5.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v5).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_push_2" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z10 : Free v6.val := (firstChild prior h1).2
    have z11 : Free (@F.spec_call_array_proto_push_3_3 v3 v4 v6).val := assembled (k:="spec_call_array_proto_push_3") (xs:=[v3.val,v4.val,v6.val]) r579 ⟨z3.1, z3.2.1, z10, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_array_proto_push_3_3 v3 v4 v6) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_push_2" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))), i2, (@total_spec_call_array_proto_push_3_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "spec_call_array_proto_push_2" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))) d1).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z14 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z14⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_push_3_3 v3 v4 (@F.ret_2 .t_int v1 v5)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] := projected (k:="spec_call_array_proto_push_3") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val]) r579 i3 before.2.2
    have z4 : FreeList [v1.val,v5.val] := @expose_ret_2 .t_int v1 v5 (first (rest (rest (inputs "spec_call_array_proto_push_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))) z3.2.2.1
    have z5 : Free (@F.spec_call_array_proto_push_4_3 v3 v4 v5).val := assembled (k:="spec_call_array_proto_push_4") (xs:=[v3.val,v4.val,v5.val]) r580 ⟨z3.1, z3.2.1, z4.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_call_array_proto_push_4_3 v3 v4 v5) v6) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_call_array_proto_push_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))), i2, (@total_spec_call_array_proto_push_4_3 v3 v4 v5 (Witness.total v3 rfl) (first (rest (inputs "spec_call_array_proto_push_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3))) (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_call_array_proto_push_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))))).2⟩, ⟨z4.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_push_4_3 v2 (@F.nil_0 .t_value) v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.nil_0 .t_value).val,v3.val] := projected (k:="spec_call_array_proto_push_4") (xs:=[v2.val,(@F.nil_0 .t_value).val,v3.val]) r580 i3 before.2.2
    have z4 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 v3)).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 v3)) (SiteModel.Rep.clean (primNumber (@F.JsNumber_of_int_1 v3) (numberOfInt v3 (Stored.integerFits v3 (first (rest (rest (inputs "spec_call_array_proto_push_4" [v2.val,(@F.nil_0 .t_value).val,v3.val] i3))))))))
    have z5 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3)) z4
    have z6 : Free (@F.spec_call_array_proto_push_5_2 v2 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3)))).val := assembled (k:="spec_call_array_proto_push_5") (xs:=[v2.val,(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3))).val]) r584 ⟨z3.1, z5, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_call_array_proto_push_5_2 v2 (F.JsNumber_of_int_1 v3)) v4) := ⟨⟨i1, i2, (@total_spec_call_array_proto_push_5_2 v2 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3))) (Witness.total v2 rfl) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v3)) (primNumber (@F.JsNumber_of_int_1 v3) (numberOfInt v3 (Stored.integerFits v3 (first (rest (rest (inputs "spec_call_array_proto_push_4" [v2.val,(@F.nil_0 .t_value).val,v3.val] i3)))))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z9 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_push_4_3 v2 (@F.sym47 .t_value v3 v4) v5).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.sym47 .t_value v3 v4).val,v5.val] := projected (k:="spec_call_array_proto_push_4") (xs:=[v2.val,(@F.sym47 .t_value v3 v4).val,v5.val]) r580 i3 before.2.2
    have z4 : FreeList [v3.val,v4.val] := @expose_sym47 .t_value v3 v4 rfl (first (rest (inputs "spec_call_array_proto_push_4" [v2.val,(@F.sym47 .t_value v3 v4).val,v5.val] i3))) z3.2.1
    have z5 : Free (@F.spec_call_array_proto_push_4_nonempty_1_4 v2 v4 v5 v3).val := assembled (k:="spec_call_array_proto_push_4_nonempty_1") (xs:=[v2.val,v4.val,v5.val,v3.val]) r581 ⟨z3.1, z4.2.1, z3.2.2.1, z4.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_call_array_proto_push_4_nonempty_1_4 v2 v4 v5 v3) v6) := ⟨⟨i1, i2, (@total_spec_call_array_proto_push_4_nonempty_1_4 v2 v4 v5 v3 (Witness.total v2 rfl) (first (rest (inputs "::" [v3.val,v4.val] (first (rest (inputs "spec_call_array_proto_push_4" [v2.val,(@F.sym47 .t_value v3 v4).val,v5.val] i3)))))) (first (rest (rest (inputs "spec_call_array_proto_push_4" [v2.val,(@F.sym47 .t_value v3 v4).val,v5.val] i3)))) (first (inputs "::" [v3.val,v4.val] (first (rest (inputs "spec_call_array_proto_push_4" [v2.val,(@F.sym47 .t_value v3 v4).val,v5.val] i3)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_push_4_nonempty_1_4 v2 v4 v5 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v4.val,v5.val,v3.val] := projected (k:="spec_call_array_proto_push_4_nonempty_1") (xs:=[v2.val,v4.val,v5.val,v3.val]) r581 i3 before.2.2
    have z4 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 v5)).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 v5)) (SiteModel.Rep.clean (primNumber (@F.JsNumber_of_int_1 v5) (numberOfInt v5 (Stored.integerFits v5 (first (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_1" [v2.val,v4.val,v5.val,v3.val] i3))))))))
    have z5 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v5))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v5)) z4
    have z6 : Free (@F.spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v5)))).val := assembled (k:="spec_to_string") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v5))).val]) r898 ⟨z5, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_string_1 (F.JsNumber_of_int_1 v5)) v7) := ⟨⟨i1, i2, (@total_spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v5))) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v5)) (primNumber (@F.JsNumber_of_int_1 v5) (numberOfInt v5 (Stored.integerFits v5 (first (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_1" [v2.val,v4.val,v5.val,v3.val] i3)))))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z9 : Free v7.val := (firstChild prior h1).2
    have z10 : Free (@F.spec_call_array_proto_push_4_nonempty_2_5 v2 v4 v5 v3 v7).val := assembled (k:="spec_call_array_proto_push_4_nonempty_2") (xs:=[v2.val,v4.val,v5.val,v3.val,v7.val]) r582 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z9, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_array_proto_push_4_nonempty_2_5 v2 v4 v5 v3 v7) v6) := ⟨⟨i1, i2, (@total_spec_call_array_proto_push_4_nonempty_2_5 v2 v4 v5 v3 v7 (Witness.total v2 rfl) (first (rest (inputs "spec_call_array_proto_push_4_nonempty_1" [v2.val,v4.val,v5.val,v3.val] i3))) (first (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_1" [v2.val,v4.val,v5.val,v3.val] i3)))) (first (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_1" [v2.val,v4.val,v5.val,v3.val] i3))))) d1).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z13 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_push_4_nonempty_2_5 v3 v6 v7 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] := projected (k:="spec_call_array_proto_push_4_nonempty_2") (xs:=[v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val]) r582 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (first (rest (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))) z3.2.2.2.2.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))) z4.2.1
    have z6 : FreeList [(@F.value_prim_1 (@F.prim_string_1 v4)).val] := @expose_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))) z5.1
    have z7 : FreeList [(@F.prim_string_1 v4).val] := @expose_value_prim_1 (@F.prim_string_1 v4) (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))))) z6.1
    have z8 : FreeList [v4.val] := @expose_prim_string_1 v4 (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))))))) z7.1
    have z9 : Free (@F.throw_true_0).val := bounded_bool (@F.throw_true_0) (@total_throw_true_0).2
    have z10 : Free (@F.spec_object_put_4 v3 v4 v5 (@F.throw_true_0)).val := assembled (k:="spec_object_put") (xs:=[v3.val,v4.val,v5.val,(@F.throw_true_0).val]) r844 ⟨z3.1, z8.1, z3.2.2.2.1, z9, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_put_4 v3 v4 v5 (F.throw_true_0)) v9) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))), i2, (@total_spec_object_put_4 v3 v4 v5 (@F.throw_true_0) (Witness.total v3 rfl) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))))))))) (first (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))) (@total_throw_true_0).2).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d1 : v9.val.ok = true := (firstChild prior h1).1
    have z13 : Free v9.val := (firstChild prior h1).2
    have z14 : Free (@F.spec_call_array_proto_push_4_nonempty_3_5 v3 v6 v7 v5 v9).val := assembled (k:="spec_call_array_proto_push_4_nonempty_3") (xs:=[v3.val,v6.val,v7.val,v5.val,v9.val]) r583 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z13, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_array_proto_push_4_nonempty_3_5 v3 v6 v7 v5 v9) v8) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))), i2, (@total_spec_call_array_proto_push_4_nonempty_3_5 v3 v6 v7 v5 v9 (Witness.total v3 rfl) (first (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))) (first (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))) (first (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))) d1).2⟩, ⟨z4.1, before.2.1, z14⟩⟩
    have d2 : v8.val.ok = true := (later prior h2).1
    have z17 : Free v8.val := (later prior h2).2
    exact ⟨⟨d2, z17⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _gextra1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_push_4_nonempty_3_5 v3 v5 v6 v4 (@F.out_ter_2 v1 v8)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v5.val,v6.val,v4.val,(@F.out_ter_2 v1 v8).val] := projected (k:="spec_call_array_proto_push_4_nonempty_3") (xs:=[v3.val,v5.val,v6.val,v4.val,(@F.out_ter_2 v1 v8).val]) r583 i3 before.2.2
    have z4 : FreeList [v1.val,v8.val] := @expose_out_ter_2 v1 v8 (first (rest (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_3" [v3.val,v5.val,v6.val,v4.val,(@F.out_ter_2 v1 v8).val] i3)))))) z3.2.2.2.2.1
    have z5 : Free (@F.sym40 v6 (@F.sym45)).val := bounded_int (@F.sym40 v6 (@F.sym45)) (SiteModel.Rep.clean (plusRep v6 (@F.sym45) (Stored.integerFits v6 (first (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_3" [v3.val,v5.val,v6.val,v4.val,(@F.out_ter_2 v1 v8).val] i3))))) (oneRep)))
    have z6 : Free (@F.spec_call_array_proto_push_4_3 v3 v5 (@F.sym40 v6 (@F.sym45))).val := assembled (k:="spec_call_array_proto_push_4") (xs:=[v3.val,v5.val,(@F.sym40 v6 (@F.sym45)).val]) r580 ⟨z3.1, z3.2.1, z5, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_call_array_proto_push_4_3 v3 v5 (F.sym40 v6 (F.sym45))) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,v8.val] (first (rest (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_3" [v3.val,v5.val,v6.val,v4.val,(@F.out_ter_2 v1 v8).val] i3)))))))), i2, (@total_spec_call_array_proto_push_4_3 v3 v5 (@F.sym40 v6 (@F.sym45)) (Witness.total v3 rfl) (first (rest (inputs "spec_call_array_proto_push_4_nonempty_3" [v3.val,v5.val,v6.val,v4.val,(@F.out_ter_2 v1 v8).val] i3))) (SiteModel.Rep.clean (plusRep v6 (@F.sym45) (Stored.integerFits v6 (first (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_3" [v3.val,v5.val,v6.val,v4.val,(@F.out_ter_2 v1 v8).val] i3))))) (oneRep)))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z9 : Free v7.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_array_proto_push_5_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_call_array_proto_push_5") (xs:=[v2.val,v3.val]) r584 i3 before.2.2
    have z4 : Free (@F.lit27).val := bounded_string (@F.lit27) (@total_lit27).2
    have z5 : Free (@F.throw_true_0).val := bounded_bool (@F.throw_true_0) (@total_throw_true_0).2
    have z6 : Free (@F.spec_object_put_4 v2 (@F.lit27) v3 (@F.throw_true_0)).val := assembled (k:="spec_object_put") (xs:=[v2.val,(@F.lit27).val,v3.val,(@F.throw_true_0).val]) r844 ⟨z3.1, z4, z3.2.1, z5, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_put_4 v2 (F.lit27) v3 (F.throw_true_0)) v5) := ⟨⟨i1, i2, (@total_spec_object_put_4 v2 (@F.lit27) v3 (@F.throw_true_0) (Witness.total v2 rfl) (@total_lit27).2 (first (rest (inputs "spec_call_array_proto_push_5" [v2.val,v3.val] i3))) (@total_throw_true_0).2).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z9 : Free v5.val := (firstChild prior h1).2
    have z10 : Free (@F.spec_call_array_proto_push_6_2 v3 v5).val := assembled (k:="spec_call_array_proto_push_6") (xs:=[v3.val,v5.val]) r585 ⟨z3.2.1, z9, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_array_proto_push_6_2 v3 v5) v4) := ⟨⟨i1, i2, (@total_spec_call_array_proto_push_6_2 v3 v5 (first (rest (inputs "spec_call_array_proto_push_5" [v2.val,v3.val] i3))) d1).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z13 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _gextra1 entry before _prior => by
    have i3 : (@F.spec_call_array_proto_push_6_2 v3 (@F.out_ter_2 v1 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 v4).val] := projected (k:="spec_call_array_proto_push_6") (xs:=[v3.val,(@F.out_ter_2 v1 v4).val]) r585 i3 before.2.2
    have z4 : FreeList [v1.val,v4.val] := @expose_out_ter_2 v1 v4 (first (rest (inputs "spec_call_array_proto_push_6" [v3.val,(@F.out_ter_2 v1 v4).val] i3))) z3.2.1
    have z5 : Free (@F.resvalue_value_1 v3).val := @make_resvalue_value_1 v3 z3.1
    have z6 : Free (@F.res_normal_1 (@F.resvalue_value_1 v3)).val := @make_res_normal_1 (@F.resvalue_value_1 v3) z5
    have z7 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) z4.1 z6
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "out_ter" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_push_6" [v3.val,(@F.out_ter_2 v1 v4).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (inputs "spec_call_array_proto_push_6" [v3.val,(@F.out_ter_2 v1 v4).val] i3))).2).2).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_string_0) v6 v2).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_string_0).val,v6.val,v2.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_string_0).val,v6.val,v2.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v5 (@F.nil_0 .t_value)).val := fromArgs v2 (@F.sym47 .t_value v5 (@F.nil_0 .t_value)) g1 z3.2.2.1
    have z5 : FreeList [v5.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v5 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v2.val,(@F.sym47 .t_value v5 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.spec_to_string_1 v5).val := assembled (k:="spec_to_string") (xs:=[v5.val]) r898 ⟨z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_to_string_1 v5) v4) := ⟨⟨i1, i2, (@total_spec_to_string_1 v5 (first (inputs "::" [v5.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v2.val,(@F.sym47 .t_value v5 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z9 : Free v4.val := (firstChild prior h2).2
    have z10 : Free (@F.spec_call_string_non_empty_1 v4).val := assembled (k:="spec_call_string_non_empty") (xs:=[v4.val]) r656 ⟨z9, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_call_string_non_empty_1 v4) v3) := ⟨⟨i1, i2, (@total_spec_call_string_non_empty_1 v4 d2).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d3 : v3.val.ok = true := (later prior h3).1
    have z13 : Free v3.val := (later prior h3).2
    exact ⟨⟨d3, z13⟩, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.spec_call_string_non_empty_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))))).val] := projected (k:="spec_call_string_non_empty") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))))).val]) r656 i3 before.2.2
    exact ⟨⟨(first (inputs "spec_call_string_non_empty" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))))).val] i3)), z3.1⟩, noMore⟩)
  (fun v0 _v1 _v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z4 : Free (@F.prim_string_1 (@F.lit1)).val := bounded_prim (@F.prim_string_1 (@F.lit1)) (@total_prim_string_1 (@F.lit1) (@total_lit1).2).2
    have z5 : Free (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))).val := @make_value_prim_1 (@F.prim_string_1 (@F.lit1)) z4
    have z6 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) before.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit1)) (@total_prim_string_1 (@F.lit1) (@total_lit1).2).2).2).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 _g1 g2 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_string_0) v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_string_0).val,v3.val] := projected (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_string_0).val,v3.val]) r666 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v3 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g2 z3.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v3.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g2)))) z4
    have z6 : Free (@F.spec_construct_string_1_1 v2).val := assembled (k:="spec_construct_string_1") (xs:=[v2.val]) r667 ⟨z5.1, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_construct_string_1_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_construct_string_1_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v3.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g2))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d3 : v4.val.ok = true := (firstChild prior h3).1
    have z9 : Free v4.val := (firstChild prior h3).2
    exact ⟨⟨d3, z9⟩, oneMore h3⟩)
  (fun v0 v1 v2 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.prim_string_1 (@F.lit1)).val := bounded_prim (@F.prim_string_1 (@F.lit1)) (@total_prim_string_1 (@F.lit1) (@total_lit1).2).2
    have z5 : Free (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))).val := @make_value_prim_1 (@F.prim_string_1 (@F.lit1)) z4
    have z6 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) before.1 z7
    have z9 : Free (@F.spec_construct_string_2_1 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))))).val := assembled (k:="spec_construct_string_2") (xs:=[(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))).val]) r668 ⟨z8, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_construct_string_2_1 (F.out_ter_2 v0 (F.lit1))) v2) := ⟨⟨i1, i2, (@total_spec_construct_string_2_1 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))) (@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit1)) (@total_prim_string_1 (@F.lit1) (@total_lit1).2).2).2).2).2).2).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d1 : v2.val.ok = true := (firstChild prior h1).1
    have z12 : Free v2.val := (firstChild prior h1).2
    exact ⟨⟨d1, z12⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_string_1_1 v2).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val] := projected (k:="spec_construct_string_1") (xs:=[v2.val]) r667 i3 before.2.2
    have z4 : Free (@F.spec_to_string_1 v2).val := assembled (k:="spec_to_string") (xs:=[v2.val]) r898 ⟨z3.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_string_1 v2) v3) := ⟨⟨i1, i2, (@total_spec_to_string_1 v2 (first (inputs "spec_construct_string_1" [v2.val] i3))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z7 : Free v3.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_construct_string_2_1 v3).val := assembled (k:="spec_construct_string_2") (xs:=[v3.val]) r668 ⟨z7, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_construct_string_2_1 v3) v4) := ⟨⟨i1, i2, (@total_spec_construct_string_2_1 v3 d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z11 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 _v4 v5 v6 v7 _g1 _g2 _g3 _g4 _g5 g6 g7 gextra1 entry before _prior => by
    have i3 : (@F.spec_construct_string_2_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] := projected (k:="spec_construct_string_2") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val]) r668 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))) (first (inputs "spec_construct_string_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3)) z3.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (inputs "spec_construct_string_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3))))) z4.2.1
    have z6 : FreeList [(@F.value_prim_1 (@F.prim_string_1 v6)).val] := @expose_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)) (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (inputs "spec_construct_string_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3))))))) z5.1
    have z7 : FreeList [(@F.prim_string_1 v6).val] := @expose_value_prim_1 (@F.prim_string_1 v6) (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v6)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (inputs "spec_construct_string_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3))))))))) z6.1
    have z8 : FreeList [v6.val] := @expose_prim_string_1 v6 (first (inputs "value_prim" [(@F.prim_string_1 v6).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v6)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (inputs "spec_construct_string_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3))))))))))) z7.1
    have z9 : Free v7.val := boxFree v6 v7 gextra1 z8.1
    have z21 : Free (@F.object_alloc_2 v1 v7).val := @make_object_alloc_2 v1 v7 (transfer g6.symm (@total_sym42 .t_object_loc .t_state v5 v2 (Witness.total v5 rfl) (first (inputs "object_set_property" [v2.val,v5.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))))).val,v3.val] (positive g7)))).2) z4.1 z9
    have z22 : Free (@F.sym42 .t_object_loc .t_state v5 v2).val := moved g6 z21
    have z23 : FreeList [v5.val,v2.val] := projected (k:=",") (xs:=[v5.val,v2.val]) r42 (@total_sym42 .t_object_loc .t_state v5 v2 (Witness.total v5 rfl) (first (inputs "object_set_property" [v2.val,v5.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))))).val,v3.val] (positive g7)))).2 z22
    have z24 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6))).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6))) (first (inputs "value_prim" [(@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6))).val] (first (inputs "attributes_data_intro_constant" [(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))).val] (first (inputs "attributes_data_of" [(@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6))))).val] (first (rest (rest (rest (inputs "object_set_property" [v2.val,v5.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))))).val,v3.val] (positive g7))))))))))))
    have z25 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6))) z24
    have z26 : Free (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6))))).val := @make_attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))) (first (inputs "attributes_data_of" [(@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6))))).val] (first (rest (rest (rest (inputs "object_set_property" [v2.val,v5.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))))).val,v3.val] (positive g7)))))))) z25
    have z27 : Free (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))))).val := @make_attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6))))) z26
    have z28 : Free v3.val := written v2 v5 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))))) v3 g7 z23.2.1 z27
    have z29 : Free (@F.value_object_1 v5).val := @make_value_object_1 v5 z23.1
    have z30 : Free (@F.resvalue_value_1 (@F.value_object_1 v5)).val := @make_resvalue_value_1 (@F.value_object_1 v5) z29
    have z31 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)) z30
    have z32 : Free (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val := @make_out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) z28 z31
    exact ⟨⟨(@total_out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) (first (rest (rest (rest (rest (inputs "object_set_property" [v2.val,v5.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))))).val,v3.val] (positive g7))))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)) (@total_resvalue_value_1 (@F.value_object_1 v5) (@total_value_object_1 v5 (Witness.total v5 rfl)).2).2).2).2, z32⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_string_proto_to_string_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_string_proto_to_string_0).val,v2.val,v3.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_string_proto_to_string_0).val,v2.val,v3.val]) r655 i3 before.2.2
    have z4 : Free (@F.prealloc_string_proto_value_of_0).val := bounded_prealloc (@F.prealloc_string_proto_value_of_0) (@total_prealloc_string_proto_value_of_0).2
    have z5 : Free (@F.spec_call_prealloc_3 (@F.prealloc_string_proto_value_of_0) v2 v3).val := assembled (k:="spec_call_prealloc") (xs:=[(@F.prealloc_string_proto_value_of_0).val,v2.val,v3.val]) r655 ⟨z4, z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_string_proto_value_of_0) v2 v3) v4) := ⟨⟨i1, i2, (@total_spec_call_prealloc_3 (@F.prealloc_string_proto_value_of_0) v2 v3 (@total_prealloc_string_proto_value_of_0).2 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_string_proto_to_string_0).val,v2.val,v3.val] i3))) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_string_proto_to_string_0).val,v2.val,v3.val] i3))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z8 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 _v1 v2 v3 g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_string_proto_value_of_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_string_proto_value_of_0).val,v2.val,v3.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_string_proto_value_of_0).val,v2.val,v3.val]) r655 i3 before.2.2
    have z6 : Free (@F.resvalue_value_1 v2).val := @make_resvalue_value_1 v2 z3.2.1
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 v2)).val := @make_res_normal_1 (@F.resvalue_value_1 v2) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v2))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v2)) before.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v2)) i1 (@total_res_normal_1 (@F.resvalue_value_1 v2) (@total_resvalue_value_1 v2 (first (inputs "type_of" [v2.val] (transfer g1 (@total_type_string_0).2)))).2).2).2, z8⟩, noMore⟩)
  (fun v0 _v1 v2 v3 _v4 _g1 g2 _entry before _prior => by
    have z4 : Free v3.val := objectValue v0 v2 v3 g2 before.1
    have z5 : Free (@F.resvalue_value_1 v3).val := @make_resvalue_value_1 v3 z4
    have z6 : Free (@F.res_normal_1 (@F.resvalue_value_1 v3)).val := @make_res_normal_1 (@F.resvalue_value_1 v3) z5
    have z7 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) before.1 z6
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "object_prim_value" [v0.val,v2.val,v3.val] (positive g2))) (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (rest (rest (inputs "object_prim_value" [v0.val,v2.val,v3.val] (positive g2)))))).2).2).2, z7⟩, noMore⟩)
  step

theorem transferFamily33 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family33 cfg g xs) : Transfer g xs :=
  Execution.Family33.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 _v2 _v3 v4 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z8 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _g2 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d3 : v4.val.ok = true := (firstChild prior h3).1
    have z8 : Free v4.val := (firstChild prior h3).2
    exact ⟨⟨d3, z8⟩, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_bool_0) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_bool_0).val,v4.val,v5.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_bool_0).val,v4.val,v5.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g1 z3.2.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.spec_to_boolean_1 v2).val := assembled (k:="spec_to_boolean") (xs:=[v2.val]) r864 ⟨z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_to_boolean_1 v2) v3) := ⟨⟨i1, i2, (@total_spec_to_boolean_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z9 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_bool_0) v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_bool_0).val,v5.val] := projected (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_bool_0).val,v5.val]) r666 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g1 z3.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.spec_to_boolean_1 v2).val := assembled (k:="spec_to_boolean") (xs:=[v2.val]) r864 ⟨z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_to_boolean_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_to_boolean_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z9 : Free v4.val := (firstChild prior h2).2
    have z10 : Free (@F.spec_construct_bool_1_1 v4).val := assembled (k:="spec_construct_bool_1") (xs:=[v4.val]) r661 ⟨z9, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_construct_bool_1_1 v4) v3) := ⟨⟨i1, i2, (@total_spec_construct_bool_1_1 v4 d2).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d3 : v3.val.ok = true := (later prior h3).1
    have z13 : Free v3.val := (later prior h3).2
    exact ⟨⟨d3, z13⟩, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 _v5 _v6 g1 entry before _prior => by
    have i3 : (@F.spec_construct_bool_1_1 (@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] := projected (k:="spec_construct_bool_1") (xs:=[(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val]) r661 i3 before.2.2
    have z4 : FreeList [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] := @expose_out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))) (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3)) z3.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))) (first (rest (inputs "out_ter" [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3))))) z4.2.1
    have z6 : FreeList [(@F.value_prim_1 (@F.prim_bool_1 v2)).val] := @expose_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)) (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))).val] (first (rest (inputs "out_ter" [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3))))))) z5.1
    have z8 : Free (@F.lit8).val := bounded_string (@F.lit8) (@total_lit8).2
    have z9 : Free (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)).val := @make_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) z8
    have z10 : Free (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2))).val := @make_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2)) z9 z6.1
    have z11 : Free (@F.object_alloc_2 v4 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2)))).val := @make_object_alloc_2 v4 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2))) (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v4 (Stored.stateFits v4 (first (inputs "out_ter" [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3))))); exact (@total_object_alloc_2 v4 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2))) (first (inputs "out_ter" [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3)))) (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2).2 (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v2)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))).val] (first (rest (inputs "out_ter" [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3))))))))) (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2) z4.1 z10
    have z12 : Free (@F.sym42 .t_object_loc .t_state v1 v3).val := moved g1 z11
    have z13 : FreeList [v1.val,v3.val] := projected (k:=",") (xs:=[v1.val,v3.val]) r42 (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v4 (Stored.stateFits v4 (first (inputs "out_ter" [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3))))); exact (@total_object_alloc_2 v4 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2))) (first (inputs "out_ter" [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3)))) (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2).2 (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v2)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))).val] (first (rest (inputs "out_ter" [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3))))))))) (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2)) z12
    have z14 : Free (@F.value_object_1 v1).val := @make_value_object_1 v1 z13.1
    have z15 : Free (@F.resvalue_value_1 (@F.value_object_1 v1)).val := @make_resvalue_value_1 (@F.value_object_1 v1) z14
    have z16 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v1))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v1)) z15
    have z17 : Free (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v1)))).val := @make_out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v1))) z13.2.1 z16
    exact ⟨⟨(@total_out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v1))) (first (rest (inputs "," [v1.val,v3.val] (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v4 (Stored.stateFits v4 (first (inputs "out_ter" [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3))))); exact (@total_object_alloc_2 v4 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2))) (first (inputs "out_ter" [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3)))) (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2).2 (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v2)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))).val] (first (rest (inputs "out_ter" [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3))))))))) (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v1)) (@total_resvalue_value_1 (@F.value_object_1 v1) (@total_value_object_1 v1 (Witness.total v1 rfl)).2).2).2).2, z17⟩, noMore⟩)
  (fun v0 _v1 v2 _v3 v4 v6 g1 g2 _entry before _prior => by
    have z6 : Free (@F.prim_string_1 v4).val := bounded_prim (@F.prim_string_1 v4) (@total_prim_string_1 v4 (transfer g2 (by obtain ⟨w_0_0, w_0_1⟩ := shapeBool v6 (Stored.boolFits v6 (first (inputs "prim_bool" [v6.val] (first (rest (rest (rest (inputs "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 v6).val] (positive g1))))))))); exact (@total_convert_bool_to_string_1 v6 (first (inputs "prim_bool" [v6.val] (first (rest (rest (rest (inputs "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 v6).val] (positive g1)))))))) w_0_0 w_0_1).2))).2
    have z7 : Free (@F.value_prim_1 (@F.prim_string_1 v4)).val := @make_value_prim_1 (@F.prim_string_1 v4) z6
    have z8 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) z7
    have z9 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) z8
    have z10 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) before.1 z9
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (first (rest (inputs "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 v6).val] (positive g1)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 (transfer g2 (by obtain ⟨w_0_0, w_0_1⟩ := shapeBool v6 (Stored.boolFits v6 (first (inputs "prim_bool" [v6.val] (first (rest (rest (rest (inputs "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 v6).val] (positive g1))))))))); exact (@total_convert_bool_to_string_1 v6 (first (inputs "prim_bool" [v6.val] (first (rest (rest (rest (inputs "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 v6).val] (positive g1)))))))) w_0_0 w_0_1).2))).2).2).2).2).2, z10⟩, noMore⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z8 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 _v1 v2 _v3 v4 g1 _entry before _prior => by
    have z4 : Free (@F.prim_bool_1 v4).val := bounded_prim (@F.prim_bool_1 v4) (first (rest (rest (rest (inputs "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 v4).val] (positive g1))))))
    have z5 : Free (@F.value_prim_1 (@F.prim_bool_1 v4)).val := @make_value_prim_1 (@F.prim_bool_1 v4) z4
    have z6 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) before.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (first (rest (inputs "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 v4).val] (positive g1)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) (@total_value_prim_1 (@F.prim_bool_1 v4) (first (rest (rest (rest (inputs "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 v4).val] (positive g1))))))).2).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z8 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 _v1 _v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z4 : Free (@F.prim_number_1 (@F.JsNumber_zero_0)).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_zero_0)) (@total_prim_number_1 (@F.JsNumber_zero_0) (@total_JsNumber_zero_0).2).2
    have z5 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)) z4
    have z6 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)))) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))))) before.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))) (@total_value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)) (@total_prim_number_1 (@F.JsNumber_zero_0) (@total_JsNumber_zero_0).2).2).2).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 g2 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_number_0) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_number_0).val,v4.val,v5.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_number_0).val,v4.val,v5.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g2 z3.2.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g2)))) z4
    have z6 : Free (@F.spec_to_number_1 v2).val := assembled (k:="spec_to_number") (xs:=[v2.val]) r891 ⟨z5.1, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_to_number_1 v2) v3) := ⟨⟨i1, i2, (@total_spec_to_number_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g2))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d3 : v3.val.ok = true := (firstChild prior h3).1
    have z9 : Free v3.val := (firstChild prior h3).2
    exact ⟨⟨d3, z9⟩, oneMore h3⟩)
  (fun v0 v1 v2 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.prim_number_1 (@F.JsNumber_zero_0)).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_zero_0)) (@total_prim_number_1 (@F.JsNumber_zero_0) (@total_JsNumber_zero_0).2).2
    have z5 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)) z4
    have z6 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)))) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))))) before.1 z7
    have z9 : Free (@F.spec_construct_number_1_1 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))))))).val := assembled (k:="spec_construct_number_1") (xs:=[(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)))))).val]) r665 ⟨z8, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_construct_number_1_1 (F.out_ter_2 v0 (F.JsNumber_zero_0))) v2) := ⟨⟨i1, i2, (@total_spec_construct_number_1_1 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)))))) (@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))) (@total_value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)) (@total_prim_number_1 (@F.JsNumber_zero_0) (@total_JsNumber_zero_0).2).2).2).2).2).2).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d1 : v2.val.ok = true := (firstChild prior h1).1
    have z12 : Free v2.val := (firstChild prior h1).2
    exact ⟨⟨d1, z12⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 g2 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_number_0) v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_number_0).val,v5.val] := projected (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_number_0).val,v5.val]) r666 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g2 z3.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g2)))) z4
    have z6 : Free (@F.spec_to_number_1 v2).val := assembled (k:="spec_to_number") (xs:=[v2.val]) r891 ⟨z5.1, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_to_number_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_to_number_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g2))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d3 : v4.val.ok = true := (firstChild prior h3).1
    have z9 : Free v4.val := (firstChild prior h3).2
    have z10 : Free (@F.spec_construct_number_1_1 v4).val := assembled (k:="spec_construct_number_1") (xs:=[v4.val]) r665 ⟨z9, trivial⟩
    have h4 : Ready (.expr v0 v1 (F.spec_construct_number_1_1 v4) v3) := ⟨⟨i1, i2, (@total_spec_construct_number_1_1 v4 d3).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d4 : v3.val.ok = true := (later prior h4).1
    have z13 : Free v3.val := (later prior h4).2
    exact ⟨⟨d4, z13⟩, twoMore h3 h4⟩)
  (fun _v0 v1 _v2 v3 _v4 v5 v6 g1 entry before _prior => by
    have i3 : (@F.spec_construct_number_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] := projected (k:="spec_construct_number_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val]) r665 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))) (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3)) z3.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))))) z4.2.1
    have z6 : FreeList [(@F.value_prim_1 (@F.prim_number_1 v6)).val] := @expose_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)) (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))))))) z5.1
    have z8 : Free (@F.lit11).val := bounded_string (@F.lit11) (@total_lit11).2
    have z9 : Free (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)).val := @make_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) z8
    have z10 : Free (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v6))).val := @make_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v6)) z9 z6.1
    have z11 : Free (@F.object_alloc_2 v1 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v6)))).val := @make_object_alloc_2 v1 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v6))) (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v1 (Stored.stateFits v1 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))))); exact (@total_object_alloc_2 v1 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v6))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3)))) (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v6)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2).2 (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v6)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))))))))) (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2) z4.1 z10
    have z12 : Free (@F.sym42 .t_object_loc .t_state v5 v3).val := moved g1 z11
    have z13 : FreeList [v5.val,v3.val] := projected (k:=",") (xs:=[v5.val,v3.val]) r42 (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v1 (Stored.stateFits v1 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))))); exact (@total_object_alloc_2 v1 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v6))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3)))) (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v6)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2).2 (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v6)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))))))))) (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2)) z12
    have z14 : Free (@F.value_object_1 v5).val := @make_value_object_1 v5 z13.1
    have z15 : Free (@F.resvalue_value_1 (@F.value_object_1 v5)).val := @make_resvalue_value_1 (@F.value_object_1 v5) z14
    have z16 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)) z15
    have z17 : Free (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val := @make_out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) z13.2.1 z16
    exact ⟨⟨(@total_out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) (first (rest (inputs "," [v5.val,v3.val] (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v1 (Stored.stateFits v1 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))))); exact (@total_object_alloc_2 v1 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v6))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3)))) (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v6)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2).2 (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v6)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))))))))) (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)) (@total_resvalue_value_1 (@F.value_object_1 v5) (@total_value_object_1 v5 (Witness.total v5 rfl)).2).2).2).2, z17⟩, noMore⟩)
  (fun v0 _v1 v2 _v3 v4 g1 _entry before _prior => by
    have z4 : Free (@F.prim_number_1 v4).val := bounded_prim (@F.prim_number_1 v4) (first (rest (rest (rest (inputs "value_viewable_as" [(@F.lit11).val,v0.val,v2.val,(@F.prim_number_1 v4).val] (positive g1))))))
    have z5 : Free (@F.value_prim_1 (@F.prim_number_1 v4)).val := @make_value_prim_1 (@F.prim_number_1 v4) z4
    have z6 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) before.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) (first (rest (inputs "value_viewable_as" [(@F.lit11).val,v0.val,v2.val,(@F.prim_number_1 v4).val] (positive g1)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)) (@total_value_prim_1 (@F.prim_number_1 v4) (first (rest (rest (rest (inputs "value_viewable_as" [(@F.lit11).val,v0.val,v2.val,(@F.prim_number_1 v4).val] (positive g1))))))).2).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z8 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.prealloc_native_error_proto_1 v2).val := bounded_prealloc (@F.prealloc_native_error_proto_1 v2) (Stored.safeErrorProto v2 (Witness.total v2 rfl)).2
    have z5 : Free (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v2))).val := @make_value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v2)) z4
    have z6 : Free (@F.undef_0).val := bounded_prim (@F.undef_0) (@total_undef_0).2
    have z7 : Free (@F.value_prim_1 (@F.undef_0)).val := @make_value_prim_1 (@F.undef_0) z6
    have z8 : Free (@F.spec_build_error_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v2))) (@F.value_prim_1 (@F.undef_0))).val := assembled (k:="spec_build_error") (xs:=[(@F.value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v2))).val,(@F.value_prim_1 (@F.undef_0)).val]) r540 ⟨z5, z7, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_native_error_proto_1 v2) (F.undef_0)) v3) := ⟨⟨i1, i2, (@total_spec_build_error_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v2))) (@F.value_prim_1 (@F.undef_0)) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v2)) (Stored.safeErrorProto v2 (Witness.total v2 rfl)).2).2 (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z11 : Free v3.val := (firstChild prior h1).2
    have z12 : Free (@F.spec_error_1_1 v3).val := assembled (k:="spec_error_1") (xs:=[v3.val]) r719 ⟨z11, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1_1 v3) v4) := ⟨⟨i1, i2, (@total_spec_error_1_1 v3 d1).2⟩, ⟨before.1, before.2.1, z12⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z15 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z15⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.spec_error_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] := projected (k:="spec_error_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val]) r719 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "spec_error_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)) z3.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_object_1 v3)).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2 z4.2.1
    have z7 : Free (@F.res_throw_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val := @make_res_throw_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) z5.1
    have z8 : Free (@F.out_ter_2 v1 (@F.res_throw_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val := @make_out_ter_2 v1 (@F.res_throw_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) z4.1 z7
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_throw_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_error_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))) (@total_res_throw_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_error_or_cst_3 (@F.true_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.true_0).val,v2.val,v3.val] := projected (k:="spec_error_or_cst") (xs:=[(@F.true_0).val,v2.val,v3.val]) r720 i3 before.2.2
    have z4 : Free (@F.spec_error_1 v2).val := assembled (k:="spec_error") (xs:=[v2.val]) r718 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_error_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_error_1 v2 (Witness.total v2 rfl)).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 _v1 v2 v3 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_error_or_cst_3 (@F.false_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.false_0).val,v2.val,v3.val] := projected (k:="spec_error_or_cst") (xs:=[(@F.false_0).val,v2.val,v3.val]) r720 i3 before.2.2
    have z4 : Free (@F.resvalue_value_1 v3).val := @make_resvalue_value_1 v3 z3.2.2.1
    have z5 : Free (@F.res_normal_1 (@F.resvalue_value_1 v3)).val := @make_res_normal_1 (@F.resvalue_value_1 v3) z4
    have z6 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) before.1 z5
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) i1 (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (rest (rest (inputs "spec_error_or_cst" [(@F.false_0).val,v2.val,v3.val] i3))))).2).2).2, z6⟩, noMore⟩)
  (fun v0 v1 v2 v3 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z3 : FreeList [(@F.true_0).val,v2.val] := projected (k:="spec_error_or_void") (xs:=[(@F.true_0).val,v2.val]) r721 (@total_spec_error_or_void_2 (@F.true_0) v2 (@total_true_0).2 (Witness.total v2 rfl)).2 before.2.2
    have z4 : Free (@F.spec_error_1 v2).val := assembled (k:="spec_error") (xs:=[v2.val]) r718 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_error_1 v2) v3) := ⟨⟨i1, i2, (@total_spec_error_1 v2 (Witness.total v2 rfl)).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z7 : Free v3.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 _v1 _v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z4 : Free (@F.out_void_1 v0).val := @make_out_void_1 v0 before.1
    exact ⟨⟨(@total_out_void_1 v0 i1).2, z4⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 g2 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_build_error_2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val] := projected (k:="spec_build_error") (xs:=[v3.val,v4.val]) r540 i3 before.2.2
    have z4 : Free (@F.lit9).val := bounded_string (@F.lit9) (@total_lit9).2
    have z5 : Free (@F.object_new_2 v3 (@F.lit9)).val := @make_object_new_2 v3 (@F.lit9) z4
    have z6 : Free v2.val := moved g1 z5
    have z7 : Free (@F.object_alloc_2 v0 v2).val := @make_object_alloc_2 v0 v2 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v2 i1 (transfer g1 (@total_object_new_2 v3 (@F.lit9) (first (inputs "spec_build_error" [v3.val,v4.val] i3)) (@total_lit9).2).2) w_0_0 w_0_1 w_0_2 w_0_3).2) before.1 z6
    have z8 : Free (@F.sym42 .t_object_loc .t_state v5 v6).val := moved g2 z7
    have z9 : FreeList [v5.val,v6.val] := projected (k:=",") (xs:=[v5.val,v6.val]) r42 (transfer g2 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v2 i1 (transfer g1 (@total_object_new_2 v3 (@F.lit9) (first (inputs "spec_build_error" [v3.val,v4.val] i3)) (@total_lit9).2).2) w_0_0 w_0_1 w_0_2 w_0_3).2)) z8
    have z10 : Free (@F.spec_build_error_1_2 v5 v4).val := assembled (k:="spec_build_error_1") (xs:=[v5.val,v4.val]) r541 ⟨z9.1, z3.2.1, trivial⟩
    have h3 : Ready (.expr v6 v1 (F.spec_build_error_1_2 v5 v4) v7) := ⟨⟨(first (rest (inputs "," [v5.val,v6.val] (transfer g2 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v2 i1 (transfer g1 (@total_object_new_2 v3 (@F.lit9) (first (inputs "spec_build_error" [v3.val,v4.val] i3)) (@total_lit9).2).2) w_0_0 w_0_1 w_0_2 w_0_3).2))))), i2, (@total_spec_build_error_1_2 v5 v4 (Witness.total v5 rfl) (first (rest (inputs "spec_build_error" [v3.val,v4.val] i3)))).2⟩, ⟨z9.2.1, before.2.1, z10⟩⟩
    have d3 : v7.val.ok = true := (firstChild prior h3).1
    have z13 : Free v7.val := (firstChild prior h3).2
    exact ⟨⟨d3, z13⟩, oneMore h3⟩)
  (fun v0 _v1 v2 v3 _g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_build_error_1_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_build_error_1") (xs:=[v2.val,v3.val]) r541 i3 before.2.2
    have z6 : Free (@F.value_object_1 v2).val := @make_value_object_1 v2 z3.1
    have z7 : Free (@F.resvalue_value_1 (@F.value_object_1 v2)).val := @make_resvalue_value_1 (@F.value_object_1 v2) z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) z7
    have z9 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) before.1 z8
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) (@total_resvalue_value_1 (@F.value_object_1 v2) (@total_value_object_1 v2 (Witness.total v2 rfl)).2).2).2).2, z9⟩, noMore⟩)
  step

end JsProof.JSCert.Typed.NoSymbols
