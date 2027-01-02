import JSitePlainTransfer

namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total Total.Site Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily06 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family06 cfg g xs) : Transfer g xs :=
  Execution.Family06.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 _v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_3_5_3 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))) v4).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))).val,v4.val] := projected (k:="expr_array_3_5") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))).val,v4.val]) r208 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7)))) (first (rest (inputs "expr_array_3_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))).val,v4.val] i3))) z3.2.1
    have z8 : Free (@F.sym44).val := bounded_int (@F.sym44) (@total_sym44).2
    have z9 : Free (@F.expr_array_3_3 v3 v4 (@F.sym44)).val := assembled (k:="expr_array_3") (xs:=[v3.val,v4.val,(@F.sym44).val]) r203 ⟨z3.1, z3.2.2.1, z8, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.expr_array_3_3 v3 v4 (F.sym44)) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7)))).val] (first (rest (inputs "expr_array_3_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))).val,v4.val] i3))))), i2, (@total_expr_array_3_3 v3 v4 (@F.sym44) (Witness.total v3 rfl) (first (rest (rest (inputs "expr_array_3_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))).val,v4.val] i3)))) (@total_sym44).2).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z12 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z12⟩, oneMore h1⟩)
  (fun v0 _v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_add_length_3 v3 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] := projected (k:="expr_array_add_length") (xs:=[v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val]) r209 i3 before.2.2
    have z4 : FreeList [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] := @expose_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (rest (rest (inputs "expr_array_add_length" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))) z3.2.2.1
    have z7 : Free (@F.expr_array_add_length_0_2 v3 v5).val := assembled (k:="expr_array_add_length_0") (xs:=[v3.val,v5.val]) r210 ⟨z3.1, z3.2.1, trivial⟩
    have h1 : Ready (.expr v0 v2 (F.expr_array_add_length_0_2 v3 v5) v4) := ⟨⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (rest (rest (inputs "expr_array_add_length" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))))), i2, (@total_expr_array_add_length_0_2 v3 v5 (Witness.total v3 rfl) (first (rest (inputs "expr_array_add_length" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z10 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z10⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_add_length_0_2 v2 v5).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v5.val] := projected (k:="expr_array_add_length_0") (xs:=[v2.val,v5.val]) r210 i3 before.2.2
    have z4 : Free (@F.lit27).val := bounded_string (@F.lit27) (@total_lit27).2
    have z5 : Free (@F.spec_object_get_2 v2 (@F.lit27)).val := assembled (k:="spec_object_get") (xs:=[v2.val,(@F.lit27).val]) r828 ⟨z3.1, z4, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit27)) v3) := ⟨⟨i1, i2, (@total_spec_object_get_2 v2 (@F.lit27) (Witness.total v2 rfl) (@total_lit27).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z8 : Free v3.val := (firstChild prior h1).2
    have z9 : Free (@F.expr_array_add_length_1_3 v2 v5 v3).val := assembled (k:="expr_array_add_length_1") (xs:=[v2.val,v5.val,v3.val]) r211 ⟨z3.1, z3.2.1, z8, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.expr_array_add_length_1_3 v2 v5 v3) v4) := ⟨⟨i1, i2, (@total_expr_array_add_length_1_3 v2 v5 v3 (Witness.total v2 rfl) (first (rest (inputs "expr_array_add_length_0" [v2.val,v5.val] i3))) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z12 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_add_length_1_3 v3 v7 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] := projected (k:="expr_array_add_length_1") (xs:=[v3.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val]) r211 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (rest (rest (inputs "expr_array_add_length_1" [v3.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))) z3.2.2.1
    have z5 : FreeList [(@F.resvalue_value_1 v4).val] := @expose_res_normal_1 (@F.resvalue_value_1 v4) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_add_length_1" [v3.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))))) z4.2.1
    have z6 : FreeList [v4.val] := @expose_resvalue_value_1 v4 (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_add_length_1" [v3.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))))))) z5.1
    have z7 : Free (@F.spec_to_uint32_1 v4).val := assembled (k:="spec_to_uint32") (xs:=[v4.val]) r901 ⟨z6.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_to_uint32_1 v4) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_add_length_1" [v3.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))), i2, (@total_spec_to_uint32_1 v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_add_length_1" [v3.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z10 : Free v5.val := (firstChild prior h1).2
    have z11 : Free (@F.expr_array_add_length_2_3 v3 v5 v7).val := assembled (k:="expr_array_add_length_2") (xs:=[v3.val,v5.val,v7.val]) r212 ⟨z3.1, z10, z3.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.expr_array_add_length_2_3 v3 v5 v7) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_add_length_1" [v3.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))), i2, (@total_expr_array_add_length_2_3 v3 v5 v7 (Witness.total v3 rfl) d1 (first (rest (inputs "expr_array_add_length_1" [v3.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z14 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z14⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_add_length_2_3 v3 (@F.ret_2 .t_int v1 v5) v7).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.ret_2 .t_int v1 v5).val,v7.val] := projected (k:="expr_array_add_length_2") (xs:=[v3.val,(@F.ret_2 .t_int v1 v5).val,v7.val]) r212 i3 before.2.2
    have z4 : FreeList [v1.val,v5.val] := @expose_ret_2 .t_int v1 v5 (first (rest (inputs "expr_array_add_length_2" [v3.val,(@F.ret_2 .t_int v1 v5).val,v7.val] i3))) z3.2.1
    have z5 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7))).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7))) (SiteModel.Rep.clean (primNumber (@F.JsNumber_of_int_1 (@F.sym40 v5 v7)) (numberOfInt (@F.sym40 v5 v7) (plusRep v5 v7 (Stored.integerFits v5 (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_array_add_length_2" [v3.val,(@F.ret_2 .t_int v1 v5).val,v7.val] i3))))))) (Stored.integerFits v7 (first (rest (rest (inputs "expr_array_add_length_2" [v3.val,(@F.ret_2 .t_int v1 v5).val,v7.val] i3)))))))))
    have z6 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7)))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7))) z5
    have z7 : Free (@F.spec_to_uint32_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7))))).val := assembled (k:="spec_to_uint32") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7)))).val]) r901 ⟨z6, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_to_uint32_1 (F.JsNumber_of_int_1 (F.sym40 v5 v7))) v4) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_array_add_length_2" [v3.val,(@F.ret_2 .t_int v1 v5).val,v7.val] i3))))), i2, (@total_spec_to_uint32_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7)))) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7))) (primNumber (@F.JsNumber_of_int_1 (@F.sym40 v5 v7)) (numberOfInt (@F.sym40 v5 v7) (plusRep v5 v7 (Stored.integerFits v5 (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_array_add_length_2" [v3.val,(@F.ret_2 .t_int v1 v5).val,v7.val] i3))))))) (Stored.integerFits v7 (first (rest (rest (inputs "expr_array_add_length_2" [v3.val,(@F.ret_2 .t_int v1 v5).val,v7.val] i3))))))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z10 : Free v4.val := (firstChild prior h1).2
    have z11 : Free (@F.expr_array_add_length_3_2 v3 v4).val := assembled (k:="expr_array_add_length_3") (xs:=[v3.val,v4.val]) r213 ⟨z3.1, z10, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.expr_array_add_length_3_2 v3 v4) v6) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_array_add_length_2" [v3.val,(@F.ret_2 .t_int v1 v5).val,v7.val] i3))))), i2, (@total_expr_array_add_length_3_2 v3 v4 (Witness.total v3 rfl) d1).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z14 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z14⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_add_length_3_2 v3 (@F.ret_2 .t_int v0 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.ret_2 .t_int v0 v4).val] := projected (k:="expr_array_add_length_3") (xs:=[v3.val,(@F.ret_2 .t_int v0 v4).val]) r213 i3 before.2.2
    have z4 : FreeList [v0.val,v4.val] := @expose_ret_2 .t_int v0 v4 (first (rest (inputs "expr_array_add_length_3" [v3.val,(@F.ret_2 .t_int v0 v4).val] i3))) z3.2.1
    have z5 : Free (@F.lit27).val := bounded_string (@F.lit27) (@total_lit27).2
    have z6 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) (SiteModel.Rep.clean (primNumber (@F.JsNumber_of_int_1 v4) (numberOfInt v4 (Stored.integerFits v4 (first (rest (inputs "ret" [v0.val,v4.val] (first (rest (inputs "expr_array_add_length_3" [v3.val,(@F.ret_2 .t_int v0 v4).val] i3))))))))))
    have z7 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) z6
    have z8 : Free (@F.throw_false_0).val := bounded_bool (@F.throw_false_0) (@total_throw_false_0).2
    have z9 : Free (@F.spec_object_put_4 v3 (@F.lit27) (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.throw_false_0)).val := assembled (k:="spec_object_put") (xs:=[v3.val,(@F.lit27).val,(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))).val,(@F.throw_false_0).val]) r844 ⟨z3.1, z5, z7, z8, trivial⟩
    have h1 : Ready (.expr v0 v2 (F.spec_object_put_4 v3 (F.lit27) v4 (F.throw_false_0)) v6) := ⟨⟨(first (inputs "ret" [v0.val,v4.val] (first (rest (inputs "expr_array_add_length_3" [v3.val,(@F.ret_2 .t_int v0 v4).val] i3))))), i2, (@total_spec_object_put_4 v3 (@F.lit27) (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.throw_false_0) (Witness.total v3 rfl) (@total_lit27).2 (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) (primNumber (@F.JsNumber_of_int_1 v4) (numberOfInt v4 (Stored.integerFits v4 (first (rest (inputs "ret" [v0.val,v4.val] (first (rest (inputs "expr_array_add_length_3" [v3.val,(@F.ret_2 .t_int v0 v4).val] i3))))))))))) (@total_throw_false_0).2).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z12 : Free v6.val := (firstChild prior h1).2
    have z13 : Free (@F.expr_array_add_length_4_2 v3 v6).val := assembled (k:="expr_array_add_length_4") (xs:=[v3.val,v6.val]) r214 ⟨z3.1, z12, trivial⟩
    have h2 : Ready (.expr v0 v2 (F.expr_array_add_length_4_2 v3 v6) v5) := ⟨⟨(first (inputs "ret" [v0.val,v4.val] (first (rest (inputs "expr_array_add_length_3" [v3.val,(@F.ret_2 .t_int v0 v4).val] i3))))), i2, (@total_expr_array_add_length_4_2 v3 v6 (Witness.total v3 rfl) d1).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z16 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z16⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _gextra1 entry before _prior => by
    have i3 : (@F.expr_array_add_length_4_2 v3 (@F.out_ter_2 v1 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 v4).val] := projected (k:="expr_array_add_length_4") (xs:=[v3.val,(@F.out_ter_2 v1 v4).val]) r214 i3 before.2.2
    have z4 : FreeList [v1.val,v4.val] := @expose_out_ter_2 v1 v4 (first (rest (inputs "expr_array_add_length_4" [v3.val,(@F.out_ter_2 v1 v4).val] i3))) z3.2.1
    have z5 : Free (@F.value_object_1 v3).val := @make_value_object_1 v3 z3.1
    have z6 : Free (@F.resvalue_value_1 (@F.value_object_1 v3)).val := @make_resvalue_value_1 (@F.value_object_1 v3) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) z6
    have z8 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) z4.1 z7
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "out_ter" [v1.val,v4.val] (first (rest (inputs "expr_array_add_length_4" [v3.val,(@F.out_ter_2 v1 v4).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_object_1 v2)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val] := projected (k:="expr_object") (xs:=[v2.val]) r261 i3 before.2.2
    have z4 : Free (@F.prealloc_object_0).val := bounded_prealloc (@F.prealloc_object_0) (@total_prealloc_object_0).2
    have z5 : Free (@F.nil_0 .t_value).val := @make_nil_0 .t_value
    have z6 : Free (@F.spec_construct_prealloc_2 (@F.prealloc_object_0) (@F.nil_0 .t_value)).val := assembled (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_object_0).val,(@F.nil_0 .t_value).val]) r666 ⟨z4, z5, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v3) := ⟨⟨i1, i2, (@total_spec_construct_prealloc_2 (@F.prealloc_object_0) (@F.nil_0 .t_value) (@total_prealloc_object_0).2 (@total_nil_0 .t_value).2).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z9 : Free v3.val := (firstChild prior h1).2
    have z10 : Free (@F.expr_object_0_2 v3 v2).val := assembled (k:="expr_object_0") (xs:=[v3.val,v2.val]) r262 ⟨z9, z3.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.expr_object_0_2 v3 v2) v4) := ⟨⟨i1, i2, (@total_expr_object_0_2 v3 v2 d1 (first (inputs "expr_object" [v2.val] i3))).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z13 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_0_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] := projected (k:="expr_object_0") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val]) r262 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "expr_object_0" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)) z3.1
    have z7 : Free v3.val := bounded_object_loc v3 (Witness.total v3 rfl)
    have z8 : Free (@F.expr_object_1_2 v3 v4).val := assembled (k:="expr_object_1") (xs:=[v3.val,v4.val]) r263 ⟨z7, z3.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.expr_object_1_2 v3 v4) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "expr_object_0" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))), i2, (@total_expr_object_1_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "expr_object_0" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z11 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun v0 _v1 v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z3 : FreeList [v2.val,(@F.nil_0 (.pair .t_propname .t_propbody)).val] := projected (k:="expr_object_1") (xs:=[v2.val,(@F.nil_0 (.pair .t_propname .t_propbody)).val]) r263 (@total_expr_object_1_2 v2 (@F.nil_0 (.pair .t_propname .t_propbody)) (Witness.total v2 rfl) (@total_nil_0 (.pair .t_propname .t_propbody)).2).2 before.2.2
    have z4 : Free (@F.value_object_1 v2).val := @make_value_object_1 v2 z3.1
    have z5 : Free (@F.resvalue_value_1 (@F.value_object_1 v2)).val := @make_resvalue_value_1 (@F.value_object_1 v2) z4
    have z6 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) z5
    have z7 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) before.1 z6
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) (@total_resvalue_value_1 (@F.value_object_1 v2) (@total_value_object_1 v2 (Witness.total v2 rfl)).2).2).2).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_1_2 v3 (@F.sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6).val] := projected (k:="expr_object_1") (xs:=[v3.val,(@F.sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6).val]) r263 i3 before.2.2
    have z4 : FreeList [(@F.sym42 .t_propname .t_propbody v4 v5).val,v6.val] := @expose_sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6 rfl (first (rest (inputs "expr_object_1" [v3.val,(@F.sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6).val] i3))) z3.2.1
    have z5 : FreeList [v4.val,v5.val] := projected (k:=",") (xs:=[v4.val,v5.val]) r42 (first (inputs "::" [(@F.sym42 .t_propname .t_propbody v4 v5).val,v6.val] (first (rest (inputs "expr_object_1" [v3.val,(@F.sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6).val] i3))))) z4.1
    have z6 : Free (@F.string_of_propname_1 v4).val := bounded_string (@F.string_of_propname_1 v4) (Stored.readProperty v4 (first (inputs "," [v4.val,v5.val] (first (inputs "::" [(@F.sym42 .t_propname .t_propbody v4 v5).val,v6.val] (first (rest (inputs "expr_object_1" [v3.val,(@F.sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6).val] i3)))))))).2
    have z7 : Free v2.val := moved g1 z6
    have z8 : Free (@F.expr_object_2_4 v3 v2 v5 v6).val := assembled (k:="expr_object_2") (xs:=[v3.val,v2.val,v5.val,v6.val]) r264 ⟨z3.1, z7, z5.2.1, z4.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.expr_object_2_4 v3 v2 v5 v6) v7) := ⟨⟨i1, i2, (@total_expr_object_2_4 v3 v2 v5 v6 (Witness.total v3 rfl) (transfer g1 (Stored.readProperty v4 (first (inputs "," [v4.val,v5.val] (first (inputs "::" [(@F.sym42 .t_propname .t_propbody v4 v5).val,v6.val] (first (rest (inputs "expr_object_1" [v3.val,(@F.sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6).val] i3)))))))).2) (first (rest (inputs "," [v4.val,v5.val] (first (inputs "::" [(@F.sym42 .t_propname .t_propbody v4 v5).val,v6.val] (first (rest (inputs "expr_object_1" [v3.val,(@F.sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6).val] i3)))))))) (first (rest (inputs "::" [(@F.sym42 .t_propname .t_propbody v4 v5).val,v6.val] (first (rest (inputs "expr_object_1" [v3.val,(@F.sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6).val] i3))))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z11 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z11⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_2_4 v3 v4 (@F.propbody_val_1 v2) v5).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.propbody_val_1 v2).val,v5.val] := projected (k:="expr_object_2") (xs:=[v3.val,v4.val,(@F.propbody_val_1 v2).val,v5.val]) r264 i3 before.2.2
    have z4 : FreeList [v2.val] := projected (k:="propbody_val") (xs:=[v2.val]) r450 (first (rest (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_val_1 v2).val,v5.val] i3)))) z3.2.2.1
    have z5 : Free (@F.spec_expr_get_value_1 v2).val := assembled (k:="spec_expr_get_value") (xs:=[v2.val]) r724 ⟨z4.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_1 v2) v6) := ⟨⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (inputs "propbody_val" [v2.val] (first (rest (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_val_1 v2).val,v5.val] i3))))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    have z9 : Free (@F.expr_object_3_val_4 v3 v4 v6 v5).val := assembled (k:="expr_object_3_val") (xs:=[v3.val,v4.val,v6.val,v5.val]) r267 ⟨z3.1, z3.2.1, z8, z3.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.expr_object_3_val_4 v3 v4 v6 v5) v7) := ⟨⟨i1, i2, (@total_expr_object_3_val_4 v3 v4 v6 v5 (Witness.total v3 rfl) (first (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_val_1 v2).val,v5.val] i3))) d1 (first (rest (rest (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_val_1 v2).val,v5.val] i3)))))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z12 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_3_val_4 v3 v4 (@F.ret_2 .t_value v0 v6) v8).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val] := projected (k:="expr_object_3_val") (xs:=[v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val]) r267 i3 before.2.2
    have z4 : FreeList [v0.val,v6.val] := @expose_ret_2 .t_value v0 v6 (first (rest (rest (inputs "expr_object_3_val" [v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val] i3)))) z3.2.2.1
    have z5 : Free (@F.attributes_data_intro_4 v6 (@F.true_0) (@F.true_0) (@F.true_0)).val := @make_attributes_data_intro_4 v6 (@F.true_0) (@F.true_0) (@F.true_0) (SiteModel.Rep.clean (dataIntro v6 (@F.true_0) (@F.true_0) (@F.true_0) (Stored.valueFits v6 (first (rest (inputs "ret" [v0.val,v6.val] (first (rest (rest (inputs "expr_object_3_val" [v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val] i3)))))))) (@total_true_0).2 (@total_true_0).2 (@total_true_0).2)) z4.2.1
    have z6 : Free (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v6 (@F.true_0) (@F.true_0) (@F.true_0))).val := @make_attributes_data_of_1 (@F.attributes_data_intro_4 v6 (@F.true_0) (@F.true_0) (@F.true_0)) z5
    have z7 : Free v5.val := moved g1 z6
    have z8 : Free (@F.descriptor_of_attributes_1 v5).val := @make_descriptor_of_attributes_1 v5 (SiteModel.Rep.clean (description v5 (transferRep g1 (dataField (@F.attributes_data_intro_4 v6 (@F.true_0) (@F.true_0) (@F.true_0)) (dataIntro v6 (@F.true_0) (@F.true_0) (@F.true_0) (Stored.valueFits v6 (first (rest (inputs "ret" [v0.val,v6.val] (first (rest (rest (inputs "expr_object_3_val" [v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val] i3)))))))) (@total_true_0).2 (@total_true_0).2 (@total_true_0).2))))) z7
    have z9 : Free (@F.expr_object_4_4 v3 v4 (@F.descriptor_of_attributes_1 v5) v8).val := assembled (k:="expr_object_4") (xs:=[v3.val,v4.val,(@F.descriptor_of_attributes_1 v5).val,v8.val]) r268 ⟨z3.1, z3.2.1, z8, z3.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v2 (F.expr_object_4_4 v3 v4 v5 v8) v7) := ⟨⟨(first (inputs "ret" [v0.val,v6.val] (first (rest (rest (inputs "expr_object_3_val" [v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val] i3)))))), i2, (@total_expr_object_4_4 v3 v4 (@F.descriptor_of_attributes_1 v5) v8 (Witness.total v3 rfl) (first (rest (inputs "expr_object_3_val" [v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val] i3))) (SiteModel.Rep.clean (description v5 (transferRep g1 (dataField (@F.attributes_data_intro_4 v6 (@F.true_0) (@F.true_0) (@F.true_0)) (dataIntro v6 (@F.true_0) (@F.true_0) (@F.true_0) (Stored.valueFits v6 (first (rest (inputs "ret" [v0.val,v6.val] (first (rest (rest (inputs "expr_object_3_val" [v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val] i3)))))))) (@total_true_0).2 (@total_true_0).2 (@total_true_0).2))))) (first (rest (rest (rest (inputs "expr_object_3_val" [v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val] i3)))))).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z12 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z12⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_2_4 v3 v4 (@F.propbody_get_1 v2) v7).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.propbody_get_1 v2).val,v7.val] := projected (k:="expr_object_2") (xs:=[v3.val,v4.val,(@F.propbody_get_1 v2).val,v7.val]) r264 i3 before.2.2
    have z4 : FreeList [v2.val] := projected (k:="propbody_get") (xs:=[v2.val]) r448 (first (rest (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_get_1 v2).val,v7.val] i3)))) z3.2.2.1
    have z5 : Free (@F.nil_0 .t_string).val := @make_nil_0 .t_string
    have z6 : Free (@F.spec_create_new_function_in_3 v1 (@F.nil_0 .t_string) v2).val := assembled (k:="spec_create_new_function_in") (xs:=[v1.val,(@F.nil_0 .t_string).val,v2.val]) r677 ⟨before.2.1, z5, z4.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_create_new_function_in_3 v1 (F.nil_0) v2) v6) := ⟨⟨i1, i2, (@total_spec_create_new_function_in_3 v1 (@F.nil_0 .t_string) v2 i2 (@total_nil_0 .t_string).2 (first (inputs "propbody_get" [v2.val] (first (rest (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_get_1 v2).val,v7.val] i3))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z9 : Free v6.val := (firstChild prior h1).2
    have z10 : Free (@F.expr_object_3_get_4 v3 v4 v6 v7).val := assembled (k:="expr_object_3_get") (xs:=[v3.val,v4.val,v6.val,v7.val]) r265 ⟨z3.1, z3.2.1, z9, z3.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.expr_object_3_get_4 v3 v4 v6 v7) v5) := ⟨⟨i1, i2, (@total_expr_object_3_get_4 v3 v4 v6 v7 (Witness.total v3 rfl) (first (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_get_1 v2).val,v7.val] i3))) d1 (first (rest (rest (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_get_1 v2).val,v7.val] i3)))))).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z13 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 gextra1 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_3_get_4 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))) v7).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] := projected (k:="expr_object_3_get") (xs:=[v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val]) r265 i3 before.2.2
    have z4 : FreeList [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] := @expose_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6)) (first (rest (rest (inputs "expr_object_3_get" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] i3)))) z3.2.2.1
    have z7 : Free (@F.None_0 .t_value).val := assembled (k:="None") (xs:=[]) r69 trivial
    have z8 : Free (@F.descriptor_intro_6 (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.Some_1 .t_value v6) (@F.None_0 .t_value) (@F.Some_1 .t_bool (@F.true_0)) (@F.Some_1 .t_bool (@F.true_0))).val := @make_descriptor_intro_6 (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.Some_1 .t_value v6) (@F.None_0 .t_value) (@F.Some_1 .t_bool (@F.true_0)) (@F.Some_1 .t_bool (@F.true_0)) z7
    have z9 : Free v3.val := moved g1 z8
    have z10 : Free (@F.expr_object_4_4 v4 v5 v3 v7).val := assembled (k:="expr_object_4") (xs:=[v4.val,v5.val,v3.val,v7.val]) r268 ⟨z3.1, z3.2.1, z9, z3.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v2 (F.expr_object_4_4 v4 v5 v3 v7) v8) := ⟨⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (inputs "expr_object_3_get" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] i3)))))), i2, (repair_get_child v0 v3 v4 v5 v6 v7 i3 gextra1 g1).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v8.val.ok = true := (firstChild prior h2).1
    have z13 : Free v8.val := (firstChild prior h2).2
    exact ⟨⟨d2, z13⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_2_4 v2 v3 (@F.propbody_set_2 v8 v7) v4).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,(@F.propbody_set_2 v8 v7).val,v4.val] := projected (k:="expr_object_2") (xs:=[v2.val,v3.val,(@F.propbody_set_2 v8 v7).val,v4.val]) r264 i3 before.2.2
    have z4 : FreeList [v8.val,v7.val] := projected (k:="propbody_set") (xs:=[v8.val,v7.val]) r449 (first (rest (rest (inputs "expr_object_2" [v2.val,v3.val,(@F.propbody_set_2 v8 v7).val,v4.val] i3)))) z3.2.2.1
    have z5 : Free (@F.spec_create_new_function_in_3 v1 v8 v7).val := assembled (k:="spec_create_new_function_in") (xs:=[v1.val,v8.val,v7.val]) r677 ⟨before.2.1, z4.1, z4.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_create_new_function_in_3 v1 v8 v7) v6) := ⟨⟨i1, i2, (@total_spec_create_new_function_in_3 v1 v8 v7 i2 (first (inputs "propbody_set" [v8.val,v7.val] (first (rest (rest (inputs "expr_object_2" [v2.val,v3.val,(@F.propbody_set_2 v8 v7).val,v4.val] i3)))))) (first (rest (inputs "propbody_set" [v8.val,v7.val] (first (rest (rest (inputs "expr_object_2" [v2.val,v3.val,(@F.propbody_set_2 v8 v7).val,v4.val] i3)))))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    have z9 : Free (@F.expr_object_3_set_4 v2 v3 v6 v4).val := assembled (k:="expr_object_3_set") (xs:=[v2.val,v3.val,v6.val,v4.val]) r266 ⟨z3.1, z3.2.1, z8, z3.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.expr_object_3_set_4 v2 v3 v6 v4) v5) := ⟨⟨i1, i2, (@total_expr_object_3_set_4 v2 v3 v6 v4 (Witness.total v2 rfl) (first (rest (inputs "expr_object_2" [v2.val,v3.val,(@F.propbody_set_2 v8 v7).val,v4.val] i3))) d1 (first (rest (rest (rest (inputs "expr_object_2" [v2.val,v3.val,(@F.propbody_set_2 v8 v7).val,v4.val] i3)))))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z12 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 gextra1 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_3_set_4 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))) v7).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] := projected (k:="expr_object_3_set") (xs:=[v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val]) r266 i3 before.2.2
    have z4 : FreeList [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] := @expose_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6)) (first (rest (rest (inputs "expr_object_3_set" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] i3)))) z3.2.2.1
    have z7 : Free (@F.None_0 .t_value).val := assembled (k:="None") (xs:=[]) r69 trivial
    have z8 : Free (@F.descriptor_intro_6 (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.None_0 .t_value) (@F.Some_1 .t_value v6) (@F.Some_1 .t_bool (@F.true_0)) (@F.Some_1 .t_bool (@F.true_0))).val := @make_descriptor_intro_6 (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.None_0 .t_value) (@F.Some_1 .t_value v6) (@F.Some_1 .t_bool (@F.true_0)) (@F.Some_1 .t_bool (@F.true_0)) z7
    have z9 : Free v3.val := moved g1 z8
    have z10 : Free (@F.expr_object_4_4 v4 v5 v3 v7).val := assembled (k:="expr_object_4") (xs:=[v4.val,v5.val,v3.val,v7.val]) r268 ⟨z3.1, z3.2.1, z9, z3.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v2 (F.expr_object_4_4 v4 v5 v3 v7) v8) := ⟨⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (inputs "expr_object_3_set" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] i3)))))), i2, (repair_set_child v0 v3 v4 v5 v6 v7 i3 gextra1 g1).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v8.val.ok = true := (firstChild prior h2).1
    have z13 : Free v8.val := (firstChild prior h2).2
    exact ⟨⟨d2, z13⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_4_4 v3 v4 v2 v5).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v2.val,v5.val] := projected (k:="expr_object_4") (xs:=[v3.val,v4.val,v2.val,v5.val]) r268 i3 before.2.2
    have z4 : Free (@F.false_0).val := bounded_bool (@F.false_0) (@total_false_0).2
    have z5 : Free (@F.spec_object_define_own_prop_4 v3 v4 v2 (@F.false_0)).val := assembled (k:="spec_object_define_own_prop") (xs:=[v3.val,v4.val,v2.val,(@F.false_0).val]) r788 ⟨z3.1, z3.2.1, z3.2.2.1, z4, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_4 v3 v4 v2 (F.false_0)) v7) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_4 v3 v4 v2 (@F.false_0) (Witness.total v3 rfl) (first (rest (inputs "expr_object_4" [v3.val,v4.val,v2.val,v5.val] i3))) (first (rest (rest (inputs "expr_object_4" [v3.val,v4.val,v2.val,v5.val] i3)))) (@total_false_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z8 : Free v7.val := (firstChild prior h1).2
    have z9 : Free (@F.expr_object_5_3 v3 v5 v7).val := assembled (k:="expr_object_5") (xs:=[v3.val,v5.val,v7.val]) r269 ⟨z3.1, z3.2.2.2.1, z8, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.expr_object_5_3 v3 v5 v7) v6) := ⟨⟨i1, i2, (@total_expr_object_5_3 v3 v5 v7 (Witness.total v3 rfl) (first (rest (rest (rest (inputs "expr_object_4" [v3.val,v4.val,v2.val,v5.val] i3))))) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z12 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_5_3 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val] := projected (k:="expr_object_5") (xs:=[v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val]) r269 i3 before.2.2
    have z4 : FreeList [v0.val,(@F.res_normal_1 v3).val] := @expose_out_ter_2 v0 (@F.res_normal_1 v3) (first (rest (rest (inputs "expr_object_5" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val] i3)))) z3.2.2.1
    have z6 : Free (@F.expr_object_1_2 v4 v5).val := assembled (k:="expr_object_1") (xs:=[v4.val,v5.val]) r263 ⟨z3.1, z3.2.1, trivial⟩
    have h1 : Ready (.expr v0 v2 (F.expr_object_1_2 v4 v5) v6) := ⟨⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 v3).val] (first (rest (rest (inputs "expr_object_5" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val] i3)))))), i2, (@total_expr_object_1_2 v4 v5 (Witness.total v4 rfl) (first (rest (inputs "expr_object_5" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val] i3)))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z9 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_member_2 v3 v0)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v0.val] := projected (k:="expr_member") (xs:=[v3.val,v0.val]) r257 i3 before.2.2
    have z4 : Free (@F.literal_string_1 v0).val := assembled (k:="literal_string") (xs:=[v0.val]) r308 ⟨z3.2.1, trivial⟩
    have z5 : Free (@F.expr_literal_1 (@F.literal_string_1 v0)).val := assembled (k:="expr_literal") (xs:=[(@F.literal_string_1 v0).val]) r256 ⟨z4, trivial⟩
    have z6 : Free (@F.expr_access_2 v3 (@F.expr_literal_1 (@F.literal_string_1 v0))).val := assembled (k:="expr_access") (xs:=[v3.val,(@F.expr_literal_1 (@F.literal_string_1 v0)).val]) r194 ⟨z3.1, z5, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.expr_access_2 v3 (F.expr_literal_1 (F.literal_string_1 v0))) v4) := ⟨⟨i1, i2, (@total_expr_access_2 v3 (@F.expr_literal_1 (@F.literal_string_1 v0)) (first (inputs "expr_member" [v3.val,v0.val] i3)) (@total_expr_literal_1 (@F.literal_string_1 v0) (@total_literal_string_1 v0 (first (rest (inputs "expr_member" [v3.val,v0.val] i3)))).2).2).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z9 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_access_2 v2 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="expr_access") (xs:=[v2.val,v3.val]) r194 i3 before.2.2
    have z4 : Free (@F.spec_expr_get_value_1 v2).val := assembled (k:="spec_expr_get_value") (xs:=[v2.val]) r724 ⟨z3.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (inputs "expr_access" [v2.val,v3.val] i3))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    have z8 : Free (@F.expr_access_1_2 v4 v3).val := assembled (k:="expr_access_1") (xs:=[v4.val,v3.val]) r195 ⟨z7, z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.expr_access_1_2 v4 v3) v5) := ⟨⟨i1, i2, (@total_expr_access_1_2 v4 v3 d1 (first (rest (inputs "expr_access" [v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z11 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_access_1_2 (@F.ret_2 .t_value v1 v3) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.ret_2 .t_value v1 v3).val,v4.val] := projected (k:="expr_access_1") (xs:=[(@F.ret_2 .t_value v1 v3).val,v4.val]) r195 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_ret_2 .t_value v1 v3 (first (inputs "expr_access_1" [(@F.ret_2 .t_value v1 v3).val,v4.val] i3)) z3.1
    have z5 : Free (@F.spec_expr_get_value_1 v4).val := assembled (k:="spec_expr_get_value") (xs:=[v4.val]) r724 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_expr_get_value_1 v4) v5) := ⟨⟨(first (inputs "ret" [v1.val,v3.val] (first (inputs "expr_access_1" [(@F.ret_2 .t_value v1 v3).val,v4.val] i3)))), i2, (@total_spec_expr_get_value_1 v4 (first (rest (inputs "expr_access_1" [(@F.ret_2 .t_value v1 v3).val,v4.val] i3)))).2⟩, ⟨z4.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    have z9 : Free (@F.expr_access_2_2 v3 v5).val := assembled (k:="expr_access_2") (xs:=[v3.val,v5.val]) r196 ⟨z4.2.1, z8, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.expr_access_2_2 v3 v5) v6) := ⟨⟨(first (inputs "ret" [v1.val,v3.val] (first (inputs "expr_access_1" [(@F.ret_2 .t_value v1 v3).val,v4.val] i3)))), i2, (@total_expr_access_2_2 v3 v5 (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "expr_access_1" [(@F.ret_2 .t_value v1 v3).val,v4.val] i3))))) d1).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z12 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_access_2_2 v3 (@F.ret_2 .t_value v1 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.ret_2 .t_value v1 v4).val] := projected (k:="expr_access_2") (xs:=[v3.val,(@F.ret_2 .t_value v1 v4).val]) r196 i3 before.2.2
    have z4 : FreeList [v1.val,v4.val] := @expose_ret_2 .t_value v1 v4 (first (rest (inputs "expr_access_2" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))) z3.2.1
    have z5 : Free (@F.spec_check_object_coercible_1 v3).val := assembled (k:="spec_check_object_coercible") (xs:=[v3.val]) r657 ⟨z3.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_check_object_coercible_1 v3) v5) := ⟨⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_access_2" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))))), i2, (@total_spec_check_object_coercible_1 v3 (first (inputs "expr_access_2" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))).2⟩, ⟨z4.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    have z9 : Free (@F.expr_access_3_3 v3 v5 v4).val := assembled (k:="expr_access_3") (xs:=[v3.val,v5.val,v4.val]) r197 ⟨z3.1, z8, z4.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.expr_access_3_3 v3 v5 v4) v6) := ⟨⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_access_2" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))))), i2, (@total_expr_access_3_3 v3 v5 v4 (first (inputs "expr_access_2" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3)) d1 (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_access_2" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))))))).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z12 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_access_3_3 v3 (@F.out_void_1 v1) v4).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_void_1 v1).val,v4.val] := projected (k:="expr_access_3") (xs:=[v3.val,(@F.out_void_1 v1).val,v4.val]) r197 i3 before.2.2
    have z4 : FreeList [v1.val] := @expose_out_void_1 v1 (first (rest (inputs "expr_access_3" [v3.val,(@F.out_void_1 v1).val,v4.val] i3))) z3.2.1
    have z5 : Free (@F.spec_to_string_1 v4).val := assembled (k:="spec_to_string") (xs:=[v4.val]) r898 ⟨z3.2.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_to_string_1 v4) v5) := ⟨⟨(first (inputs "out_void" [v1.val] (first (rest (inputs "expr_access_3" [v3.val,(@F.out_void_1 v1).val,v4.val] i3))))), i2, (@total_spec_to_string_1 v4 (first (rest (rest (inputs "expr_access_3" [v3.val,(@F.out_void_1 v1).val,v4.val] i3))))).2⟩, ⟨z4.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    have z9 : Free (@F.expr_access_4_2 v3 v5).val := assembled (k:="expr_access_4") (xs:=[v3.val,v5.val]) r198 ⟨z3.1, z8, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.expr_access_4_2 v3 v5) v6) := ⟨⟨(first (inputs "out_void" [v1.val] (first (rest (inputs "expr_access_3" [v3.val,(@F.out_void_1 v1).val,v4.val] i3))))), i2, (@total_expr_access_4_2 v3 v5 (first (inputs "expr_access_3" [v3.val,(@F.out_void_1 v1).val,v4.val] i3)) d1).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z12 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  step

theorem transferFamily07 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family07 cfg g xs) : Transfer g xs :=
  Execution.Family07.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 g1 entry before _prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_access_4_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] := projected (k:="expr_access_4") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val]) r198 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (first (rest (inputs "expr_access_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))) z3.2.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "expr_access_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))) z4.2.1
    have z6 : FreeList [(@F.value_prim_1 (@F.prim_string_1 v4)).val] := @expose_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "expr_access_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))) z5.1
    have z7 : FreeList [(@F.prim_string_1 v4).val] := @expose_value_prim_1 (@F.prim_string_1 v4) (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "expr_access_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))) z6.1
    have z8 : FreeList [v4.val] := @expose_prim_string_1 v4 (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "expr_access_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))))) z7.1
    have z9 : Free (@F.execution_ctx_strict_1 v2).val := bounded_bool (@F.execution_ctx_strict_1 v2) (by exact (@total_execution_ctx_strict_1 v2 i2 (by rw [widthContext v2 (Stored.contextFits v2 i2)]; decide)).2)
    have z10 : Free (@F.ref_create_value_3 v3 v4 (@F.execution_ctx_strict_1 v2)).val := @make_ref_create_value_3 v3 v4 (@F.execution_ctx_strict_1 v2) z3.1 z8.1 z9
    have z11 : Free v5.val := moved g1 z10
    have z12 : Free (@F.resvalue_ref_1 v5).val := @make_resvalue_ref_1 v5 z11
    have z13 : Free (@F.res_normal_1 (@F.resvalue_ref_1 v5)).val := @make_res_normal_1 (@F.resvalue_ref_1 v5) z12
    have z14 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v5))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v5)) z4.1 z13
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v5)) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "expr_access_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))) (@total_res_normal_1 (@F.resvalue_ref_1 v5) (@total_resvalue_ref_1 v5 (transfer g1 (@total_ref_create_value_3 v3 v4 (@F.execution_ctx_strict_1 v2) (first (inputs "expr_access_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "expr_access_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))))))) (by exact (@total_execution_ctx_strict_1 v2 i2 (by rw [widthContext v2 (Stored.contextFits v2 i2)]; decide)).2)).2)).2).2).2, z14⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_new_2 v2 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="expr_new") (xs:=[v2.val,v3.val]) r258 i3 before.2.2
    have z4 : Free (@F.spec_expr_get_value_1 v2).val := assembled (k:="spec_expr_get_value") (xs:=[v2.val]) r724 ⟨z3.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (inputs "expr_new" [v2.val,v3.val] i3))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    have z8 : Free (@F.expr_new_1_2 v4 v3).val := assembled (k:="expr_new_1") (xs:=[v4.val,v3.val]) r259 ⟨z7, z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.expr_new_1_2 v4 v3) v5) := ⟨⟨i1, i2, (@total_expr_new_1_2 v4 v3 d1 (first (rest (inputs "expr_new" [v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z11 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_new_1_2 (@F.ret_2 .t_value v1 v4) v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.ret_2 .t_value v1 v4).val,v3.val] := projected (k:="expr_new_1") (xs:=[(@F.ret_2 .t_value v1 v4).val,v3.val]) r259 i3 before.2.2
    have z4 : FreeList [v1.val,v4.val] := @expose_ret_2 .t_value v1 v4 (first (inputs "expr_new_1" [(@F.ret_2 .t_value v1 v4).val,v3.val] i3)) z3.1
    have z5 : Free (@F.spec_list_expr_1 v3).val := assembled (k:="spec_list_expr") (xs:=[v3.val]) r769 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_list_expr_1 v3) v5) := ⟨⟨(first (inputs "ret" [v1.val,v4.val] (first (inputs "expr_new_1" [(@F.ret_2 .t_value v1 v4).val,v3.val] i3)))), i2, (@total_spec_list_expr_1 v3 (first (rest (inputs "expr_new_1" [(@F.ret_2 .t_value v1 v4).val,v3.val] i3)))).2⟩, ⟨z4.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    have z9 : Free (@F.expr_new_2_2 v4 v5).val := assembled (k:="expr_new_2") (xs:=[v4.val,v5.val]) r260 ⟨z4.2.1, z8, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.expr_new_2_2 v4 v5) v6) := ⟨⟨(first (inputs "ret" [v1.val,v4.val] (first (inputs "expr_new_1" [(@F.ret_2 .t_value v1 v4).val,v3.val] i3)))), i2, (@total_expr_new_2_2 v4 v5 (first (rest (inputs "ret" [v1.val,v4.val] (first (inputs "expr_new_1" [(@F.ret_2 .t_value v1 v4).val,v3.val] i3))))) d1).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z12 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_new_2_2 v4 (@F.ret_2 (.seq .t_value) v0 v5)).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,(@F.ret_2 (.seq .t_value) v0 v5).val] := projected (k:="expr_new_2") (xs:=[v4.val,(@F.ret_2 (.seq .t_value) v0 v5).val]) r260 i3 before.2.2
    have z4 : FreeList [v0.val,v5.val] := @expose_ret_2 (.seq .t_value) v0 v5 (first (rest (inputs "expr_new_2" [v4.val,(@F.ret_2 (.seq .t_value) v0 v5).val] i3))) z3.2.1
    have z5 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z6 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z5, trivial⟩
    have h2 : Ready (.expr v0 v2 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨⟨(first (inputs "ret" [v0.val,v5.val] (first (rest (inputs "expr_new_2" [v4.val,(@F.ret_2 (.seq .t_value) v0 v5).val] i3))))), i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z9 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_new_2_2 (@F.value_object_1 v4) (@F.ret_2 (.seq .t_value) v0 v5)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.value_object_1 v4).val,(@F.ret_2 (.seq .t_value) v0 v5).val] := projected (k:="expr_new_2") (xs:=[(@F.value_object_1 v4).val,(@F.ret_2 (.seq .t_value) v0 v5).val]) r260 i3 before.2.2
    have z4 : FreeList [v0.val,v5.val] := @expose_ret_2 (.seq .t_value) v0 v5 (first (rest (inputs "expr_new_2" [(@F.value_object_1 v4).val,(@F.ret_2 (.seq .t_value) v0 v5).val] i3))) z3.2.1
    have z6 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z7 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z6, trivial⟩
    have h2 : Ready (.expr v0 v2 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_construct__0).val,v0.val,v4.val,(@F.None_0 .t_construct).val] (positive g1)))), i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z10 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_new_2_2 (@F.value_object_1 v3) (@F.ret_2 (.seq .t_value) v0 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.value_object_1 v3).val,(@F.ret_2 (.seq .t_value) v0 v4).val] := projected (k:="expr_new_2") (xs:=[(@F.value_object_1 v3).val,(@F.ret_2 (.seq .t_value) v0 v4).val]) r260 i3 before.2.2
    have z4 : FreeList [v0.val,v4.val] := @expose_ret_2 (.seq .t_value) v0 v4 (first (rest (inputs "expr_new_2" [(@F.value_object_1 v3).val,(@F.ret_2 (.seq .t_value) v0 v4).val] i3))) z3.2.1
    have z5 : Free v3.val := bounded_object_loc v3 (Witness.total v3 rfl)
    have z6 : Free (@F.spec_construct_2 v3 v4).val := assembled (k:="spec_construct") (xs:=[v3.val,v4.val]) r658 ⟨z5, z4.2.1, trivial⟩
    have h1 : Ready (.expr v0 v2 (F.spec_construct_2 v3 v4) v5) := ⟨⟨(first (inputs "ret" [v0.val,v4.val] (first (rest (inputs "expr_new_2" [(@F.value_object_1 v3).val,(@F.ret_2 (.seq .t_value) v0 v4).val] i3))))), i2, (@total_spec_construct_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "ret" [v0.val,v4.val] (first (rest (inputs "expr_new_2" [(@F.value_object_1 v3).val,(@F.ret_2 (.seq .t_value) v0 v4).val] i3))))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z9 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_call_2 v2 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="expr_call") (xs:=[v2.val,v3.val]) r232 i3 before.2.2
    have h1 : Ready (.expr v0 v1 v2 v4) := ⟨⟨i1, i2, (first (inputs "expr_call" [v2.val,v3.val] i3))⟩, ⟨before.1, before.2.1, z3.1⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z6 : Free v4.val := (firstChild prior h1).2
    have z7 : Free (@F.is_syntactic_eval_1 v2).val := bounded_bool (@F.is_syntactic_eval_1 v2) (@total_is_syntactic_eval_1 v2 (first (inputs "expr_call" [v2.val,v3.val] i3))).2
    have z8 : Free (@F.expr_call_1_3 v4 (@F.is_syntactic_eval_1 v2) v3).val := assembled (k:="expr_call_1") (xs:=[v4.val,(@F.is_syntactic_eval_1 v2).val,v3.val]) r233 ⟨z6, z7, z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.expr_call_1_3 v4 (F.is_syntactic_eval_1 v2) v3) v5) := ⟨⟨i1, i2, (@total_expr_call_1_3 v4 (@F.is_syntactic_eval_1 v2) v3 d1 (@total_is_syntactic_eval_1 v2 (first (inputs "expr_call" [v2.val,v3.val] i3))).2 (first (rest (inputs "expr_call" [v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z11 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_call_1_3 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] := projected (k:="expr_call_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val]) r233 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 v3).val] := @expose_out_ter_2 v1 (@F.res_normal_1 v3) (first (inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] i3)) z3.1
    have z5 : FreeList [v3.val] := @expose_res_normal_1 v3 (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] i3))))) z4.2.1
    have z6 : Free (@F.spec_get_value_1 v3).val := assembled (k:="spec_get_value") (xs:=[v3.val]) r762 ⟨z5.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_get_value_1 v3) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] i3)))), i2, (@total_spec_get_value_1 v3 (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] i3)))))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z9 : Free v6.val := (firstChild prior h1).2
    have z10 : Free (@F.expr_call_2_4 (@F.res_normal_1 v3) v4 v5 v6).val := assembled (k:="expr_call_2") (xs:=[(@F.res_normal_1 v3).val,v4.val,v5.val,v6.val]) r234 ⟨z4.2.1, z3.2.1, z3.2.2.1, z9, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.expr_call_2_4 v3 v4 v5 v6) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] i3)))), i2, (@total_expr_call_2_4 (@F.res_normal_1 v3) v4 v5 v6 (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] i3))))) (first (rest (inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] i3))) (first (rest (rest (inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] i3)))) d1).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z13 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_call_2_4 (@F.res_normal_1 v3) v6 v5 (@F.ret_2 .t_value v1 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] := projected (k:="expr_call_2") (xs:=[(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val]) r234 i3 before.2.2
    have z5 : FreeList [v1.val,v4.val] := @expose_ret_2 .t_value v1 v4 (first (rest (rest (rest (inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] i3))))) z3.2.2.2.1
    have z6 : Free (@F.spec_list_expr_1 v5).val := assembled (k:="spec_list_expr") (xs:=[v5.val]) r769 ⟨z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_list_expr_1 v5) v7) := ⟨⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (rest (rest (inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] i3))))))), i2, (@total_spec_list_expr_1 v5 (first (rest (rest (inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] i3))))).2⟩, ⟨z5.1, before.2.1, z6⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z9 : Free v7.val := (firstChild prior h1).2
    have z10 : Free (@F.expr_call_3_4 (@F.res_normal_1 v3) v4 v6 v7).val := assembled (k:="expr_call_3") (xs:=[(@F.res_normal_1 v3).val,v4.val,v6.val,v7.val]) r235 ⟨z3.1, z5.2.1, z3.2.1, z9, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.expr_call_3_4 v3 v4 v6 v7) v8) := ⟨⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (rest (rest (inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] i3))))))), i2, (@total_expr_call_3_4 (@F.res_normal_1 v3) v4 v6 v7 (first (inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] i3)) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (rest (rest (inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] i3)))))))) (first (rest (inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] i3))) d1).2⟩, ⟨z5.1, before.2.1, z10⟩⟩
    have d2 : v8.val.ok = true := (later prior h2).1
    have z13 : Free v8.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_call_3_4 (@F.res_normal_1 v4) v5 v6 (@F.ret_2 (.seq .t_value) v1 v7)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.res_normal_1 v4).val,v5.val,v6.val,(@F.ret_2 (.seq .t_value) v1 v7).val] := projected (k:="expr_call_3") (xs:=[(@F.res_normal_1 v4).val,v5.val,v6.val,(@F.ret_2 (.seq .t_value) v1 v7).val]) r235 i3 before.2.2
    have z5 : FreeList [v1.val,v7.val] := @expose_ret_2 (.seq .t_value) v1 v7 (first (rest (rest (rest (inputs "expr_call_3" [(@F.res_normal_1 v4).val,v5.val,v6.val,(@F.ret_2 (.seq .t_value) v1 v7).val] i3))))) z3.2.2.2.1
    have z6 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z7 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z6, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨⟨(first (inputs "ret" [v1.val,v7.val] (first (rest (rest (rest (inputs "expr_call_3" [(@F.res_normal_1 v4).val,v5.val,v6.val,(@F.ret_2 (.seq .t_value) v1 v7).val] i3))))))), i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨z5.1, before.2.1, z7⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z10 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 g1 entry before prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.expr_call_3_4 (@F.res_normal_1 v5) (@F.value_object_1 v0) v6 (@F.ret_2 (.seq .t_value) v2 v7)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.res_normal_1 v5).val,(@F.value_object_1 v0).val,v6.val,(@F.ret_2 (.seq .t_value) v2 v7).val] := projected (k:="expr_call_3") (xs:=[(@F.res_normal_1 v5).val,(@F.value_object_1 v0).val,v6.val,(@F.ret_2 (.seq .t_value) v2 v7).val]) r235 i3 before.2.2
    have z5 : FreeList [v2.val,v7.val] := @expose_ret_2 (.seq .t_value) v2 v7 (first (rest (rest (rest (inputs "expr_call_3" [(@F.res_normal_1 v5).val,(@F.value_object_1 v0).val,v6.val,(@F.ret_2 (.seq .t_value) v2 v7).val] i3))))) z3.2.2.2.1
    have z6 : Free v0.val := bounded_object_loc v0 (Witness.total v0 rfl)
    have z7 : Free (@F.expr_call_4_4 (@F.res_normal_1 v5) v0 v6 v7).val := assembled (k:="expr_call_4") (xs:=[(@F.res_normal_1 v5).val,v0.val,v6.val,v7.val]) r236 ⟨z3.1, z6, z3.2.2.1, z5.2.1, trivial⟩
    have h2 : Ready (.expr v2 v3 (F.expr_call_4_4 v5 v0 v6 v7) v4) := ⟨⟨(first (inputs "is_callable" [v2.val,(@F.value_object_1 v0).val] (positive g1))), i2, (@total_expr_call_4_4 (@F.res_normal_1 v5) v0 v6 v7 (first (inputs "expr_call_3" [(@F.res_normal_1 v5).val,(@F.value_object_1 v0).val,v6.val,(@F.ret_2 (.seq .t_value) v2 v7).val] i3)) (Witness.total v0 rfl) (first (rest (rest (inputs "expr_call_3" [(@F.res_normal_1 v5).val,(@F.value_object_1 v0).val,v6.val,(@F.ret_2 (.seq .t_value) v2 v7).val] i3)))) (first (rest (inputs "ret" [v2.val,v7.val] (first (rest (rest (rest (inputs "expr_call_3" [(@F.res_normal_1 v5).val,(@F.value_object_1 v0).val,v6.val,(@F.ret_2 (.seq .t_value) v2 v7).val] i3))))))))).2⟩, ⟨z5.1, before.2.1, z7⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z10 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 g2 entry before prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_call_4_4 (@F.res_normal_1 (@F.resvalue_ref_1 v4)) v5 v6 v7).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.res_normal_1 (@F.resvalue_ref_1 v4)).val,v5.val,v6.val,v7.val] := projected (k:="expr_call_4") (xs:=[(@F.res_normal_1 (@F.resvalue_ref_1 v4)).val,v5.val,v6.val,v7.val]) r236 i3 before.2.2
    have z4 : FreeList [(@F.resvalue_ref_1 v4).val] := @expose_res_normal_1 (@F.resvalue_ref_1 v4) (first (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_ref_1 v4)).val,v5.val,v6.val,v7.val] i3)) z3.1
    have z5 : FreeList [v4.val] := @expose_resvalue_ref_1 v4 (first (inputs "res_normal" [(@F.resvalue_ref_1 v4).val] (first (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_ref_1 v4)).val,v5.val,v6.val,v7.val] i3)))) z4.1
    have z6 : Free v0.val := refValue v4 v0 g2 z5.1
    have z7 : Free (@F.resvalue_value_1 v0).val := @make_resvalue_value_1 v0 z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 v0)).val := @make_res_normal_1 (@F.resvalue_value_1 v0) z7
    have z9 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v0))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v0)) before.1 z8
    have z10 : Free (@F.expr_call_5_4 v5 v6 v7 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v0)))).val := assembled (k:="expr_call_5") (xs:=[v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v0))).val]) r237 ⟨z3.2.1, z3.2.2.1, z3.2.2.2.1, z9, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.expr_call_5_4 v5 v6 v7 (F.out_ter_2 v1 v0)) v3) := ⟨⟨i1, i2, (@total_expr_call_5_4 v5 v6 v7 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v0))) (Witness.total v5 rfl) (first (rest (rest (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_ref_1 v4)).val,v5.val,v6.val,v7.val] i3)))) (first (rest (rest (rest (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_ref_1 v4)).val,v5.val,v6.val,v7.val] i3))))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v0)) i1 (@total_res_normal_1 (@F.resvalue_value_1 v0) (@total_resvalue_value_1 v0 (first (rest (inputs "ref_is_value" [v4.val,v0.val] (positive g2))))).2).2).2).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d3 : v3.val.ok = true := (firstChild prior h3).1
    have z13 : Free v3.val := (firstChild prior h3).2
    exact ⟨⟨d3, z13⟩, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 entry before prior => by
    have i1 : v2.val.ok = true := entry.1
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.expr_call_4_4 (@F.res_normal_1 (@F.resvalue_ref_1 v5)) v6 v7 v8).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.res_normal_1 (@F.resvalue_ref_1 v5)).val,v6.val,v7.val,v8.val] := projected (k:="expr_call_4") (xs:=[(@F.res_normal_1 (@F.resvalue_ref_1 v5)).val,v6.val,v7.val,v8.val]) r236 i3 before.2.2
    have z4 : FreeList [(@F.resvalue_ref_1 v5).val] := @expose_res_normal_1 (@F.resvalue_ref_1 v5) (first (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_ref_1 v5)).val,v6.val,v7.val,v8.val] i3)) z3.1
    have z5 : FreeList [v5.val] := @expose_resvalue_ref_1 v5 (first (inputs "res_normal" [(@F.resvalue_ref_1 v5).val] (first (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_ref_1 v5)).val,v6.val,v7.val,v8.val] i3)))) z4.1
    have z6 : Free v0.val := refEnvironment v5 v0 g1 z5.1
    have z7 : Free (@F.spec_env_record_implicit_this_value_1 v0).val := assembled (k:="spec_env_record_implicit_this_value") (xs:=[v0.val]) r708 ⟨z6, trivial⟩
    have h2 : Ready (.expr v2 v3 (F.spec_env_record_implicit_this_value_1 v0) v1) := ⟨⟨i1, i2, (@total_spec_env_record_implicit_this_value_1 v0 (Witness.total v0 rfl)).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d2 : v1.val.ok = true := (firstChild prior h2).1
    have z10 : Free v1.val := (firstChild prior h2).2
    have z11 : Free (@F.expr_call_5_4 v6 v7 v8 v1).val := assembled (k:="expr_call_5") (xs:=[v6.val,v7.val,v8.val,v1.val]) r237 ⟨z3.2.1, z3.2.2.1, z3.2.2.2.1, z10, trivial⟩
    have h3 : Ready (.expr v2 v3 (F.expr_call_5_4 v6 v7 v8 v1) v4) := ⟨⟨i1, i2, (@total_expr_call_5_4 v6 v7 v8 v1 (Witness.total v6 rfl) (first (rest (rest (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_ref_1 v5)).val,v6.val,v7.val,v8.val] i3)))) (first (rest (rest (rest (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_ref_1 v5)).val,v6.val,v7.val,v8.val] i3))))) d2).2⟩, ⟨before.1, before.2.1, z11⟩⟩
    have d3 : v4.val.ok = true := (later prior h3).1
    have z14 : Free v4.val := (later prior h3).2
    exact ⟨⟨d3, z14⟩, twoMore h2 h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_call_4_4 (@F.res_normal_1 (@F.resvalue_value_1 v2)) v3 v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.res_normal_1 (@F.resvalue_value_1 v2)).val,v3.val,v4.val,v5.val] := projected (k:="expr_call_4") (xs:=[(@F.res_normal_1 (@F.resvalue_value_1 v2)).val,v3.val,v4.val,v5.val]) r236 i3 before.2.2
    have z6 : Free (@F.undef_0).val := bounded_prim (@F.undef_0) (@total_undef_0).2
    have z7 : Free (@F.value_prim_1 (@F.undef_0)).val := @make_value_prim_1 (@F.undef_0) z6
    have z8 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) z7
    have z9 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) z8
    have z10 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) before.1 z9
    have z11 : Free (@F.expr_call_5_4 v3 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))))).val := assembled (k:="expr_call_5") (xs:=[v3.val,v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val]) r237 ⟨z3.2.1, z3.2.2.1, z3.2.2.2.1, z10, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.expr_call_5_4 v3 v4 v5 (F.out_ter_2 v0 (F.undef_0))) v6) := ⟨⟨i1, i2, (@total_expr_call_5_4 v3 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))) (Witness.total v3 rfl) (first (rest (rest (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_value_1 v2)).val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_value_1 v2)).val,v3.val,v4.val,v5.val] i3))))) (@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2).2).2⟩, ⟨before.1, before.2.1, z11⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z14 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z14⟩, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_call_5_4 (show E .t_object_loc from (@F.prealloc_global_eval_0)) v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have z3 : FreeList [(show E .t_object_loc from (@F.prealloc_global_eval_0)).val,v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] := projected (k:="expr_call_5") (xs:=[(show E .t_object_loc from (@F.prealloc_global_eval_0)).val,v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val]) r237 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (first (rest (rest (rest (inputs "expr_call_5" [(show E .t_object_loc from (@F.prealloc_global_eval_0)).val,v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))) z3.2.2.2.1
    have z7 : Free (@F.spec_call_global_eval_2 v3 v4).val := assembled (k:="spec_call_global_eval") (xs:=[v3.val,v4.val]) r598 ⟨z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_call_global_eval_2 v3 v4) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (rest (inputs "expr_call_5" [(show E .t_object_loc from (@F.prealloc_global_eval_0)).val,v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))))), i2, (@total_spec_call_global_eval_2 v3 v4 (first (rest (inputs "expr_call_5" [(show E .t_object_loc from (@F.prealloc_global_eval_0)).val,v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))) (first (rest (rest (inputs "expr_call_5" [(show E .t_object_loc from (@F.prealloc_global_eval_0)).val,v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z10 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z10⟩, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_call_5_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] := projected (k:="expr_call_5") (xs:=[v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val]) r237 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)) (first (rest (rest (rest (inputs "expr_call_5" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))) z3.2.2.2.1
    have z5 : FreeList [(@F.resvalue_value_1 v6).val] := @expose_res_normal_1 (@F.resvalue_value_1 v6) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "expr_call_5" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3)))))))) z4.2.1
    have z6 : FreeList [v6.val] := @expose_resvalue_value_1 v6 (first (inputs "res_normal" [(@F.resvalue_value_1 v6).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "expr_call_5" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3)))))))))) z5.1
    have z7 : Free (@F.spec_call_3 v3 v6 v5).val := assembled (k:="spec_call") (xs:=[v3.val,v6.val,v5.val]) r543 ⟨z3.1, z6.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_3 v3 v6 v5) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "expr_call_5" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))))), i2, (@total_spec_call_3 v3 v6 v5 (Witness.total v3 rfl) (first (inputs "resvalue_value" [v6.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v6).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "expr_call_5" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3)))))))))))) (first (rest (rest (inputs "expr_call_5" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z10 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_function_3 (@F.None_0 .t_string) v2 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.None_0 .t_string).val,v2.val,v3.val] := projected (k:="expr_function") (xs:=[(@F.None_0 .t_string).val,v2.val,v3.val]) r245 i3 before.2.2
    have z4 : Free (@F.execution_ctx_lexical_env_1 v1).val := @make_execution_ctx_lexical_env_1 v1 before.2.1
    have z5 : Free v4.val := moved g1 z4
    have z6 : Free (@F.funcbody_is_strict_1 v3).val := bounded_bool (@F.funcbody_is_strict_1 v3) (Stored.readBodyStrict v3 (first (rest (rest (inputs "expr_function" [(@F.None_0 .t_string).val,v2.val,v3.val] i3))))).2
    have z7 : Free (@F.spec_creating_function_object_4 v2 v3 v4 (@F.funcbody_is_strict_1 v3)).val := assembled (k:="spec_creating_function_object") (xs:=[v2.val,v3.val,v4.val,(@F.funcbody_is_strict_1 v3).val]) r678 ⟨z3.2.1, z3.2.2.1, z5, z6, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_creating_function_object_4 v2 v3 v4 (F.funcbody_is_strict_1 v3)) v5) := ⟨⟨i1, i2, (@total_spec_creating_function_object_4 v2 v3 v4 (@F.funcbody_is_strict_1 v3) (first (rest (inputs "expr_function" [(@F.None_0 .t_string).val,v2.val,v3.val] i3))) (first (rest (rest (inputs "expr_function" [(@F.None_0 .t_string).val,v2.val,v3.val] i3)))) (transfer g1 (by exact (@total_execution_ctx_lexical_env_1 v1 i2 (by rw [widthContext v1 (Stored.contextFits v1 i2)]; decide)).2)) (Stored.readBodyStrict v3 (first (rest (rest (inputs "expr_function" [(@F.None_0 .t_string).val,v2.val,v3.val] i3))))).2).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z10 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 g1 g2 g3 entry before prior => by
    have i1 : v6.val.ok = true := entry.1
    have i2 : v7.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_function_3 (@F.Some_1 .t_string v8) v9 v10)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.Some_1 .t_string v8).val,v9.val,v10.val] := projected (k:="expr_function") (xs:=[(@F.Some_1 .t_string v8).val,v9.val,v10.val]) r245 i3 before.2.2
    have z4 : FreeList [v8.val] := projected (k:="Some") (xs:=[v8.val]) r70 (first (inputs "expr_function" [(@F.Some_1 .t_string v8).val,v9.val,v10.val] i3)) z3.1
    have z5 : Free (@F.execution_ctx_lexical_env_1 v7).val := @make_execution_ctx_lexical_env_1 v7 before.2.1
    have z6 : Free (@F.lexical_env_alloc_decl_2 v6 (@F.execution_ctx_lexical_env_1 v7)).val := @make_lexical_env_alloc_decl_2 v6 (@F.execution_ctx_lexical_env_1 v7) before.1 z5
    have z7 : Free (@F.sym42 (.seq .t_env_loc) .t_state v0 v1).val := moved g1 z6
    have z8 : FreeList [v0.val,v1.val] := projected (k:=",") (xs:=[v0.val,v1.val]) r42 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v6 (Stored.stateFits v6 i1); exact (@total_lexical_env_alloc_decl_2 v6 (@F.execution_ctx_lexical_env_1 v7) i1 (by exact (@total_execution_ctx_lexical_env_1 v7 i2 (by rw [widthContext v7 (Stored.contextFits v7 i2)]; decide)).2) (by rw [widthState v6 (Stored.stateFits v6 i1)]; decide) w_0_0 w_0_1).2)) z7
    have z9 : Free (@F.sym47 .t_env_loc v2 v3).val := moved g2.symm z8.1
    have z10 : FreeList [v2.val,v3.val] := @expose_sym47 .t_env_loc v2 v3 rfl (transfer g2.symm (first (inputs "," [v0.val,v1.val] (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v6 (Stored.stateFits v6 i1); exact (@total_lexical_env_alloc_decl_2 v6 (@F.execution_ctx_lexical_env_1 v7) i1 (by exact (@total_execution_ctx_lexical_env_1 v7 i2 (by rw [widthContext v7 (Stored.contextFits v7 i2)]; decide)).2) (by rw [widthState v6 (Stored.stateFits v6 i1)]; decide) w_0_0 w_0_1).2))))) z9
    have z12 : Free (@F.spec_env_record_create_immutable_binding_2 v2 v8).val := assembled (k:="spec_env_record_create_immutable_binding") (xs:=[v2.val,v8.val]) r694 ⟨z10.1, z4.1, trivial⟩
    have h4 : Ready (.expr v1 v7 (F.spec_env_record_create_immutable_binding_2 v2 v8) v5) := ⟨⟨(first (inputs "env_record_binds" [v1.val,v2.val,v4.val] (positive g3))), i2, (@total_spec_env_record_create_immutable_binding_2 v2 v8 (Witness.total v2 rfl) (first (inputs "Some" [v8.val] (first (inputs "expr_function" [(@F.Some_1 .t_string v8).val,v9.val,v10.val] i3))))).2⟩, ⟨z8.2.1, before.2.1, z12⟩⟩
    have d4 : v5.val.ok = true := (firstChild prior h4).1
    have z15 : Free v5.val := (firstChild prior h4).2
    have z16 : Free (@F.expr_function_1_6 v8 v9 v10 v2 v0 v5).val := assembled (k:="expr_function_1") (xs:=[v8.val,v9.val,v10.val,v2.val,v0.val,v5.val]) r246 ⟨z4.1, z3.2.1, z3.2.2.1, z10.1, z8.1, z15, trivial⟩
    have h5 : Ready (.expr v1 v7 (F.expr_function_1_6 v8 v9 v10 v2 v0 v5) v11) := ⟨⟨(first (inputs "env_record_binds" [v1.val,v2.val,v4.val] (positive g3))), i2, (@total_expr_function_1_6 v8 v9 v10 v2 v0 v5 (first (inputs "Some" [v8.val] (first (inputs "expr_function" [(@F.Some_1 .t_string v8).val,v9.val,v10.val] i3)))) (first (rest (inputs "expr_function" [(@F.Some_1 .t_string v8).val,v9.val,v10.val] i3))) (first (rest (rest (inputs "expr_function" [(@F.Some_1 .t_string v8).val,v9.val,v10.val] i3)))) (Witness.total v2 rfl) (first (inputs "," [v0.val,v1.val] (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v6 (Stored.stateFits v6 i1); exact (@total_lexical_env_alloc_decl_2 v6 (@F.execution_ctx_lexical_env_1 v7) i1 (by exact (@total_execution_ctx_lexical_env_1 v7 i2 (by rw [widthContext v7 (Stored.contextFits v7 i2)]; decide)).2) (by rw [widthState v6 (Stored.stateFits v6 i1)]; decide) w_0_0 w_0_1).2)))) d4).2⟩, ⟨z8.2.1, before.2.1, z16⟩⟩
    have d5 : v11.val.ok = true := (later prior h5).1
    have z19 : Free v11.val := (later prior h5).2
    exact ⟨⟨d5, z19⟩, twoMore h4 h5⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.expr_function_1_6 v4 v5 v6 v7 v8 (@F.out_void_1 v2)).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] := projected (k:="expr_function_1") (xs:=[v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val]) r246 i3 before.2.2
    have z4 : FreeList [v2.val] := @expose_out_void_1 v2 (first (rest (rest (rest (rest (rest (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] i3))))))) z3.2.2.2.2.2.1
    have z5 : Free (@F.funcbody_is_strict_1 v6).val := bounded_bool (@F.funcbody_is_strict_1 v6) (Stored.readBodyStrict v6 (first (rest (rest (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] i3))))).2
    have z6 : Free (@F.spec_creating_function_object_4 v5 v6 v8 (@F.funcbody_is_strict_1 v6)).val := assembled (k:="spec_creating_function_object") (xs:=[v5.val,v6.val,v8.val,(@F.funcbody_is_strict_1 v6).val]) r678 ⟨z3.2.1, z3.2.2.1, z3.2.2.2.2.1, z5, trivial⟩
    have h1 : Ready (.expr v2 v3 (F.spec_creating_function_object_4 v5 v6 v8 (F.funcbody_is_strict_1 v6)) v0) := ⟨⟨(first (inputs "out_void" [v2.val] (first (rest (rest (rest (rest (rest (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] i3))))))))), i2, (@total_spec_creating_function_object_4 v5 v6 v8 (@F.funcbody_is_strict_1 v6) (first (rest (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] i3))) (first (rest (rest (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] i3)))) (first (rest (rest (rest (rest (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] i3)))))) (Stored.readBodyStrict v6 (first (rest (rest (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] i3))))).2).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v0.val.ok = true := (firstChild prior h1).1
    have z9 : Free v0.val := (firstChild prior h1).2
    have z10 : Free (@F.expr_function_2_3 v4 v7 v0).val := assembled (k:="expr_function_2") (xs:=[v4.val,v7.val,v0.val]) r247 ⟨z3.1, z3.2.2.2.1, z9, trivial⟩
    have h2 : Ready (.expr v2 v3 (F.expr_function_2_3 v4 v7 v0) v9) := ⟨⟨(first (inputs "out_void" [v2.val] (first (rest (rest (rest (rest (rest (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] i3))))))))), i2, (@total_expr_function_2_3 v4 v7 v0 (first (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] i3)) (Witness.total v7 rfl) d1).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v9.val.ok = true := (later prior h2).1
    have z13 : Free v9.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.expr_function_2_3 v4 v5 (@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6))))).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v5.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6)))).val] := projected (k:="expr_function_2") (xs:=[v4.val,v5.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6)))).val]) r247 i3 before.2.2
    have z4 : FreeList [v2.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6))).val] := @expose_out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6))) (first (rest (rest (inputs "expr_function_2" [v4.val,v5.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6)))).val] i3)))) z3.2.2.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_object_1 v6)).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6)) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6)) (@total_resvalue_value_1 (@F.value_object_1 v6) (@total_value_object_1 v6 (Witness.total v6 rfl)).2).2).2 z4.2.1
    have z6 : FreeList [(@F.value_object_1 v6).val] := @expose_resvalue_value_1 (@F.value_object_1 v6) (@total_resvalue_value_1 (@F.value_object_1 v6) (@total_value_object_1 v6 (Witness.total v6 rfl)).2).2 z5.1
    have z7 : Free (@F.spec_env_record_initialize_immutable_binding_3 v5 v4 (@F.value_object_1 v6)).val := assembled (k:="spec_env_record_initialize_immutable_binding") (xs:=[v5.val,v4.val,(@F.value_object_1 v6).val]) r710 ⟨z3.2.1, z3.1, z6.1, trivial⟩
    have h1 : Ready (.expr v2 v3 (F.spec_env_record_initialize_immutable_binding_3 v5 v4 v6) v0) := ⟨⟨(first (inputs "out_ter" [v2.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6))).val] (first (rest (rest (inputs "expr_function_2" [v4.val,v5.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6)))).val] i3)))))), i2, (@total_spec_env_record_initialize_immutable_binding_3 v5 v4 (@F.value_object_1 v6) (Witness.total v5 rfl) (first (inputs "expr_function_2" [v4.val,v5.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6)))).val] i3)) (@total_value_object_1 v6 (Witness.total v6 rfl)).2).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v0.val.ok = true := (firstChild prior h1).1
    have z10 : Free v0.val := (firstChild prior h1).2
    have z11 : Free v6.val := bounded_object_loc v6 (Witness.total v6 rfl)
    have z12 : Free (@F.expr_function_3_2 v6 v0).val := assembled (k:="expr_function_3") (xs:=[v6.val,v0.val]) r248 ⟨z11, z10, trivial⟩
    have h2 : Ready (.expr v2 v3 (F.expr_function_3_2 v6 v0) v7) := ⟨⟨(first (inputs "out_ter" [v2.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6))).val] (first (rest (rest (inputs "expr_function_2" [v4.val,v5.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6)))).val] i3)))))), i2, (@total_expr_function_3_2 v6 v0 (Witness.total v6 rfl) d1).2⟩, ⟨z4.1, before.2.1, z12⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z15 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z15⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.expr_function_3_2 v3 (@F.out_void_1 v1)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_void_1 v1).val] := projected (k:="expr_function_3") (xs:=[v3.val,(@F.out_void_1 v1).val]) r248 i3 before.2.2
    have z4 : FreeList [v1.val] := @expose_out_void_1 v1 (first (rest (inputs "expr_function_3" [v3.val,(@F.out_void_1 v1).val] i3))) z3.2.1
    have z5 : Free (@F.value_object_1 v3).val := @make_value_object_1 v3 z3.1
    have z6 : Free (@F.resvalue_value_1 (@F.value_object_1 v3)).val := @make_resvalue_value_1 (@F.value_object_1 v3) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) z6
    have z8 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) z4.1 z7
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "out_void" [v1.val] (first (rest (inputs "expr_function_3" [v3.val,(@F.out_void_1 v1).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_unary_op_2 v2 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="expr_unary_op") (xs:=[v2.val,v3.val]) r280 i3 before.2.2
    have h2 : Ready (.expr v0 v1 v3 v4) := ⟨⟨i1, i2, (first (rest (inputs "expr_unary_op" [v2.val,v3.val] i3)))⟩, ⟨before.1, before.2.1, z3.2.1⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z6 : Free v4.val := (firstChild prior h2).2
    have z7 : Free (@F.expr_prepost_1_2 v2 v4).val := assembled (k:="expr_prepost_1") (xs:=[v2.val,v4.val]) r270 ⟨z3.1, z6, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.expr_prepost_1_2 v2 v4) v5) := ⟨⟨i1, i2, (@total_expr_prepost_1_2 v2 v4 (Witness.total v2 rfl) d2).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d3 : v5.val.ok = true := (later prior h3).1
    have z10 : Free v5.val := (later prior h3).2
    exact ⟨⟨d3, z10⟩, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_prepost_1_2 v4 (@F.out_ter_2 v1 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] := projected (k:="expr_prepost_1") (xs:=[v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val]) r270 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 v3).val] := @expose_out_ter_2 v1 (@F.res_normal_1 v3) (first (rest (inputs "expr_prepost_1" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))) z3.2.1
    have z5 : FreeList [v3.val] := @expose_res_normal_1 v3 (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (rest (inputs "expr_prepost_1" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3)))))) z4.2.1
    have z6 : Free (@F.spec_get_value_1 v3).val := assembled (k:="spec_get_value") (xs:=[v3.val]) r762 ⟨z5.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_get_value_1 v3) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (rest (inputs "expr_prepost_1" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))))), i2, (@total_spec_get_value_1 v3 (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (rest (inputs "expr_prepost_1" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))))))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z9 : Free v5.val := (firstChild prior h1).2
    have z10 : Free (@F.expr_prepost_2_3 v4 (@F.res_normal_1 v3) v5).val := assembled (k:="expr_prepost_2") (xs:=[v4.val,(@F.res_normal_1 v3).val,v5.val]) r271 ⟨z3.1, z4.2.1, z9, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.expr_prepost_2_3 v4 v3 v5) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (rest (inputs "expr_prepost_1" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))))), i2, (@total_expr_prepost_2_3 v4 (@F.res_normal_1 v3) v5 (Witness.total v4 rfl) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (rest (inputs "expr_prepost_1" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3)))))) d1).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z13 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_prepost_2_3 v4 (@F.res_normal_1 v3) (@F.ret_2 .t_value v1 v5)).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val] := projected (k:="expr_prepost_2") (xs:=[v4.val,(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val]) r271 i3 before.2.2
    have z5 : FreeList [v1.val,v5.val] := @expose_ret_2 .t_value v1 v5 (first (rest (rest (inputs "expr_prepost_2" [v4.val,(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val] i3)))) z3.2.2.1
    have z6 : Free (@F.spec_to_number_1 v5).val := assembled (k:="spec_to_number") (xs:=[v5.val]) r891 ⟨z5.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_to_number_1 v5) v6) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "expr_prepost_2" [v4.val,(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val] i3)))))), i2, (@total_spec_to_number_1 v5 (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "expr_prepost_2" [v4.val,(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val] i3)))))))).2⟩, ⟨z5.1, before.2.1, z6⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z9 : Free v6.val := (firstChild prior h1).2
    have z10 : Free (@F.expr_prepost_3_3 v4 (@F.res_normal_1 v3) v6).val := assembled (k:="expr_prepost_3") (xs:=[v4.val,(@F.res_normal_1 v3).val,v6.val]) r272 ⟨z3.1, z3.2.1, z9, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.expr_prepost_3_3 v4 v3 v6) v7) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "expr_prepost_2" [v4.val,(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val] i3)))))), i2, (@total_expr_prepost_3_3 v4 (@F.res_normal_1 v3) v6 (Witness.total v4 rfl) (first (rest (inputs "expr_prepost_2" [v4.val,(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val] i3))) d1).2⟩, ⟨z5.1, before.2.1, z10⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z13 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  step

end JsProof.JSCert.Typed.NoSymbols
