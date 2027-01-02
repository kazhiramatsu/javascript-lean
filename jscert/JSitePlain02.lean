import JSitePlainTransfer

namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total Total.Site Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily02 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family02 cfg g xs) : Transfer g xs :=
  Execution.Family02.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_while_5_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="stat_while_5") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r979 i3 before.2.2
    have z4 : Free (@F.stat_while_6_5 v2 v3 v4 v5 v6).val := assembled (k:="stat_while_6") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r980 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_while_6_5 v2 v3 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_stat_while_6_5 v2 v3 v4 v5 v6 (first (inputs "stat_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)) (first (rest (inputs "stat_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "stat_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z7 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z7⟩, oneMore h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 _g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_while_6_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="stat_while_6") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r980 i3 before.2.2
    have z4 : Free (@F.out_ter_2 v0 v6).val := @make_out_ter_2 v0 v6 before.1 z3.2.2.2.2.1
    exact ⟨⟨(@total_out_ter_2 v0 v6 i1 (first (rest (rest (rest (rest (inputs "stat_while_6" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2, z4⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_while_6_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="stat_while_6") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r980 i3 before.2.2
    have z6 : Free (@F.stat_while_1_4 v2 v3 v4 v5).val := assembled (k:="stat_while_1") (xs:=[v2.val,v3.val,v4.val,v5.val]) r975 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_while_1_4 v2 v3 v4 v5) v7) := ⟨⟨i1, i2, (@total_stat_while_1_4 v2 v3 v4 v5 (first (inputs "stat_while_6" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)) (first (rest (inputs "stat_while_6" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "stat_while_6" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_while_6" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z9 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_for_5 v2 (@F.None_0 .t_expr) v3 v4 v5)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.None_0 .t_expr).val,v3.val,v4.val,v5.val] := projected (k:="stat_for") (xs:=[v2.val,(@F.None_0 .t_expr).val,v3.val,v4.val,v5.val]) r920 i3 before.2.2
    have z4 : Free (@F.resvalue_empty_0).val := assembled (k:="resvalue_empty") (xs:=[]) r482 trivial
    have z5 : Free (@F.stat_for_2_5 v2 (@F.resvalue_empty_0) v3 v4 v5).val := assembled (k:="stat_for_2") (xs:=[v2.val,(@F.resvalue_empty_0).val,v3.val,v4.val,v5.val]) r922 ⟨z3.1, z4, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_for_2_5 v2 (F.resvalue_empty_0) v3 v4 v5) v6) := ⟨⟨i1, i2, (@total_stat_for_2_5 v2 (@F.resvalue_empty_0) v3 v4 v5 (first (inputs "stat_for" [v2.val,(@F.None_0 .t_expr).val,v3.val,v4.val,v5.val] i3)) (@total_resvalue_empty_0).2 (first (rest (rest (inputs "stat_for" [v2.val,(@F.None_0 .t_expr).val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "stat_for" [v2.val,(@F.None_0 .t_expr).val,v3.val,v4.val,v5.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for" [v2.val,(@F.None_0 .t_expr).val,v3.val,v4.val,v5.val] i3))))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_for_5 v2 (@F.Some_1 .t_expr v3) v4 v5 v6)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.Some_1 .t_expr v3).val,v4.val,v5.val,v6.val] := projected (k:="stat_for") (xs:=[v2.val,(@F.Some_1 .t_expr v3).val,v4.val,v5.val,v6.val]) r920 i3 before.2.2
    have z4 : FreeList [v3.val] := projected (k:="Some") (xs:=[v3.val]) r70 (first (rest (inputs "stat_for" [v2.val,(@F.Some_1 .t_expr v3).val,v4.val,v5.val,v6.val] i3))) z3.2.1
    have z5 : Free (@F.spec_expr_get_value_1 v3).val := assembled (k:="spec_expr_get_value") (xs:=[v3.val]) r724 ⟨z4.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_1 v3) v8) := ⟨⟨i1, i2, (@total_spec_expr_get_value_1 v3 (first (inputs "Some" [v3.val] (first (rest (inputs "stat_for" [v2.val,(@F.Some_1 .t_expr v3).val,v4.val,v5.val,v6.val] i3)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v8.val.ok = true := (firstChild prior h1).1
    have z8 : Free v8.val := (firstChild prior h1).2
    have z9 : Free (@F.stat_for_1_5 v2 v8 v4 v5 v6).val := assembled (k:="stat_for_1") (xs:=[v2.val,v8.val,v4.val,v5.val,v6.val]) r921 ⟨z3.1, z8, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_for_1_5 v2 v8 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_stat_for_1_5 v2 v8 v4 v5 v6 (first (inputs "stat_for" [v2.val,(@F.Some_1 .t_expr v3).val,v4.val,v5.val,v6.val] i3)) d1 (first (rest (rest (inputs "stat_for" [v2.val,(@F.Some_1 .t_expr v3).val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_for" [v2.val,(@F.Some_1 .t_expr v3).val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for" [v2.val,(@F.Some_1 .t_expr v3).val,v4.val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z12 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_1_5 v3 (@F.ret_2 .t_value v1 v4) v5 v6 v7).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] := projected (k:="stat_for_1") (xs:=[v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val]) r921 i3 before.2.2
    have z4 : FreeList [v1.val,v4.val] := @expose_ret_2 .t_value v1 v4 (first (rest (inputs "stat_for_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] i3))) z3.2.1
    have z5 : Free (@F.resvalue_empty_0).val := assembled (k:="resvalue_empty") (xs:=[]) r482 trivial
    have z6 : Free (@F.stat_for_2_5 v3 (@F.resvalue_empty_0) v5 v6 v7).val := assembled (k:="stat_for_2") (xs:=[v3.val,(@F.resvalue_empty_0).val,v5.val,v6.val,v7.val]) r922 ⟨z3.1, z5, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h1 : Ready (.stat v1 v2 (F.stat_for_2_5 v3 (F.resvalue_empty_0) v5 v6 v7) v8) := ⟨⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "stat_for_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] i3))))), i2, (@total_stat_for_2_5 v3 (@F.resvalue_empty_0) v5 v6 v7 (first (inputs "stat_for_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] i3)) (@total_resvalue_empty_0).2 (first (rest (rest (inputs "stat_for_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] i3)))) (first (rest (rest (rest (inputs "stat_for_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] i3))))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v8.val.ok = true := (firstChild prior h1).1
    have z9 : Free v8.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_2_5 v2 v3 (@F.None_0 .t_expr) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,(@F.None_0 .t_expr).val,v4.val,v5.val] := projected (k:="stat_for_2") (xs:=[v2.val,v3.val,(@F.None_0 .t_expr).val,v4.val,v5.val]) r922 i3 before.2.2
    have z4 : Free (@F.stat_for_4_5 v2 v3 (@F.None_0 .t_expr) v4 v5).val := assembled (k:="stat_for_4") (xs:=[v2.val,v3.val,(@F.None_0 .t_expr).val,v4.val,v5.val]) r924 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_for_4_5 v2 v3 (F.None_0) v4 v5) v6) := ⟨⟨i1, i2, (@total_stat_for_4_5 v2 v3 (@F.None_0 .t_expr) v4 v5 (first (inputs "stat_for_2" [v2.val,v3.val,(@F.None_0 .t_expr).val,v4.val,v5.val] i3)) (first (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.None_0 .t_expr).val,v4.val,v5.val] i3))) (@total_None_0 .t_expr).2 (first (rest (rest (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.None_0 .t_expr).val,v4.val,v5.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.None_0 .t_expr).val,v4.val,v5.val] i3))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z7 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_2_5 v2 v3 (@F.Some_1 .t_expr v4) v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val] := projected (k:="stat_for_2") (xs:=[v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val]) r922 i3 before.2.2
    have z4 : FreeList [v4.val] := projected (k:="Some") (xs:=[v4.val]) r70 (first (rest (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val] i3)))) z3.2.2.1
    have z5 : Free (@F.spec_to_boolean_0).val := assembled (k:="spec_to_boolean") (xs:=[]) r863 trivial
    have z6 : Free (@F.spec_expr_get_value_conv_2 (@F.spec_to_boolean_0) v4).val := assembled (k:="spec_expr_get_value_conv") (xs:=[(@F.spec_to_boolean_0).val,v4.val]) r726 ⟨z5, z4.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v4) v8) := ⟨⟨i1, i2, (@total_spec_expr_get_value_conv_2 (@F.spec_to_boolean_0) v4 (@total_spec_to_boolean_0).2 (first (inputs "Some" [v4.val] (first (rest (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v8.val.ok = true := (firstChild prior h1).1
    have z9 : Free v8.val := (firstChild prior h1).2
    have z10 : Free (@F.stat_for_3_6 v2 v3 v4 v8 v5 v6).val := assembled (k:="stat_for_3") (xs:=[v2.val,v3.val,v4.val,v8.val,v5.val,v6.val]) r923 ⟨z3.1, z3.2.1, z4.1, z9, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_for_3_6 v2 v3 v4 v8 v5 v6) v7) := ⟨⟨i1, i2, (@total_stat_for_3_6 v2 v3 v4 v8 v5 v6 (first (inputs "stat_for_2" [v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val] i3)) (first (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val] i3))) (first (inputs "Some" [v4.val] (first (rest (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val] i3)))))) d1 (first (rest (rest (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z13 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 v7 entry before _prior => by
    have i3 : (@F.stat_for_3_6 v3 v4 v5 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) v6 v7).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v6.val,v7.val] := projected (k:="stat_for_3") (xs:=[v3.val,v4.val,v5.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v6.val,v7.val]) r923 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] := @expose_vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (first (rest (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v6.val,v7.val] i3))))) z3.2.2.2.1
    have z6 : Free (@F.res_normal_1 v4).val := @make_res_normal_1 v4 z3.2.1
    have z7 : Free (@F.out_ter_2 v1 (@F.res_normal_1 v4)).val := @make_out_ter_2 v1 (@F.res_normal_1 v4) z4.1 z6
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 v4) (first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] (first (rest (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v6.val,v7.val] i3))))))) (@total_res_normal_1 v4 (first (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v6.val,v7.val] i3)))).2).2, z7⟩, noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_3_6 v3 v4 v5 (@F.vret_2 v1 v6) v7 v8).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] := projected (k:="stat_for_3") (xs:=[v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val]) r923 i3 before.2.2
    have z4 : FreeList [v1.val,v6.val] := @expose_vret_2 v1 v6 (first (rest (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] i3))))) z3.2.2.2.1
    have z5 : Free (@F.Some_1 .t_expr v5).val := assembled (k:="Some") (xs:=[v5.val]) r70 ⟨z3.2.2.1, trivial⟩
    have z6 : Free (@F.stat_for_4_5 v3 v4 (@F.Some_1 .t_expr v5) v7 v8).val := assembled (k:="stat_for_4") (xs:=[v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v7.val,v8.val]) r924 ⟨z3.1, z3.2.1, z5, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v1 v2 (F.stat_for_4_5 v3 v4 (F.Some_1 v5) v7 v8) v9) := ⟨⟨(first (inputs "vret" [v1.val,v6.val] (first (rest (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] i3))))))), i2, (@total_stat_for_4_5 v3 v4 (@F.Some_1 .t_expr v5) v7 v8 (first (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] i3)) (first (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] i3))) (@total_Some_1 .t_expr v5 (first (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] i3))))).2 (first (rest (rest (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] i3)))))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d2 : v9.val.ok = true := (firstChild prior h2).1
    have z9 : Free v9.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_4_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="stat_for_4") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r924 i3 before.2.2
    have h1 : Ready (.stat v0 v1 v6 v8) := ⟨⟨i1, i2, (first (rest (rest (rest (rest (inputs "stat_for_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))⟩, ⟨before.1, before.2.1, z3.2.2.2.2.1⟩⟩
    have d1 : v8.val.ok = true := (firstChild prior h1).1
    have z6 : Free v8.val := (firstChild prior h1).2
    have z7 : Free (@F.stat_for_5_6 v2 v3 v4 v8 v5 v6).val := assembled (k:="stat_for_5") (xs:=[v2.val,v3.val,v4.val,v8.val,v5.val,v6.val]) r925 ⟨z3.1, z3.2.1, z3.2.2.1, z6, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_for_5_6 v2 v3 v4 v8 v5 v6) v7) := ⟨⟨i1, i2, (@total_stat_for_5_6 v2 v3 v4 v8 v5 v6 (first (inputs "stat_for_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)) (first (rest (inputs "stat_for_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "stat_for_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) d1 (first (rest (rest (rest (inputs "stat_for_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z10 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z10⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_5_6 v3 v4 v7 (@F.out_ter_2 v1 v6) v8 v9).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] := projected (k:="stat_for_5") (xs:=[v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val]) r925 i3 before.2.2
    have z4 : FreeList [v1.val,v6.val] := @expose_out_ter_2 v1 v6 (first (rest (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3))))) z3.2.2.2.1
    have z5 : Free (@F.res_value_1 v6).val := @make_res_value_1 v6 z4.2.1
    have z6 : Free (choose ((F.res_value_1 v6) ≠ (F.resvalue_empty_0)) (F.res_value_1 v6) v4).val := eitherFree ((F.res_value_1 v6) ≠ (F.resvalue_empty_0)) (@F.res_value_1 v6) v4 z5 z3.2.1
    have z7 : Free v5.val := moved g1 z6
    have z8 : Free (@F.stat_for_6_6 v3 v5 v7 v8 v9 v6).val := assembled (k:="stat_for_6") (xs:=[v3.val,v5.val,v7.val,v8.val,v9.val,v6.val]) r926 ⟨z3.1, z7, z3.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, z4.2.1, trivial⟩
    have h2 : Ready (.stat v1 v2 (F.stat_for_6_6 v3 v5 v7 v8 v9 v6) v10) := ⟨⟨(first (inputs "out_ter" [v1.val,v6.val] (first (rest (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3))))))), i2, (@total_stat_for_6_6 v3 v5 v7 v8 v9 v6 (first (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3)) (transfer g1 (alternatives ((F.res_value_1 v6) ≠ (F.resvalue_empty_0)) (@F.res_value_1 v6) v4 (by exact (@total_res_value_1 v6 (first (rest (inputs "out_ter" [v1.val,v6.val] (first (rest (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3)))))))) (by rw [widthRes v6 (Stored.resFits v6 (first (rest (inputs "out_ter" [v1.val,v6.val] (first (rest (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3)))))))))]; decide)).2) (first (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3))))) (first (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3)))) (first (rest (rest (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3))))))) (first (rest (inputs "out_ter" [v1.val,v6.val] (first (rest (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3))))))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d2 : v10.val.ok = true := (firstChild prior h2).1
    have z11 : Free v10.val := (firstChild prior h2).2
    exact ⟨⟨d2, z11⟩, oneMore h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 _g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_for_6_6 v2 v3 v5 v6 v7 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] := projected (k:="stat_for_6") (xs:=[v2.val,v3.val,v5.val,v6.val,v7.val,v4.val]) r926 i3 before.2.2
    have z6 : Free (@F.res_normal_1 v3).val := @make_res_normal_1 v3 z3.2.1
    have z7 : Free (@F.out_ter_2 v0 (@F.res_normal_1 v3)).val := @make_out_ter_2 v0 (@F.res_normal_1 v3) before.1 z6
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 v3) i1 (@total_res_normal_1 v3 (first (rest (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3)))).2).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_6_6 v2 v3 v5 v6 v7 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] := projected (k:="stat_for_6") (xs:=[v2.val,v3.val,v5.val,v6.val,v7.val,v4.val]) r926 i3 before.2.2
    have z4 : Free (@F.stat_for_7_6 v2 v3 v5 v6 v7 v4).val := assembled (k:="stat_for_7") (xs:=[v2.val,v3.val,v5.val,v6.val,v7.val,v4.val]) r927 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_for_7_6 v2 v3 v5 v6 v7 v4) v8) := ⟨⟨i1, i2, (@total_stat_for_7_6 v2 v3 v5 v6 v7 v4 (first (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3)) (first (rest (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3))) (first (rest (rest (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3)))) (first (rest (rest (rest (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3)))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v8.val.ok = true := (firstChild prior h2).1
    have z7 : Free v8.val := (firstChild prior h2).2
    exact ⟨⟨d2, z7⟩, oneMore h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 _g1 _g2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_for_7_6 v2 v3 v5 v6 v7 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] := projected (k:="stat_for_7") (xs:=[v2.val,v3.val,v5.val,v6.val,v7.val,v4.val]) r927 i3 before.2.2
    have z4 : Free (@F.out_ter_2 v0 v4).val := @make_out_ter_2 v0 v4 before.1 z3.2.2.2.2.2.1
    exact ⟨⟨(@total_out_ter_2 v0 v4 i1 (first (rest (rest (rest (rest (rest (inputs "stat_for_7" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3)))))))).2, z4⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_7_6 v2 v3 v5 v6 v7 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] := projected (k:="stat_for_7") (xs:=[v2.val,v3.val,v5.val,v6.val,v7.val,v4.val]) r927 i3 before.2.2
    have z4 : Free (@F.stat_for_8_5 v2 v3 v5 v6 v7).val := assembled (k:="stat_for_8") (xs:=[v2.val,v3.val,v5.val,v6.val,v7.val]) r928 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_for_8_5 v2 v3 v5 v6 v7) v8) := ⟨⟨i1, i2, (@total_stat_for_8_5 v2 v3 v5 v6 v7 (first (inputs "stat_for_7" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3)) (first (rest (inputs "stat_for_7" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3))) (first (rest (rest (inputs "stat_for_7" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3)))) (first (rest (rest (rest (inputs "stat_for_7" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for_7" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v8.val.ok = true := (firstChild prior h2).1
    have z7 : Free v8.val := (firstChild prior h2).2
    exact ⟨⟨d2, z7⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_8_5 v2 v3 v4 (@F.None_0 .t_expr) v5).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,(@F.None_0 .t_expr).val,v5.val] := projected (k:="stat_for_8") (xs:=[v2.val,v3.val,v4.val,(@F.None_0 .t_expr).val,v5.val]) r928 i3 before.2.2
    have z4 : Free (@F.stat_for_2_5 v2 v3 v4 (@F.None_0 .t_expr) v5).val := assembled (k:="stat_for_2") (xs:=[v2.val,v3.val,v4.val,(@F.None_0 .t_expr).val,v5.val]) r922 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_for_2_5 v2 v3 v4 (F.None_0) v5) v6) := ⟨⟨i1, i2, (@total_stat_for_2_5 v2 v3 v4 (@F.None_0 .t_expr) v5 (first (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.None_0 .t_expr).val,v5.val] i3)) (first (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.None_0 .t_expr).val,v5.val] i3))) (first (rest (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.None_0 .t_expr).val,v5.val] i3)))) (@total_None_0 .t_expr).2 (first (rest (rest (rest (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.None_0 .t_expr).val,v5.val] i3))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z7 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_8_5 v2 v3 v4 (@F.Some_1 .t_expr v5) v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val] := projected (k:="stat_for_8") (xs:=[v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val]) r928 i3 before.2.2
    have z4 : FreeList [v5.val] := projected (k:="Some") (xs:=[v5.val]) r70 (first (rest (rest (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val] i3))))) z3.2.2.2.1
    have z5 : Free (@F.spec_expr_get_value_1 v5).val := assembled (k:="spec_expr_get_value") (xs:=[v5.val]) r724 ⟨z4.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_1 v5) v8) := ⟨⟨i1, i2, (@total_spec_expr_get_value_1 v5 (first (inputs "Some" [v5.val] (first (rest (rest (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val] i3)))))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v8.val.ok = true := (firstChild prior h1).1
    have z8 : Free v8.val := (firstChild prior h1).2
    have z9 : Free (@F.stat_for_9_6 v2 v3 v4 v5 v8 v6).val := assembled (k:="stat_for_9") (xs:=[v2.val,v3.val,v4.val,v5.val,v8.val,v6.val]) r929 ⟨z3.1, z3.2.1, z3.2.2.1, z4.1, z8, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_for_9_6 v2 v3 v4 v5 v8 v6) v7) := ⟨⟨i1, i2, (@total_stat_for_9_6 v2 v3 v4 v5 v8 v6 (first (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val] i3)) (first (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val] i3))) (first (rest (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val] i3)))) (first (inputs "Some" [v5.val] (first (rest (rest (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val] i3))))))) d1 (first (rest (rest (rest (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z12 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_9_6 v3 v4 v6 v7 (@F.vret_2 v1 v5) v8).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] := projected (k:="stat_for_9") (xs:=[v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val]) r929 i3 before.2.2
    have z4 : FreeList [v1.val,v5.val] := @expose_vret_2 v1 v5 (first (rest (rest (rest (rest (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] i3)))))) z3.2.2.2.2.1
    have z5 : Free (@F.Some_1 .t_expr v7).val := assembled (k:="Some") (xs:=[v7.val]) r70 ⟨z3.2.2.2.1, trivial⟩
    have z6 : Free (@F.stat_for_2_5 v3 v4 v6 (@F.Some_1 .t_expr v7) v8).val := assembled (k:="stat_for_2") (xs:=[v3.val,v4.val,v6.val,(@F.Some_1 .t_expr v7).val,v8.val]) r922 ⟨z3.1, z3.2.1, z3.2.2.1, z5, z3.2.2.2.2.2.1, trivial⟩
    have h1 : Ready (.stat v1 v2 (F.stat_for_2_5 v3 v4 v6 (F.Some_1 v7) v8) v9) := ⟨⟨(first (inputs "vret" [v1.val,v5.val] (first (rest (rest (rest (rest (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] i3)))))))), i2, (@total_stat_for_2_5 v3 v4 v6 (@F.Some_1 .t_expr v7) v8 (first (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] i3)) (first (rest (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] i3))) (first (rest (rest (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] i3)))) (@total_Some_1 .t_expr v7 (first (rest (rest (rest (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] i3)))))).2 (first (rest (rest (rest (rest (rest (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] i3)))))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v9.val.ok = true := (firstChild prior h1).1
    have z9 : Free v9.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_for_var_5 v2 v3 v4 v5 v6)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="stat_for_var") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r930 i3 before.2.2
    have z4 : Free (@F.stat_var_decl_1 v3).val := assembled (k:="stat_var_decl") (xs:=[v3.val]) r968 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_var_decl_1 v3) v8) := ⟨⟨i1, i2, (@total_stat_var_decl_1 v3 (first (rest (inputs "stat_for_var" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v8.val.ok = true := (firstChild prior h1).1
    have z7 : Free v8.val := (firstChild prior h1).2
    have z8 : Free (@F.stat_for_var_1_5 v8 v2 v4 v5 v6).val := assembled (k:="stat_for_var_1") (xs:=[v8.val,v2.val,v4.val,v5.val,v6.val]) r931 ⟨z7, z3.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_for_var_1_5 v8 v2 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_stat_for_var_1_5 v8 v2 v4 v5 v6 d1 (first (inputs "stat_for_var" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)) (first (rest (rest (inputs "stat_for_var" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_for_var" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for_var" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z11 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _gextra1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_var_1_5 (@F.out_ter_2 v1 v3) v4 v5 v6 v7).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] := projected (k:="stat_for_var_1") (xs:=[(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val]) r931 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_out_ter_2 v1 v3 (first (inputs "stat_for_var_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] i3)) z3.1
    have z5 : Free (@F.resvalue_empty_0).val := assembled (k:="resvalue_empty") (xs:=[]) r482 trivial
    have z6 : Free (@F.stat_for_2_5 v4 (@F.resvalue_empty_0) v5 v6 v7).val := assembled (k:="stat_for_2") (xs:=[v4.val,(@F.resvalue_empty_0).val,v5.val,v6.val,v7.val]) r922 ⟨z3.2.1, z5, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h1 : Ready (.stat v1 v2 (F.stat_for_2_5 v4 (F.resvalue_empty_0) v5 v6 v7) v8) := ⟨⟨(first (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_for_var_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] i3)))), i2, (@total_stat_for_2_5 v4 (@F.resvalue_empty_0) v5 v6 v7 (first (rest (inputs "stat_for_var_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] i3))) (@total_resvalue_empty_0).2 (first (rest (rest (inputs "stat_for_var_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] i3)))) (first (rest (rest (rest (inputs "stat_for_var_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for_var_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] i3))))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v8.val.ok = true := (firstChild prior h1).1
    have z9 : Free v8.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 _v1 v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (show E .t_ext_stat from (@F.stat_continue_1 v2)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val] := projected (k:="stat_continue") (xs:=[v2.val]) r908 i3 before.2.2
    have z4 : Free (@F.res_continue_1 v2).val := @make_res_continue_1 v2 z3.1
    have z5 : Free (@F.out_ter_2 v0 (@F.res_continue_1 v2)).val := @make_out_ter_2 v0 (@F.res_continue_1 v2) before.1 z4
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_continue_1 v2) i1 (@total_res_continue_1 v2 (first (inputs "stat_continue" [v2.val] i3))).2).2, z5⟩, noMore⟩)
  (fun v0 _v1 v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (show E .t_ext_stat from (@F.stat_break_1 v2)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val] := projected (k:="stat_break") (xs:=[v2.val]) r907 i3 before.2.2
    have z4 : Free (@F.res_break_1 v2).val := @make_res_break_1 v2 z3.1
    have z5 : Free (@F.out_ter_2 v0 (@F.res_break_1 v2)).val := @make_out_ter_2 v0 (@F.res_break_1 v2) before.1 z4
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_break_1 v2) i1 (@total_res_break_1 v2 (first (inputs "stat_break" [v2.val] i3))).2).2, z5⟩, noMore⟩)
  (fun v0 _v1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z4 : Free (@F.undef_0).val := bounded_prim (@F.undef_0) (@total_undef_0).2
    have z5 : Free (@F.value_prim_1 (@F.undef_0)).val := @make_value_prim_1 (@F.undef_0) z4
    have z6 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) z5
    have z7 : Free (@F.res_return_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val := @make_res_return_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_return_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val := @make_out_ter_2 v0 (@F.res_return_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) before.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_return_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) i1 (@total_res_return_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2).2, z8⟩, noMore⟩)
  step

theorem transferFamily03 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family03 cfg g xs) : Transfer g xs :=
  Execution.Family03.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_return_1 (@F.Some_1 .t_expr v2))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.Some_1 .t_expr v2).val] := projected (k:="stat_return") (xs:=[(@F.Some_1 .t_expr v2).val]) r936 i3 before.2.2
    have z4 : FreeList [v2.val] := projected (k:="Some") (xs:=[v2.val]) r70 (first (inputs "stat_return" [(@F.Some_1 .t_expr v2).val] i3)) z3.1
    have z5 : Free (@F.spec_expr_get_value_1 v2).val := assembled (k:="spec_expr_get_value") (xs:=[v2.val]) r724 ⟨z4.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (inputs "Some" [v2.val] (first (inputs "stat_return" [(@F.Some_1 .t_expr v2).val] i3))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z8 : Free v4.val := (firstChild prior h1).2
    have z9 : Free (@F.stat_return_1_1 v4).val := assembled (k:="stat_return_1") (xs:=[v4.val]) r937 ⟨z8, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_return_1_1 v4) v3) := ⟨⟨i1, i2, (@total_stat_return_1_1 v4 d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v3.val.ok = true := (later prior h2).1
    have z12 : Free v3.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.stat_return_1_1 (@F.ret_2 .t_value v1 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.ret_2 .t_value v1 v3).val] := projected (k:="stat_return_1") (xs:=[(@F.ret_2 .t_value v1 v3).val]) r937 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_ret_2 .t_value v1 v3 (first (inputs "stat_return_1" [(@F.ret_2 .t_value v1 v3).val] i3)) z3.1
    have z5 : Free (@F.resvalue_value_1 v3).val := @make_resvalue_value_1 v3 z4.2.1
    have z6 : Free (@F.res_return_1 (@F.resvalue_value_1 v3)).val := @make_res_return_1 (@F.resvalue_value_1 v3) z5
    have z7 : Free (@F.out_ter_2 v1 (@F.res_return_1 (@F.resvalue_value_1 v3))).val := @make_out_ter_2 v1 (@F.res_return_1 (@F.resvalue_value_1 v3)) z4.1 z6
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_return_1 (@F.resvalue_value_1 v3)) (first (inputs "ret" [v1.val,v3.val] (first (inputs "stat_return_1" [(@F.ret_2 .t_value v1 v3).val] i3)))) (@total_res_return_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "stat_return_1" [(@F.ret_2 .t_value v1 v3).val] i3)))))).2).2).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_with_2 v2 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="stat_with") (xs:=[v2.val,v3.val]) r981 i3 before.2.2
    have z4 : Free (@F.spec_to_object_0).val := assembled (k:="spec_to_object") (xs:=[]) r893 trivial
    have z5 : Free (@F.spec_expr_get_value_conv_2 (@F.spec_to_object_0) v2).val := assembled (k:="spec_expr_get_value_conv") (xs:=[(@F.spec_to_object_0).val,v2.val]) r726 ⟨z4, z3.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_object_0) v2) v4) := ⟨⟨i1, i2, (@total_spec_expr_get_value_conv_2 (@F.spec_to_object_0) v2 (@total_spec_to_object_0).2 (first (inputs "stat_with" [v2.val,v3.val] i3))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z8 : Free v4.val := (firstChild prior h1).2
    have z9 : Free (@F.stat_with_1_2 v3 v4).val := assembled (k:="stat_with_1") (xs:=[v3.val,v4.val]) r982 ⟨z3.2.1, z8, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_with_1_2 v3 v4) v5) := ⟨⟨i1, i2, (@total_stat_with_1_2 v3 v4 (first (rest (inputs "stat_with" [v2.val,v3.val] i3))) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z12 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 g2 g3 entry before prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.stat_with_1_2 v4 (@F.vret_2 v1 (@F.value_object_1 v5))).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] := projected (k:="stat_with_1") (xs:=[v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val]) r982 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.value_object_1 v5).val] := @expose_vret_2 v1 (@F.value_object_1 v5) (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3))) z3.2.1
    have z5 : Free (@F.execution_ctx_lexical_env_1 v3).val := @make_execution_ctx_lexical_env_1 v3 before.2.1
    have z6 : Free v7.val := moved g1 z5
    have z7 : Free v5.val := bounded_object_loc v5 (Witness.total v5 rfl)
    have z8 : Free (@F.provide_this_true_0).val := bounded_bool (@F.provide_this_true_0) (@total_provide_this_true_0).2
    have z9 : Free (@F.lexical_env_alloc_object_4 v1 v7 v5 (@F.provide_this_true_0)).val := @make_lexical_env_alloc_object_4 v1 v7 v5 (@F.provide_this_true_0) z4.1 z6 z7 z8
    have z10 : Free (@F.sym42 (.seq .t_env_loc) .t_state v8 v2).val := moved g2 z9
    have z11 : FreeList [v8.val,v2.val] := projected (k:=",") (xs:=[v8.val,v2.val]) r42 (transfer g2 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v1 (Stored.stateFits v1 (first (inputs "vret" [v1.val,(@F.value_object_1 v5).val] (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3)))))); exact (@total_lexical_env_alloc_object_4 v1 v7 v5 (@F.provide_this_true_0) (first (inputs "vret" [v1.val,(@F.value_object_1 v5).val] (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3))))) (transfer g1 (by exact (@total_execution_ctx_lexical_env_1 v3 i2 (by rw [widthContext v3 (Stored.contextFits v3 i2)]; decide)).2)) (Witness.total v5 rfl) (@total_provide_this_true_0).2 (by rw [widthState v1 (Stored.stateFits v1 (first (inputs "vret" [v1.val,(@F.value_object_1 v5).val] (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3))))))]; decide) w_0_0 w_0_1).2)) z10
    have z12 : Free (@F.execution_ctx_with_lex_2 v3 v8).val := @make_execution_ctx_with_lex_2 v3 v8 before.2.1 z11.1
    have z13 : Free v9.val := moved g3 z12
    have h4 : Ready (.stat v2 v9 v4 v6) := ⟨⟨(first (rest (inputs "," [v8.val,v2.val] (transfer g2 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v1 (Stored.stateFits v1 (first (inputs "vret" [v1.val,(@F.value_object_1 v5).val] (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3)))))); exact (@total_lexical_env_alloc_object_4 v1 v7 v5 (@F.provide_this_true_0) (first (inputs "vret" [v1.val,(@F.value_object_1 v5).val] (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3))))) (transfer g1 (by exact (@total_execution_ctx_lexical_env_1 v3 i2 (by rw [widthContext v3 (Stored.contextFits v3 i2)]; decide)).2)) (Witness.total v5 rfl) (@total_provide_this_true_0).2 (by rw [widthState v1 (Stored.stateFits v1 (first (inputs "vret" [v1.val,(@F.value_object_1 v5).val] (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3))))))]; decide) w_0_0 w_0_1).2))))), (transfer g3 (@total_execution_ctx_with_lex_2 v3 v8 i2 (first (inputs "," [v8.val,v2.val] (transfer g2 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v1 (Stored.stateFits v1 (first (inputs "vret" [v1.val,(@F.value_object_1 v5).val] (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3)))))); exact (@total_lexical_env_alloc_object_4 v1 v7 v5 (@F.provide_this_true_0) (first (inputs "vret" [v1.val,(@F.value_object_1 v5).val] (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3))))) (transfer g1 (by exact (@total_execution_ctx_lexical_env_1 v3 i2 (by rw [widthContext v3 (Stored.contextFits v3 i2)]; decide)).2)) (Witness.total v5 rfl) (@total_provide_this_true_0).2 (by rw [widthState v1 (Stored.stateFits v1 (first (inputs "vret" [v1.val,(@F.value_object_1 v5).val] (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3))))))]; decide) w_0_0 w_0_1).2))))).2), (first (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3))⟩, ⟨z11.2.1, z13, z3.1⟩⟩
    have d4 : v6.val.ok = true := (firstChild prior h4).1
    have z16 : Free v6.val := (firstChild prior h4).2
    exact ⟨⟨d4, z16⟩, oneMore h4⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_switch_3 v5 v2 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v5.val,v2.val,v4.val] := projected (k:="stat_switch") (xs:=[v5.val,v2.val,v4.val]) r938 i3 before.2.2
    have z4 : Free (@F.spec_expr_get_value_1 v2).val := assembled (k:="spec_expr_get_value") (xs:=[v2.val]) r724 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_1 v2) v6) := ⟨⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (rest (inputs "stat_switch" [v5.val,v2.val,v4.val] i3)))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z7 : Free v6.val := (firstChild prior h1).2
    have z8 : Free (@F.stat_switch_1_3 v6 v5 v4).val := assembled (k:="stat_switch_1") (xs:=[v6.val,v5.val,v4.val]) r939 ⟨z7, z3.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_switch_1_3 v6 v5 v4) v3) := ⟨⟨i1, i2, (@total_stat_switch_1_3 v6 v5 v4 d1 (first (inputs "stat_switch" [v5.val,v2.val,v4.val] i3)) (first (rest (rest (inputs "stat_switch" [v5.val,v2.val,v4.val] i3))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v3.val.ok = true := (later prior h2).1
    have z11 : Free v3.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_1_3 (@F.ret_2 .t_value v0 v3) v7 (@F.switchbody_nodefault_1 v6)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val] := projected (k:="stat_switch_1") (xs:=[(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val]) r939 i3 before.2.2
    have z4 : FreeList [v0.val,v3.val] := @expose_ret_2 .t_value v0 v3 (first (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val] i3)) z3.1
    have z5 : FreeList [v6.val] := projected (k:="switchbody_nodefault") (xs:=[v6.val]) r990 (first (rest (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val] i3)))) z3.2.2.1
    have z6 : Free (@F.resvalue_empty_0).val := assembled (k:="resvalue_empty") (xs:=[]) r482 trivial
    have z7 : Free (@F.stat_switch_nodefault_1_3 v3 (@F.resvalue_empty_0) v6).val := assembled (k:="stat_switch_nodefault_1") (xs:=[v3.val,(@F.resvalue_empty_0).val,v6.val]) r954 ⟨z4.2.1, z6, z5.1, trivial⟩
    have h1 : Ready (.stat v0 v2 (F.stat_switch_nodefault_1_3 v3 (F.resvalue_empty_0) v6) v5) := ⟨⟨(first (inputs "ret" [v0.val,v3.val] (first (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val] i3)))), i2, (@total_stat_switch_nodefault_1_3 v3 (@F.resvalue_empty_0) v6 (first (rest (inputs "ret" [v0.val,v3.val] (first (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val] i3))))) (@total_resvalue_empty_0).2 (first (inputs "switchbody_nodefault" [v6.val] (first (rest (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val] i3))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z10 : Free v5.val := (firstChild prior h1).2
    have z11 : Free (@F.stat_switch_2_2 v5 v7).val := assembled (k:="stat_switch_2") (xs:=[v5.val,v7.val]) r940 ⟨z10, z3.2.1, trivial⟩
    have h2 : Ready (.stat v0 v2 (F.stat_switch_2_2 v5 v7) v4) := ⟨⟨(first (inputs "ret" [v0.val,v3.val] (first (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val] i3)))), i2, (@total_stat_switch_2_2 v5 v7 d1 (first (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val] i3)))).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z14 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z14⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_1_3 (@F.ret_2 .t_value v0 v5) v9 (@F.switchbody_withdefault_3 v6 v8 v7)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] := projected (k:="stat_switch_1") (xs:=[(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val]) r939 i3 before.2.2
    have z4 : FreeList [v0.val,v5.val] := @expose_ret_2 .t_value v0 v5 (first (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] i3)) z3.1
    have z5 : FreeList [v6.val,v8.val,v7.val] := projected (k:="switchbody_withdefault") (xs:=[v6.val,v8.val,v7.val]) r991 (first (rest (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] i3)))) z3.2.2.1
    have z6 : Free (@F.false_0).val := bounded_bool (@F.false_0) (@total_false_0).2
    have z7 : Free (@F.resvalue_empty_0).val := assembled (k:="resvalue_empty") (xs:=[]) r482 trivial
    have z8 : Free (@F.stat_switch_default_A_1_6 (@F.false_0) v5 (@F.resvalue_empty_0) v6 v8 v7).val := assembled (k:="stat_switch_default_A_1") (xs:=[(@F.false_0).val,v5.val,(@F.resvalue_empty_0).val,v6.val,v8.val,v7.val]) r945 ⟨z6, z4.2.1, z7, z5.1, z5.2.1, z5.2.2.1, trivial⟩
    have h1 : Ready (.stat v0 v2 (F.stat_switch_default_A_1_6 (F.false_0) v5 (F.resvalue_empty_0) v6 v8 v7) v4) := ⟨⟨(first (inputs "ret" [v0.val,v5.val] (first (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] i3)))), i2, (@total_stat_switch_default_A_1_6 (@F.false_0) v5 (@F.resvalue_empty_0) v6 v8 v7 (@total_false_0).2 (first (rest (inputs "ret" [v0.val,v5.val] (first (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] i3))))) (@total_resvalue_empty_0).2 (first (inputs "switchbody_withdefault" [v6.val,v8.val,v7.val] (first (rest (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] i3)))))) (first (rest (inputs "switchbody_withdefault" [v6.val,v8.val,v7.val] (first (rest (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] i3))))))) (first (rest (rest (inputs "switchbody_withdefault" [v6.val,v8.val,v7.val] (first (rest (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] i3))))))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z11 : Free v4.val := (firstChild prior h1).2
    have z12 : Free (@F.stat_switch_2_2 v4 v9).val := assembled (k:="stat_switch_2") (xs:=[v4.val,v9.val]) r940 ⟨z11, z3.2.1, trivial⟩
    have h2 : Ready (.stat v0 v2 (F.stat_switch_2_2 v4 v9) v3) := ⟨⟨(first (inputs "ret" [v0.val,v5.val] (first (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] i3)))), i2, (@total_stat_switch_2_2 v4 v9 d1 (first (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] i3)))).2⟩, ⟨z4.1, before.2.1, z12⟩⟩
    have d2 : v3.val.ok = true := (later prior h2).1
    have z15 : Free v3.val := (later prior h2).2
    exact ⟨⟨d2, z15⟩, twoMore h1 h2⟩)
  (fun v0 _v1 _v2 v3 v4 v5 v6 g1 g2 entry before _prior => by
    have i3 : (@F.stat_switch_2_2 (@F.out_ter_2 v0 v3) v6).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v0 v3).val,v6.val] := projected (k:="stat_switch_2") (xs:=[(@F.out_ter_2 v0 v3).val,v6.val]) r940 i3 before.2.2
    have z4 : FreeList [v0.val,v3.val] := @expose_out_ter_2 v0 v3 (first (inputs "stat_switch_2" [(@F.out_ter_2 v0 v3).val,v6.val] i3)) z3.1
    have z5 : Free (@F.res_intro_3 (@F.restype_break_0) v4 v5).val := moved g1.symm z4.2.1
    have z6 : FreeList [(@F.restype_break_0).val,v4.val,v5.val] := @expose_res_intro_3 (@F.restype_break_0) v4 v5 (transfer g1.symm (first (inputs "res_label_in" [v3.val,v6.val] (positive g2)))) z5
    have z7 : Free (@F.res_normal_1 v4).val := @make_res_normal_1 v4 z6.2.1
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 v4)).val := @make_out_ter_2 v0 (@F.res_normal_1 v4) z4.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 v4) (first (inputs "out_ter" [v0.val,v3.val] (first (inputs "stat_switch_2" [(@F.out_ter_2 v0 v3).val,v6.val] i3)))) (@total_res_normal_1 v4 (first (rest (inputs "res_intro" [(@F.restype_break_0).val,v4.val,v5.val] (transfer g1.symm (first (rest (inputs "out_ter" [v0.val,v3.val] (first (inputs "stat_switch_2" [(@F.out_ter_2 v0 v3).val,v6.val] i3)))))))))).2).2, z8⟩, noMore⟩)
  (fun _v0 v1 _v2 v3 v4 entry before _prior => by
    have i3 : (@F.stat_switch_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] := projected (k:="stat_switch_2") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val]) r940 i3 before.2.2
    exact ⟨⟨(first (inputs "stat_switch_2" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] i3)), z3.1⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_nodefault_1_3 v2 v3 (@F.nil_0 .t_switchclause)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,(@F.nil_0 .t_switchclause).val] := projected (k:="stat_switch_nodefault_1") (xs:=[v2.val,v3.val,(@F.nil_0 .t_switchclause).val]) r954 i3 before.2.2
    have z4 : Free (@F.stat_switch_nodefault_5_2 v3 (@F.nil_0 .t_switchclause)).val := assembled (k:="stat_switch_nodefault_5") (xs:=[v3.val,(@F.nil_0 .t_switchclause).val]) r958 ⟨z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_switch_nodefault_5_2 v3 (F.nil_0)) v4) := ⟨⟨i1, i2, (@total_stat_switch_nodefault_5_2 v3 (@F.nil_0 .t_switchclause) (first (rest (inputs "stat_switch_nodefault_1" [v2.val,v3.val,(@F.nil_0 .t_switchclause).val] i3))) (@total_nil_0 .t_switchclause).2).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_nodefault_1_3 v3 v4 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6).val] := projected (k:="stat_switch_nodefault_1") (xs:=[v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6).val]) r954 i3 before.2.2
    have z4 : FreeList [(@F.switchclause_intro_2 v2 v5).val,v6.val] := @expose_sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6 rfl (first (rest (rest (inputs "stat_switch_nodefault_1" [v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6).val] i3)))) z3.2.2.1
    have z5 : FreeList [v2.val,v5.val] := projected (k:="switchclause_intro") (xs:=[v2.val,v5.val]) r992 (first (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v6.val] (first (rest (rest (inputs "stat_switch_nodefault_1" [v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6).val] i3)))))) z4.1
    have z6 : Free (@F.spec_expr_get_value_1 v2).val := assembled (k:="spec_expr_get_value") (xs:=[v2.val]) r724 ⟨z5.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_1 v2) v8) := ⟨⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (inputs "switchclause_intro" [v2.val,v5.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v6.val] (first (rest (rest (inputs "stat_switch_nodefault_1" [v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6).val] i3))))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v8.val.ok = true := (firstChild prior h1).1
    have z9 : Free v8.val := (firstChild prior h1).2
    have z10 : Free (@F.stat_switch_nodefault_2_5 v8 v3 v4 v5 v6).val := assembled (k:="stat_switch_nodefault_2") (xs:=[v8.val,v3.val,v4.val,v5.val,v6.val]) r955 ⟨z9, z3.1, z3.2.1, z5.2.1, z4.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_switch_nodefault_2_5 v8 v3 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_stat_switch_nodefault_2_5 v8 v3 v4 v5 v6 d1 (first (inputs "stat_switch_nodefault_1" [v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6).val] i3)) (first (rest (inputs "stat_switch_nodefault_1" [v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6).val] i3))) (first (rest (inputs "switchclause_intro" [v2.val,v5.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v6.val] (first (rest (rest (inputs "stat_switch_nodefault_1" [v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6).val] i3))))))))) (first (rest (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v6.val] (first (rest (rest (inputs "stat_switch_nodefault_1" [v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6).val] i3)))))))).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z13 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_nodefault_2_5 (@F.ret_2 .t_value v1 v5) v4 v6 v7 v8).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] := projected (k:="stat_switch_nodefault_2") (xs:=[(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val]) r955 i3 before.2.2
    have z4 : FreeList [v1.val,v5.val] := @expose_ret_2 .t_value v1 v5 (first (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] i3)) z3.1
    have z5 : Free (@F.strict_equality_test_2 v5 v4).val := bounded_bool (@F.strict_equality_test_2 v5 v4) (@total_strict_equality_test_2 v5 v4 (first (rest (inputs "ret" [v1.val,v5.val] (first (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] i3))))) (first (rest (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] i3)))).2
    have z6 : Free v3.val := moved g1 z5
    have z7 : Free (@F.stat_switch_nodefault_3_5 v3 v4 v6 v7 v8).val := assembled (k:="stat_switch_nodefault_3") (xs:=[v3.val,v4.val,v6.val,v7.val,v8.val]) r956 ⟨z6, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v1 v2 (F.stat_switch_nodefault_3_5 v3 v4 v6 v7 v8) v9) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] i3)))), i2, (@total_stat_switch_nodefault_3_5 v3 v4 v6 v7 v8 (transfer g1 (@total_strict_equality_test_2 v5 v4 (first (rest (inputs "ret" [v1.val,v5.val] (first (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] i3))))) (first (rest (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] i3)))).2) (first (rest (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] i3))) (first (rest (rest (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] i3)))) (first (rest (rest (rest (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] i3))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d2 : v9.val.ok = true := (firstChild prior h2).1
    have z10 : Free v9.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_nodefault_3_5 (@F.false_0) v2 v3 v5 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val] := projected (k:="stat_switch_nodefault_3") (xs:=[(@F.false_0).val,v2.val,v3.val,v5.val,v4.val]) r956 i3 before.2.2
    have z4 : Free (@F.stat_switch_nodefault_1_3 v2 v3 v4).val := assembled (k:="stat_switch_nodefault_1") (xs:=[v2.val,v3.val,v4.val]) r954 ⟨z3.2.1, z3.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_switch_nodefault_1_3 v2 v3 v4) v6) := ⟨⟨i1, i2, (@total_stat_switch_nodefault_1_3 v2 v3 v4 (first (rest (inputs "stat_switch_nodefault_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val] i3))) (first (rest (rest (inputs "stat_switch_nodefault_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val] i3)))) (first (rest (rest (rest (rest (inputs "stat_switch_nodefault_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val] i3))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z7 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_nodefault_3_5 (@F.true_0) v6 v7 v2 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.true_0).val,v6.val,v7.val,v2.val,v5.val] := projected (k:="stat_switch_nodefault_3") (xs:=[(@F.true_0).val,v6.val,v7.val,v2.val,v5.val]) r956 i3 before.2.2
    have z4 : Free (@F.stat_block_1 v2).val := assembled (k:="stat_block") (xs:=[v2.val]) r904 ⟨z3.2.2.2.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_block_1 v2) v4) := ⟨⟨i1, i2, (@total_stat_block_1 v2 (first (rest (rest (rest (inputs "stat_switch_nodefault_3" [(@F.true_0).val,v6.val,v7.val,v2.val,v5.val] i3)))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    have z8 : Free (@F.stat_switch_nodefault_4_2 v4 v5).val := assembled (k:="stat_switch_nodefault_4") (xs:=[v4.val,v5.val]) r957 ⟨z7, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_switch_nodefault_4_2 v4 v5) v3) := ⟨⟨i1, i2, (@total_stat_switch_nodefault_4_2 v4 v5 d1 (first (rest (rest (rest (rest (inputs "stat_switch_nodefault_3" [(@F.true_0).val,v6.val,v7.val,v2.val,v5.val] i3))))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v3.val.ok = true := (later prior h2).1
    have z11 : Free v3.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_nodefault_4_2 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] := projected (k:="stat_switch_nodefault_4") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val]) r957 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 v3).val] := @expose_out_ter_2 v1 (@F.res_normal_1 v3) (first (inputs "stat_switch_nodefault_4" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] i3)) z3.1
    have z5 : FreeList [v3.val] := @expose_res_normal_1 v3 (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "stat_switch_nodefault_4" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] i3))))) z4.2.1
    have z6 : Free (@F.stat_switch_nodefault_5_2 v3 v4).val := assembled (k:="stat_switch_nodefault_5") (xs:=[v3.val,v4.val]) r958 ⟨z5.1, z3.2.1, trivial⟩
    have h1 : Ready (.stat v1 v2 (F.stat_switch_nodefault_5_2 v3 v4) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "stat_switch_nodefault_4" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] i3)))), i2, (@total_stat_switch_nodefault_5_2 v3 v4 (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "stat_switch_nodefault_4" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] i3))))))) (first (rest (inputs "stat_switch_nodefault_4" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] i3)))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z9 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 _v1 v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_switch_nodefault_5_2 v2 (@F.nil_0 .t_switchclause)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.nil_0 .t_switchclause).val] := projected (k:="stat_switch_nodefault_5") (xs:=[v2.val,(@F.nil_0 .t_switchclause).val]) r958 i3 before.2.2
    have z4 : Free (@F.res_normal_1 v2).val := @make_res_normal_1 v2 z3.1
    have z5 : Free (@F.out_ter_2 v0 (@F.res_normal_1 v2)).val := @make_out_ter_2 v0 (@F.res_normal_1 v2) before.1 z4
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 v2) i1 (@total_res_normal_1 v2 (first (inputs "stat_switch_nodefault_5" [v2.val,(@F.nil_0 .t_switchclause).val] i3))).2).2, z5⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_nodefault_5_2 v6 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5)).val.ok = true := entry.2.2
    have z3 : FreeList [v6.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5).val] := projected (k:="stat_switch_nodefault_5") (xs:=[v6.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5).val]) r958 i3 before.2.2
    have z4 : FreeList [(@F.switchclause_intro_2 v7 v2).val,v5.val] := @expose_sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5 rfl (first (rest (inputs "stat_switch_nodefault_5" [v6.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5).val] i3))) z3.2.1
    have z5 : FreeList [v7.val,v2.val] := projected (k:="switchclause_intro") (xs:=[v7.val,v2.val]) r992 (first (inputs "::" [(@F.switchclause_intro_2 v7 v2).val,v5.val] (first (rest (inputs "stat_switch_nodefault_5" [v6.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5).val] i3))))) z4.1
    have z6 : Free (@F.stat_block_1 v2).val := assembled (k:="stat_block") (xs:=[v2.val]) r904 ⟨z5.2.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_block_1 v2) v4) := ⟨⟨i1, i2, (@total_stat_block_1 v2 (first (rest (inputs "switchclause_intro" [v7.val,v2.val] (first (inputs "::" [(@F.switchclause_intro_2 v7 v2).val,v5.val] (first (rest (inputs "stat_switch_nodefault_5" [v6.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5).val] i3))))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z9 : Free v4.val := (firstChild prior h1).2
    have z10 : Free (@F.stat_switch_nodefault_6_3 v6 v4 v5).val := assembled (k:="stat_switch_nodefault_6") (xs:=[v6.val,v4.val,v5.val]) r959 ⟨z3.1, z9, z4.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_switch_nodefault_6_3 v6 v4 v5) v3) := ⟨⟨i1, i2, (@total_stat_switch_nodefault_6_3 v6 v4 v5 (first (inputs "stat_switch_nodefault_5" [v6.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5).val] i3)) d1 (first (rest (inputs "::" [(@F.switchclause_intro_2 v7 v2).val,v5.val] (first (rest (inputs "stat_switch_nodefault_5" [v6.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5).val] i3))))))).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v3.val.ok = true := (later prior h2).1
    have z13 : Free v3.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _gextra1 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_nodefault_6_3 v4 (@F.out_ter_2 v1 v3) v6).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,(@F.out_ter_2 v1 v3).val,v6.val] := projected (k:="stat_switch_nodefault_6") (xs:=[v4.val,(@F.out_ter_2 v1 v3).val,v6.val]) r959 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_out_ter_2 v1 v3 (first (rest (inputs "stat_switch_nodefault_6" [v4.val,(@F.out_ter_2 v1 v3).val,v6.val] i3))) z3.2.1
    have z7 : Free (@F.res_value_1 v3).val := @make_res_value_1 v3 z4.2.1
    have z8 : Free (choose ((F.res_value_1 v3) ≠ (F.resvalue_empty_0)) (F.res_value_1 v3) v4).val := eitherFree ((F.res_value_1 v3) ≠ (F.resvalue_empty_0)) (@F.res_value_1 v3) v4 z7 z3.1
    have z9 : Free v5.val := moved g1 z8
    have z10 : Free (@F.stat_switch_nodefault_5_2 v5 v6).val := assembled (k:="stat_switch_nodefault_5") (xs:=[v5.val,v6.val]) r958 ⟨z9, z3.2.2.1, trivial⟩
    have h2 : Ready (.stat v1 v2 (F.stat_switch_nodefault_5_2 v5 v6) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_switch_nodefault_6" [v4.val,(@F.out_ter_2 v1 v3).val,v6.val] i3))))), i2, (@total_stat_switch_nodefault_5_2 v5 v6 (transfer g1 (alternatives ((F.res_value_1 v3) ≠ (F.resvalue_empty_0)) (@F.res_value_1 v3) v4 (by exact (@total_res_value_1 v3 (first (rest (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_switch_nodefault_6" [v4.val,(@F.out_ter_2 v1 v3).val,v6.val] i3)))))) (by rw [widthRes v3 (Stored.resFits v3 (first (rest (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_switch_nodefault_6" [v4.val,(@F.out_ter_2 v1 v3).val,v6.val] i3)))))))]; decide)).2) (first (inputs "stat_switch_nodefault_6" [v4.val,(@F.out_ter_2 v1 v3).val,v6.val] i3)))) (first (rest (rest (inputs "stat_switch_nodefault_6" [v4.val,(@F.out_ter_2 v1 v3).val,v6.val] i3))))).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z13 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z13⟩, oneMore h2⟩)
  (fun v0 _v1 _v2 v3 v4 v5 v6 g1 _g2 g3 entry before _prior => by
    have i3 : (@F.stat_switch_nodefault_6_3 v6 (@F.out_ter_2 v0 v3) v5).val.ok = true := entry.2.2
    have z3 : FreeList [v6.val,(@F.out_ter_2 v0 v3).val,v5.val] := projected (k:="stat_switch_nodefault_6") (xs:=[v6.val,(@F.out_ter_2 v0 v3).val,v5.val]) r959 i3 before.2.2
    have z4 : FreeList [v0.val,v3.val] := @expose_out_ter_2 v0 v3 (first (rest (inputs "stat_switch_nodefault_6" [v6.val,(@F.out_ter_2 v0 v3).val,v5.val] i3))) z3.2.1
    have z5 : Free (@F.res_overwrite_value_if_empty_2 v6 v3).val := @make_res_overwrite_value_if_empty_2 v6 v3 z3.1 z4.2.1
    have z6 : Free v4.val := moved g3 z5
    have z7 : Free (@F.out_ter_2 v0 v4).val := @make_out_ter_2 v0 v4 z4.1 z6
    exact ⟨⟨(@total_out_ter_2 v0 v4 (first (inputs "out_ter" [v0.val,v3.val] (first (rest (inputs "stat_switch_nodefault_6" [v6.val,(@F.out_ter_2 v0 v3).val,v5.val] i3))))) (transfer g3 (@total_res_overwrite_value_if_empty_2 v6 v3 (first (inputs "stat_switch_nodefault_6" [v6.val,(@F.out_ter_2 v0 v3).val,v5.val] i3)) (first (inputs "abrupt_res" [v3.val] (positive g1)))).2)).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_A_1_6 (@F.true_0) v2 v3 (@F.nil_0 .t_switchclause) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.true_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] := projected (k:="stat_switch_default_A_1") (xs:=[(@F.true_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val]) r945 i3 before.2.2
    have z4 : Free (@F.stat_switch_default_5_4 v2 v3 v4 v5).val := assembled (k:="stat_switch_default_5") (xs:=[v2.val,v3.val,v4.val,v5.val]) r941 ⟨z3.2.1, z3.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_switch_default_5_4 v2 v3 v4 v5) v6) := ⟨⟨i1, i2, (@total_stat_switch_default_5_4 v2 v3 v4 v5 (first (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] i3))) (first (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] i3)))) (first (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] i3)))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z7 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_A_1_6 (@F.false_0) v2 v3 (@F.nil_0 .t_switchclause) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.false_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] := projected (k:="stat_switch_default_A_1") (xs:=[(@F.false_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val]) r945 i3 before.2.2
    have z4 : Free (@F.stat_switch_default_B_1_4 v2 v3 v4 v5).val := assembled (k:="stat_switch_default_B_1") (xs:=[v2.val,v3.val,v4.val,v5.val]) r950 ⟨z3.2.1, z3.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_switch_default_B_1_4 v2 v3 v4 v5) v6) := ⟨⟨i1, i2, (@total_stat_switch_default_B_1_4 v2 v3 v4 v5 (first (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] i3))) (first (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] i3)))) (first (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] i3)))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z7 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_A_1_6 (@F.true_0) v4 v5 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8) v7 v9).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] := projected (k:="stat_switch_default_A_1") (xs:=[(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val]) r945 i3 before.2.2
    have z4 : FreeList [(@F.switchclause_intro_2 v2 v6).val,v8.val] := @expose_sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8 rfl (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] i3))))) z3.2.2.2.1
    have z5 : FreeList [v2.val,v6.val] := projected (k:="switchclause_intro") (xs:=[v2.val,v6.val]) r992 (first (inputs "::" [(@F.switchclause_intro_2 v2 v6).val,v8.val] (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] i3))))))) z4.1
    have z6 : Free (@F.stat_switch_default_A_4_6 v5 v4 v6 v8 v7 v9).val := assembled (k:="stat_switch_default_A_4") (xs:=[v5.val,v4.val,v6.val,v8.val,v7.val,v9.val]) r948 ⟨z3.2.2.1, z3.2.1, z5.2.1, z4.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_switch_default_A_4_6 v5 v4 v6 v8 v7 v9) v3) := ⟨⟨i1, i2, (@total_stat_switch_default_A_4_6 v5 v4 v6 v8 v7 v9 (first (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] i3)))) (first (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] i3))) (first (rest (inputs "switchclause_intro" [v2.val,v6.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v6).val,v8.val] (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] i3)))))))))) (first (rest (inputs "::" [(@F.switchclause_intro_2 v2 v6).val,v8.val] (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] i3)))))))) (first (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] i3)))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z9 : Free v3.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_A_1_6 (@F.false_0) v3 v4 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7) v6 v8).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] := projected (k:="stat_switch_default_A_1") (xs:=[(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val]) r945 i3 before.2.2
    have z4 : FreeList [(@F.switchclause_intro_2 v2 v5).val,v7.val] := @expose_sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7 rfl (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] i3))))) z3.2.2.2.1
    have z5 : FreeList [v2.val,v5.val] := projected (k:="switchclause_intro") (xs:=[v2.val,v5.val]) r992 (first (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v7.val] (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] i3))))))) z4.1
    have z6 : Free (@F.spec_expr_get_value_1 v2).val := assembled (k:="spec_expr_get_value") (xs:=[v2.val]) r724 ⟨z5.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_1 v2) v9) := ⟨⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (inputs "switchclause_intro" [v2.val,v5.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v7.val] (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] i3)))))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v9.val.ok = true := (firstChild prior h1).1
    have z9 : Free v9.val := (firstChild prior h1).2
    have z10 : Free (@F.stat_switch_default_A_2_7 v9 v3 v4 v5 v7 v6 v8).val := assembled (k:="stat_switch_default_A_2") (xs:=[v9.val,v3.val,v4.val,v5.val,v7.val,v6.val,v8.val]) r946 ⟨z9, z3.2.1, z3.2.2.1, z5.2.1, z4.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_switch_default_A_2_7 v9 v3 v4 v5 v7 v6 v8) v10) := ⟨⟨i1, i2, (@total_stat_switch_default_A_2_7 v9 v3 v4 v5 v7 v6 v8 d1 (first (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] i3))) (first (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] i3)))) (first (rest (inputs "switchclause_intro" [v2.val,v5.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v7.val] (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] i3)))))))))) (first (rest (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v7.val] (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] i3)))))))) (first (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] i3)))))))).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v10.val.ok = true := (later prior h2).1
    have z13 : Free v10.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_A_2_7 (@F.ret_2 .t_value v1 v5) v4 v6 v7 v8 v9 v10).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] := projected (k:="stat_switch_default_A_2") (xs:=[(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val]) r946 i3 before.2.2
    have z4 : FreeList [v1.val,v5.val] := @expose_ret_2 .t_value v1 v5 (first (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3)) z3.1
    have z5 : Free (@F.strict_equality_test_2 v5 v4).val := bounded_bool (@F.strict_equality_test_2 v5 v4) (@total_strict_equality_test_2 v5 v4 (first (rest (inputs "ret" [v1.val,v5.val] (first (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3))))) (first (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3)))).2
    have z6 : Free v3.val := moved g1 z5
    have z7 : Free (@F.stat_switch_default_A_3_7 v3 v4 v6 v7 v8 v9 v10).val := assembled (k:="stat_switch_default_A_3") (xs:=[v3.val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val]) r947 ⟨z6, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, z3.2.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v1 v2 (F.stat_switch_default_A_3_7 v3 v4 v6 v7 v8 v9 v10) v11) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3)))), i2, (@total_stat_switch_default_A_3_7 v3 v4 v6 v7 v8 v9 v10 (transfer g1 (@total_strict_equality_test_2 v5 v4 (first (rest (inputs "ret" [v1.val,v5.val] (first (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3))))) (first (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3)))).2) (first (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3))) (first (rest (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3)))) (first (rest (rest (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3))))))) (first (rest (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3))))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d2 : v11.val.ok = true := (firstChild prior h2).1
    have z10 : Free v11.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  step

end JsProof.JSCert.Typed.NoSymbols
