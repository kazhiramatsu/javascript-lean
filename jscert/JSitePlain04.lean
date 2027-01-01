import JSitePlainTransfer

namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total Total.Site Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily04 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family04 cfg g xs) : Transfer g xs :=
  Execution.Family04.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_A_3_7 (@F.false_0) v2 v3 v5 v4 v6 v7).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] := projected (k:="stat_switch_default_A_3") (xs:=[(@F.false_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val]) r947 i3 before.2.2
    have z4 : Free (@F.stat_switch_default_A_1_6 (@F.false_0) v2 v3 v4 v6 v7).val := assembled (k:="stat_switch_default_A_1") (xs:=[(@F.false_0).val,v2.val,v3.val,v4.val,v6.val,v7.val]) r945 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, z3.2.2.2.2.2.2.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_switch_default_A_1_6 (F.false_0) v2 v3 v4 v6 v7) v8) := ⟨⟨i1, i2, (@total_stat_switch_default_A_1_6 (@F.false_0) v2 v3 v4 v6 v7 (@total_false_0).2 (first (rest (inputs "stat_switch_default_A_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3))) (first (rest (rest (inputs "stat_switch_default_A_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3)))) (first (rest (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3))))))) (first (rest (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3))))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v8.val.ok = true := (firstChild prior h1).1
    have z7 : Free v8.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_A_3_7 (@F.true_0) v2 v3 v5 v4 v6 v7).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] := projected (k:="stat_switch_default_A_3") (xs:=[(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val]) r947 i3 before.2.2
    have z4 : Free (@F.stat_switch_default_A_4_6 v3 v2 v5 v4 v6 v7).val := assembled (k:="stat_switch_default_A_4") (xs:=[v3.val,v2.val,v5.val,v4.val,v6.val,v7.val]) r948 ⟨z3.2.2.1, z3.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, z3.2.2.2.2.2.2.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_switch_default_A_4_6 v3 v2 v5 v4 v6 v7) v8) := ⟨⟨i1, i2, (@total_stat_switch_default_A_4_6 v3 v2 v5 v4 v6 v7 (first (rest (rest (inputs "stat_switch_default_A_3" [(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3)))) (first (rest (inputs "stat_switch_default_A_3" [(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3))) (first (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3))))))) (first (rest (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3))))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v8.val.ok = true := (firstChild prior h1).1
    have z7 : Free v8.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_A_4_6 v3 v9 v4 v5 v6 v7).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v9.val,v4.val,v5.val,v6.val,v7.val] := projected (k:="stat_switch_default_A_4") (xs:=[v3.val,v9.val,v4.val,v5.val,v6.val,v7.val]) r948 i3 before.2.2
    have z4 : Free (@F.stat_block_1 v4).val := assembled (k:="stat_block") (xs:=[v4.val]) r904 ⟨z3.2.2.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_block_1 v4) v2) := ⟨⟨i1, i2, (@total_stat_block_1 v4 (first (rest (rest (inputs "stat_switch_default_A_4" [v3.val,v9.val,v4.val,v5.val,v6.val,v7.val] i3))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v2.val.ok = true := (firstChild prior h1).1
    have z7 : Free v2.val := (firstChild prior h1).2
    have z8 : Free (@F.stat_switch_default_A_5_6 v3 v2 v9 v5 v6 v7).val := assembled (k:="stat_switch_default_A_5") (xs:=[v3.val,v2.val,v9.val,v5.val,v6.val,v7.val]) r949 ⟨z3.1, z7, z3.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_switch_default_A_5_6 v3 v2 v9 v5 v6 v7) v8) := ⟨⟨i1, i2, (@total_stat_switch_default_A_5_6 v3 v2 v9 v5 v6 v7 (first (inputs "stat_switch_default_A_4" [v3.val,v9.val,v4.val,v5.val,v6.val,v7.val] i3)) d1 (first (rest (inputs "stat_switch_default_A_4" [v3.val,v9.val,v4.val,v5.val,v6.val,v7.val] i3))) (first (rest (rest (rest (inputs "stat_switch_default_A_4" [v3.val,v9.val,v4.val,v5.val,v6.val,v7.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_switch_default_A_4" [v3.val,v9.val,v4.val,v5.val,v6.val,v7.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_4" [v3.val,v9.val,v4.val,v5.val,v6.val,v7.val] i3)))))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v8.val.ok = true := (later prior h2).1
    have z11 : Free v8.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_A_5_6 v4 (@F.out_ter_2 v0 (@F.res_normal_1 v5)) v3 v7 v9 v8).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] := projected (k:="stat_switch_default_A_5") (xs:=[v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val]) r949 i3 before.2.2
    have z4 : FreeList [v0.val,(@F.res_normal_1 v5).val] := @expose_out_ter_2 v0 (@F.res_normal_1 v5) (first (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] i3))) z3.2.1
    have z5 : FreeList [v5.val] := @expose_res_normal_1 v5 (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 v5).val] (first (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] i3)))))) z4.2.1
    have z6 : Free (choose (v5 ≠ (F.resvalue_empty_0)) v5 v4).val := eitherFree (v5 ≠ (F.resvalue_empty_0)) v5 v4 z5.1 z3.1
    have z7 : Free v6.val := moved g1 z6
    have z8 : Free (@F.true_0).val := bounded_bool (@F.true_0) (@total_true_0).2
    have z9 : Free (@F.stat_switch_default_A_1_6 (@F.true_0) v3 v6 v7 v9 v8).val := assembled (k:="stat_switch_default_A_1") (xs:=[(@F.true_0).val,v3.val,v6.val,v7.val,v9.val,v8.val]) r945 ⟨z8, z3.2.2.1, z7, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v2 (F.stat_switch_default_A_1_6 (F.true_0) v3 v6 v7 v9 v8) v10) := ⟨⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 v5).val] (first (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] i3))))), i2, (@total_stat_switch_default_A_1_6 (@F.true_0) v3 v6 v7 v9 v8 (@total_true_0).2 (first (rest (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] i3)))) (transfer g1 (alternatives (v5 ≠ (F.resvalue_empty_0)) v5 v4 (first (inputs "res_normal" [v5.val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 v5).val] (first (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] i3)))))))) (first (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] i3)))) (first (rest (rest (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] i3)))))))).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d2 : v10.val.ok = true := (firstChild prior h2).1
    have z12 : Free v10.val := (firstChild prior h2).2
    exact ⟨⟨d2, z12⟩, oneMore h2⟩)
  (fun v0 _v1 _v2 v3 v4 v5 v6 v7 v8 g1 _g2 entry before _prior => by
    have i3 : (@F.stat_switch_default_A_5_6 v4 (@F.out_ter_2 v0 v5) v3 v6 v8 v7).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,(@F.out_ter_2 v0 v5).val,v3.val,v6.val,v8.val,v7.val] := projected (k:="stat_switch_default_A_5") (xs:=[v4.val,(@F.out_ter_2 v0 v5).val,v3.val,v6.val,v8.val,v7.val]) r949 i3 before.2.2
    have z4 : FreeList [v0.val,v5.val] := @expose_out_ter_2 v0 v5 (first (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 v5).val,v3.val,v6.val,v8.val,v7.val] i3))) z3.2.1
    have z5 : Free (@F.res_overwrite_value_if_empty_2 v4 v5).val := @make_res_overwrite_value_if_empty_2 v4 v5 z3.1 z4.2.1
    have z6 : Free (@F.out_ter_2 v0 (@F.res_overwrite_value_if_empty_2 v4 v5)).val := @make_out_ter_2 v0 (@F.res_overwrite_value_if_empty_2 v4 v5) z4.1 z5
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_overwrite_value_if_empty_2 v4 v5) (first (inputs "out_ter" [v0.val,v5.val] (first (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 v5).val,v3.val,v6.val,v8.val,v7.val] i3))))) (@total_res_overwrite_value_if_empty_2 v4 v5 (first (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 v5).val,v3.val,v6.val,v8.val,v7.val] i3)) (first (inputs "abrupt_res" [v5.val] (positive g1)))).2).2, z6⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_B_1_4 v2 v3 v4 (@F.nil_0 .t_switchclause)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,(@F.nil_0 .t_switchclause).val] := projected (k:="stat_switch_default_B_1") (xs:=[v2.val,v3.val,v4.val,(@F.nil_0 .t_switchclause).val]) r950 i3 before.2.2
    have z4 : Free (@F.stat_switch_default_5_4 v2 v3 v4 (@F.nil_0 .t_switchclause)).val := assembled (k:="stat_switch_default_5") (xs:=[v2.val,v3.val,v4.val,(@F.nil_0 .t_switchclause).val]) r941 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_switch_default_5_4 v2 v3 v4 (F.nil_0)) v5) := ⟨⟨i1, i2, (@total_stat_switch_default_5_4 v2 v3 v4 (@F.nil_0 .t_switchclause) (first (inputs "stat_switch_default_B_1" [v2.val,v3.val,v4.val,(@F.nil_0 .t_switchclause).val] i3)) (first (rest (inputs "stat_switch_default_B_1" [v2.val,v3.val,v4.val,(@F.nil_0 .t_switchclause).val] i3))) (first (rest (rest (inputs "stat_switch_default_B_1" [v2.val,v3.val,v4.val,(@F.nil_0 .t_switchclause).val] i3)))) (@total_nil_0 .t_switchclause).2).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z7 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_B_1_4 v4 v5 v7 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8)).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] := projected (k:="stat_switch_default_B_1") (xs:=[v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val]) r950 i3 before.2.2
    have z4 : FreeList [(@F.switchclause_intro_2 v2 v6).val,v8.val] := @expose_sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8 rfl (first (rest (rest (rest (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] i3))))) z3.2.2.2.1
    have z5 : FreeList [v2.val,v6.val] := projected (k:="switchclause_intro") (xs:=[v2.val,v6.val]) r992 (first (inputs "::" [(@F.switchclause_intro_2 v2 v6).val,v8.val] (first (rest (rest (rest (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] i3))))))) z4.1
    have z6 : Free (@F.spec_expr_get_value_1 v2).val := assembled (k:="spec_expr_get_value") (xs:=[v2.val]) r724 ⟨z5.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_1 v2) v9) := ⟨⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (inputs "switchclause_intro" [v2.val,v6.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v6).val,v8.val] (first (rest (rest (rest (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] i3)))))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v9.val.ok = true := (firstChild prior h1).1
    have z9 : Free v9.val := (firstChild prior h1).2
    have z10 : Free (@F.stat_switch_default_B_2_6 v9 v4 v5 v6 v7 v8).val := assembled (k:="stat_switch_default_B_2") (xs:=[v9.val,v4.val,v5.val,v6.val,v7.val,v8.val]) r951 ⟨z9, z3.1, z3.2.1, z5.2.1, z3.2.2.1, z4.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_switch_default_B_2_6 v9 v4 v5 v6 v7 v8) v3) := ⟨⟨i1, i2, (@total_stat_switch_default_B_2_6 v9 v4 v5 v6 v7 v8 d1 (first (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] i3)) (first (rest (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] i3))) (first (rest (inputs "switchclause_intro" [v2.val,v6.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v6).val,v8.val] (first (rest (rest (rest (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] i3)))))))))) (first (rest (rest (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] i3)))) (first (rest (inputs "::" [(@F.switchclause_intro_2 v2 v6).val,v8.val] (first (rest (rest (rest (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] i3))))))))).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v3.val.ok = true := (later prior h2).1
    have z13 : Free v3.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_B_2_6 (@F.ret_2 .t_value v0 v5) v4 v6 v7 v9 v8).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] := projected (k:="stat_switch_default_B_2") (xs:=[(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val]) r951 i3 before.2.2
    have z4 : FreeList [v0.val,v5.val] := @expose_ret_2 .t_value v0 v5 (first (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3)) z3.1
    have z5 : Free (@F.strict_equality_test_2 v5 v4).val := bounded_bool (@F.strict_equality_test_2 v5 v4) (@total_strict_equality_test_2 v5 v4 (first (rest (inputs "ret" [v0.val,v5.val] (first (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3))))) (first (rest (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3)))).2
    have z6 : Free v3.val := moved g1 z5
    have z7 : Free (@F.stat_switch_default_B_3_6 v3 v4 v6 v7 v9 v8).val := assembled (k:="stat_switch_default_B_3") (xs:=[v3.val,v4.val,v6.val,v7.val,v9.val,v8.val]) r952 ⟨z6, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v2 (F.stat_switch_default_B_3_6 v3 v4 v6 v7 v9 v8) v10) := ⟨⟨(first (inputs "ret" [v0.val,v5.val] (first (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3)))), i2, (@total_stat_switch_default_B_3_6 v3 v4 v6 v7 v9 v8 (transfer g1 (@total_strict_equality_test_2 v5 v4 (first (rest (inputs "ret" [v0.val,v5.val] (first (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3))))) (first (rest (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3)))).2) (first (rest (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3))) (first (rest (rest (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3)))) (first (rest (rest (rest (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3)))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d2 : v10.val.ok = true := (firstChild prior h2).1
    have z10 : Free v10.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_B_3_6 (@F.false_0) v2 v3 v5 v6 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.false_0).val,v2.val,v3.val,v5.val,v6.val,v4.val] := projected (k:="stat_switch_default_B_3") (xs:=[(@F.false_0).val,v2.val,v3.val,v5.val,v6.val,v4.val]) r952 i3 before.2.2
    have z4 : Free (@F.stat_switch_default_B_1_4 v2 v3 v6 v4).val := assembled (k:="stat_switch_default_B_1") (xs:=[v2.val,v3.val,v6.val,v4.val]) r950 ⟨z3.2.1, z3.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_switch_default_B_1_4 v2 v3 v6 v4) v7) := ⟨⟨i1, i2, (@total_stat_switch_default_B_1_4 v2 v3 v6 v4 (first (rest (inputs "stat_switch_default_B_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v6.val,v4.val] i3))) (first (rest (rest (inputs "stat_switch_default_B_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v6.val,v4.val] i3)))) (first (rest (rest (rest (rest (inputs "stat_switch_default_B_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v6.val,v4.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_B_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v6.val,v4.val] i3)))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z7 : Free v7.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_B_3_6 (@F.true_0) v8 v3 v4 v6 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.true_0).val,v8.val,v3.val,v4.val,v6.val,v5.val] := projected (k:="stat_switch_default_B_3") (xs:=[(@F.true_0).val,v8.val,v3.val,v4.val,v6.val,v5.val]) r952 i3 before.2.2
    have z4 : Free (@F.stat_block_1 v4).val := assembled (k:="stat_block") (xs:=[v4.val]) r904 ⟨z3.2.2.2.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_block_1 v4) v2) := ⟨⟨i1, i2, (@total_stat_block_1 v4 (first (rest (rest (rest (inputs "stat_switch_default_B_3" [(@F.true_0).val,v8.val,v3.val,v4.val,v6.val,v5.val] i3)))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v2.val.ok = true := (firstChild prior h1).1
    have z7 : Free v2.val := (firstChild prior h1).2
    have z8 : Free (@F.stat_switch_default_B_4_3 v2 v6 v5).val := assembled (k:="stat_switch_default_B_4") (xs:=[v2.val,v6.val,v5.val]) r953 ⟨z7, z3.2.2.2.2.1, z3.2.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_switch_default_B_4_3 v2 v6 v5) v7) := ⟨⟨i1, i2, (@total_stat_switch_default_B_4_3 v2 v6 v5 d1 (first (rest (rest (rest (rest (inputs "stat_switch_default_B_3" [(@F.true_0).val,v8.val,v3.val,v4.val,v6.val,v5.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_B_3" [(@F.true_0).val,v8.val,v3.val,v4.val,v6.val,v5.val] i3)))))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z11 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_B_4_3 (@F.out_ter_2 v0 (@F.res_normal_1 v3)) v5 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val,v5.val,v4.val] := projected (k:="stat_switch_default_B_4") (xs:=[(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val,v5.val,v4.val]) r953 i3 before.2.2
    have z4 : FreeList [v0.val,(@F.res_normal_1 v3).val] := @expose_out_ter_2 v0 (@F.res_normal_1 v3) (first (inputs "stat_switch_default_B_4" [(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val,v5.val,v4.val] i3)) z3.1
    have z5 : FreeList [v3.val] := @expose_res_normal_1 v3 (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 v3).val] (first (inputs "stat_switch_default_B_4" [(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val,v5.val,v4.val] i3))))) z4.2.1
    have z6 : Free (@F.stat_switch_default_7_2 v3 v4).val := assembled (k:="stat_switch_default_7") (xs:=[v3.val,v4.val]) r943 ⟨z5.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.stat v0 v2 (F.stat_switch_default_7_2 v3 v4) v6) := ⟨⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 v3).val] (first (inputs "stat_switch_default_B_4" [(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val,v5.val,v4.val] i3)))), i2, (@total_stat_switch_default_7_2 v3 v4 (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 v3).val] (first (inputs "stat_switch_default_B_4" [(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val,v5.val,v4.val] i3))))))) (first (rest (rest (inputs "stat_switch_default_B_4" [(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val,v5.val,v4.val] i3))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z9 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_5_4 v5 v6 v4 v7).val.ok = true := entry.2.2
    have z3 : FreeList [v5.val,v6.val,v4.val,v7.val] := projected (k:="stat_switch_default_5") (xs:=[v5.val,v6.val,v4.val,v7.val]) r941 i3 before.2.2
    have z4 : Free (@F.stat_block_1 v4).val := assembled (k:="stat_block") (xs:=[v4.val]) r904 ⟨z3.2.2.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_block_1 v4) v3) := ⟨⟨i1, i2, (@total_stat_block_1 v4 (first (rest (rest (inputs "stat_switch_default_5" [v5.val,v6.val,v4.val,v7.val] i3))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z7 : Free v3.val := (firstChild prior h1).2
    have z8 : Free (@F.stat_switch_default_6_2 v3 v7).val := assembled (k:="stat_switch_default_6") (xs:=[v3.val,v7.val]) r942 ⟨z7, z3.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_switch_default_6_2 v3 v7) v2) := ⟨⟨i1, i2, (@total_stat_switch_default_6_2 v3 v7 d1 (first (rest (rest (rest (inputs "stat_switch_default_5" [v5.val,v6.val,v4.val,v7.val] i3)))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v2.val.ok = true := (later prior h2).1
    have z11 : Free v2.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_6_2 (@F.out_ter_2 v0 (@F.res_normal_1 v4)) v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v5.val] := projected (k:="stat_switch_default_6") (xs:=[(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v5.val]) r942 i3 before.2.2
    have z4 : FreeList [v0.val,(@F.res_normal_1 v4).val] := @expose_out_ter_2 v0 (@F.res_normal_1 v4) (first (inputs "stat_switch_default_6" [(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v5.val] i3)) z3.1
    have z5 : FreeList [v4.val] := @expose_res_normal_1 v4 (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 v4).val] (first (inputs "stat_switch_default_6" [(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v5.val] i3))))) z4.2.1
    have z6 : Free (@F.stat_switch_default_7_2 v4 v5).val := assembled (k:="stat_switch_default_7") (xs:=[v4.val,v5.val]) r943 ⟨z5.1, z3.2.1, trivial⟩
    have h1 : Ready (.stat v0 v2 (F.stat_switch_default_7_2 v4 v5) v3) := ⟨⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 v4).val] (first (inputs "stat_switch_default_6" [(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v5.val] i3)))), i2, (@total_stat_switch_default_7_2 v4 v5 (first (inputs "res_normal" [v4.val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 v4).val] (first (inputs "stat_switch_default_6" [(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v5.val] i3))))))) (first (rest (inputs "stat_switch_default_6" [(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v5.val] i3)))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z9 : Free v3.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 _v1 v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_switch_default_7_2 v2 (@F.nil_0 .t_switchclause)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.nil_0 .t_switchclause).val] := projected (k:="stat_switch_default_7") (xs:=[v2.val,(@F.nil_0 .t_switchclause).val]) r943 i3 before.2.2
    have z4 : Free (@F.res_normal_1 v2).val := @make_res_normal_1 v2 z3.1
    have z5 : Free (@F.out_ter_2 v0 (@F.res_normal_1 v2)).val := @make_out_ter_2 v0 (@F.res_normal_1 v2) before.1 z4
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 v2) i1 (@total_res_normal_1 v2 (first (inputs "stat_switch_default_7" [v2.val,(@F.nil_0 .t_switchclause).val] i3))).2).2, z5⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_7_2 v3 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6).val] := projected (k:="stat_switch_default_7") (xs:=[v3.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6).val]) r943 i3 before.2.2
    have z4 : FreeList [(@F.switchclause_intro_2 v7 v2).val,v6.val] := @expose_sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6 rfl (first (rest (inputs "stat_switch_default_7" [v3.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6).val] i3))) z3.2.1
    have z5 : FreeList [v7.val,v2.val] := projected (k:="switchclause_intro") (xs:=[v7.val,v2.val]) r992 (first (inputs "::" [(@F.switchclause_intro_2 v7 v2).val,v6.val] (first (rest (inputs "stat_switch_default_7" [v3.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6).val] i3))))) z4.1
    have z6 : Free (@F.stat_block_1 v2).val := assembled (k:="stat_block") (xs:=[v2.val]) r904 ⟨z5.2.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_block_1 v2) v5) := ⟨⟨i1, i2, (@total_stat_block_1 v2 (first (rest (inputs "switchclause_intro" [v7.val,v2.val] (first (inputs "::" [(@F.switchclause_intro_2 v7 v2).val,v6.val] (first (rest (inputs "stat_switch_default_7" [v3.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6).val] i3))))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z9 : Free v5.val := (firstChild prior h1).2
    have z10 : Free (@F.stat_switch_default_8_3 v3 v5 v6).val := assembled (k:="stat_switch_default_8") (xs:=[v3.val,v5.val,v6.val]) r944 ⟨z3.1, z9, z4.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_switch_default_8_3 v3 v5 v6) v4) := ⟨⟨i1, i2, (@total_stat_switch_default_8_3 v3 v5 v6 (first (inputs "stat_switch_default_7" [v3.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6).val] i3)) d1 (first (rest (inputs "::" [(@F.switchclause_intro_2 v7 v2).val,v6.val] (first (rest (inputs "stat_switch_default_7" [v3.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6).val] i3))))))).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z13 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_8_3 v3 (@F.out_ter_2 v0 (@F.res_normal_1 v4)) v6).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v6.val] := projected (k:="stat_switch_default_8") (xs:=[v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v6.val]) r944 i3 before.2.2
    have z4 : FreeList [v0.val,(@F.res_normal_1 v4).val] := @expose_out_ter_2 v0 (@F.res_normal_1 v4) (first (rest (inputs "stat_switch_default_8" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v6.val] i3))) z3.2.1
    have z5 : FreeList [v4.val] := @expose_res_normal_1 v4 (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 v4).val] (first (rest (inputs "stat_switch_default_8" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v6.val] i3)))))) z4.2.1
    have z6 : Free (choose (v4 ≠ (F.resvalue_empty_0)) v4 v3).val := eitherFree (v4 ≠ (F.resvalue_empty_0)) v4 v3 z5.1 z3.1
    have z7 : Free v5.val := moved g1 z6
    have z8 : Free (@F.stat_switch_default_7_2 v5 v6).val := assembled (k:="stat_switch_default_7") (xs:=[v5.val,v6.val]) r943 ⟨z7, z3.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v2 (F.stat_switch_default_7_2 v5 v6) v7) := ⟨⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 v4).val] (first (rest (inputs "stat_switch_default_8" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v6.val] i3))))), i2, (@total_stat_switch_default_7_2 v5 v6 (transfer g1 (alternatives (v4 ≠ (F.resvalue_empty_0)) v4 v3 (first (inputs "res_normal" [v4.val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 v4).val] (first (rest (inputs "stat_switch_default_8" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v6.val] i3)))))))) (first (inputs "stat_switch_default_8" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v6.val] i3)))) (first (rest (rest (inputs "stat_switch_default_8" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v6.val] i3))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z11 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z11⟩, oneMore h2⟩)
  (fun v0 _v1 _v2 v3 v4 v5 g1 _g2 entry before _prior => by
    have i3 : (@F.stat_switch_default_8_3 v5 (@F.out_ter_2 v0 v3) v4).val.ok = true := entry.2.2
    have z3 : FreeList [v5.val,(@F.out_ter_2 v0 v3).val,v4.val] := projected (k:="stat_switch_default_8") (xs:=[v5.val,(@F.out_ter_2 v0 v3).val,v4.val]) r944 i3 before.2.2
    have z4 : FreeList [v0.val,v3.val] := @expose_out_ter_2 v0 v3 (first (rest (inputs "stat_switch_default_8" [v5.val,(@F.out_ter_2 v0 v3).val,v4.val] i3))) z3.2.1
    have z5 : Free (@F.res_overwrite_value_if_empty_2 v5 v3).val := @make_res_overwrite_value_if_empty_2 v5 v3 z3.1 z4.2.1
    have z6 : Free (@F.out_ter_2 v0 (@F.res_overwrite_value_if_empty_2 v5 v3)).val := @make_out_ter_2 v0 (@F.res_overwrite_value_if_empty_2 v5 v3) z4.1 z5
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_overwrite_value_if_empty_2 v5 v3) (first (inputs "out_ter" [v0.val,v3.val] (first (rest (inputs "stat_switch_default_8" [v5.val,(@F.out_ter_2 v0 v3).val,v4.val] i3))))) (@total_res_overwrite_value_if_empty_2 v5 v3 (first (inputs "stat_switch_default_8" [v5.val,(@F.out_ter_2 v0 v3).val,v4.val] i3)) (first (inputs "abrupt_res" [v3.val] (positive g1)))).2).2, z6⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_label_2 v2 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="stat_label") (xs:=[v2.val,v3.val]) r934 i3 before.2.2
    have h1 : Ready (.stat v0 v1 v3 v4) := ⟨⟨i1, i2, (first (rest (inputs "stat_label" [v2.val,v3.val] i3)))⟩, ⟨before.1, before.2.1, z3.2.1⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z6 : Free v4.val := (firstChild prior h1).2
    have z7 : Free (@F.label_string_1 v2).val := assembled (k:="label_string") (xs:=[v2.val]) r303 ⟨z3.1, trivial⟩
    have z8 : Free (@F.stat_label_1_2 (@F.label_string_1 v2) v4).val := assembled (k:="stat_label_1") (xs:=[(@F.label_string_1 v2).val,v4.val]) r935 ⟨z7, z6, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_label_1_2 (F.label_string_1 v2) v4) v5) := ⟨⟨i1, i2, (@total_stat_label_1_2 (@F.label_string_1 v2) v4 (@total_label_string_1 v2 (first (inputs "stat_label" [v2.val,v3.val] i3))).2 d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z11 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 _v3 v4 _g1 entry before _prior => by
    have i3 : (@F.stat_label_1_2 v2 (@F.out_ter_2 v1 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.out_ter_2 v1 v4).val] := projected (k:="stat_label_1") (xs:=[v2.val,(@F.out_ter_2 v1 v4).val]) r935 i3 before.2.2
    exact ⟨⟨(first (rest (inputs "stat_label_1" [v2.val,(@F.out_ter_2 v1 v4).val] i3))), z3.2.1⟩, noMore⟩)
  (fun _v0 v1 _v2 v3 v4 v5 g1 entry before _prior => by
    have i3 : (@F.stat_label_1_2 v5 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [v5.val,(@F.out_ter_2 v1 v3).val] := projected (k:="stat_label_1") (xs:=[v5.val,(@F.out_ter_2 v1 v3).val]) r935 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_out_ter_2 v1 v3 (first (rest (inputs "stat_label_1" [v5.val,(@F.out_ter_2 v1 v3).val] i3))) z3.2.1
    have z5 : Free (@F.res_intro_3 (@F.restype_break_0) v4 v5).val := moved g1.symm z4.2.1
    have z6 : FreeList [(@F.restype_break_0).val,v4.val,v5.val] := @expose_res_intro_3 (@F.restype_break_0) v4 v5 (transfer g1.symm (first (rest (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_label_1" [v5.val,(@F.out_ter_2 v1 v3).val] i3))))))) z5
    have z7 : Free (@F.res_normal_1 v4).val := @make_res_normal_1 v4 z6.2.1
    have z8 : Free (@F.out_ter_2 v1 (@F.res_normal_1 v4)).val := @make_out_ter_2 v1 (@F.res_normal_1 v4) z4.1 z7
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 v4) (first (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_label_1" [v5.val,(@F.out_ter_2 v1 v3).val] i3))))) (@total_res_normal_1 v4 (first (rest (inputs "res_intro" [(@F.restype_break_0).val,v4.val,v5.val] (transfer g1.symm (first (rest (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_label_1" [v5.val,(@F.out_ter_2 v1 v3).val] i3))))))))))).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_throw_1 v2)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val] := projected (k:="stat_throw") (xs:=[v2.val]) r960 i3 before.2.2
    have z4 : Free (@F.spec_expr_get_value_1 v2).val := assembled (k:="spec_expr_get_value") (xs:=[v2.val]) r724 ⟨z3.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (inputs "stat_throw" [v2.val] i3))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    have z8 : Free (@F.stat_throw_1_1 v4).val := assembled (k:="stat_throw_1") (xs:=[v4.val]) r961 ⟨z7, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_throw_1_1 v4) v3) := ⟨⟨i1, i2, (@total_stat_throw_1_1 v4 d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v3.val.ok = true := (later prior h2).1
    have z11 : Free v3.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.stat_throw_1_1 (@F.ret_2 .t_value v1 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.ret_2 .t_value v1 v3).val] := projected (k:="stat_throw_1") (xs:=[(@F.ret_2 .t_value v1 v3).val]) r961 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_ret_2 .t_value v1 v3 (first (inputs "stat_throw_1" [(@F.ret_2 .t_value v1 v3).val] i3)) z3.1
    have z5 : Free (@F.resvalue_value_1 v3).val := @make_resvalue_value_1 v3 z4.2.1
    have z6 : Free (@F.res_throw_1 (@F.resvalue_value_1 v3)).val := @make_res_throw_1 (@F.resvalue_value_1 v3) z5
    have z7 : Free (@F.out_ter_2 v1 (@F.res_throw_1 (@F.resvalue_value_1 v3))).val := @make_out_ter_2 v1 (@F.res_throw_1 (@F.resvalue_value_1 v3)) z4.1 z6
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_throw_1 (@F.resvalue_value_1 v3)) (first (inputs "ret" [v1.val,v3.val] (first (inputs "stat_throw_1" [(@F.ret_2 .t_value v1 v3).val] i3)))) (@total_res_throw_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "stat_throw_1" [(@F.ret_2 .t_value v1 v3).val] i3)))))).2).2).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_try_3 v2 v3 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val] := projected (k:="stat_try") (xs:=[v2.val,v3.val,v4.val]) r962 i3 before.2.2
    have h1 : Ready (.stat v0 v1 v2 v6) := ⟨⟨i1, i2, (first (inputs "stat_try" [v2.val,v3.val,v4.val] i3))⟩, ⟨before.1, before.2.1, z3.1⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z6 : Free v6.val := (firstChild prior h1).2
    have z7 : Free (@F.stat_try_1_3 v6 v3 v4).val := assembled (k:="stat_try_1") (xs:=[v6.val,v3.val,v4.val]) r963 ⟨z6, z3.2.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_try_1_3 v6 v3 v4) v5) := ⟨⟨i1, i2, (@total_stat_try_1_3 v6 v3 v4 d1 (first (rest (inputs "stat_try" [v2.val,v3.val,v4.val] i3))) (first (rest (rest (inputs "stat_try" [v2.val,v3.val,v4.val] i3))))).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z10 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z10⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_try_1_3 (@F.out_ter_2 v1 v3) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 v3).val,v4.val,v5.val] := projected (k:="stat_try_1") (xs:=[(@F.out_ter_2 v1 v3).val,v4.val,v5.val]) r963 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_out_ter_2 v1 v3 (first (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val] i3)) z3.1
    have z5 : Free (@F.stat_try_4_2 v3 v5).val := assembled (k:="stat_try_4") (xs:=[v3.val,v5.val]) r966 ⟨z4.2.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.stat v1 v2 (F.stat_try_4_2 v3 v5) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val] i3)))), i2, (@total_stat_try_4_2 v3 v5 (first (rest (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val] i3))))) (first (rest (rest (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val] i3))))).2⟩, ⟨z4.1, before.2.1, z5⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z8 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  step

theorem transferFamily05 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family05 cfg g xs) : Transfer g xs :=
  Execution.Family05.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_try_1_3 (@F.out_ter_2 v1 v3) (@F.None_0 (.pair .t_string .t_stat)) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 v3).val,(@F.None_0 (.pair .t_string .t_stat)).val,v4.val] := projected (k:="stat_try_1") (xs:=[(@F.out_ter_2 v1 v3).val,(@F.None_0 (.pair .t_string .t_stat)).val,v4.val]) r963 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_out_ter_2 v1 v3 (first (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,(@F.None_0 (.pair .t_string .t_stat)).val,v4.val] i3)) z3.1
    have z7 : Free (@F.stat_try_4_2 v3 v4).val := assembled (k:="stat_try_4") (xs:=[v3.val,v4.val]) r966 ⟨z4.2.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.stat v1 v2 (F.stat_try_4_2 v3 v4) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,(@F.None_0 (.pair .t_string .t_stat)).val,v4.val] i3)))), i2, (@total_stat_try_4_2 v3 v4 (first (rest (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,(@F.None_0 (.pair .t_string .t_stat)).val,v4.val] i3))))) (first (rest (rest (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,(@F.None_0 (.pair .t_string .t_stat)).val,v4.val] i3))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z10 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 g1 g2 g3 g4 g5 entry before prior => by
    have i2 : v4.val.ok = true := entry.2.1
    have i3 : (@F.stat_try_1_3 (@F.out_ter_2 v2 v10) (@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)) v12).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] := projected (k:="stat_try_1") (xs:=[(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val]) r963 i3 before.2.2
    have z4 : FreeList [v2.val,v10.val] := @expose_out_ter_2 v2 v10 (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)) z3.1
    have z5 : FreeList [(@F.sym42 .t_string .t_stat v9 v11).val] := projected (k:="Some") (xs:=[(@F.sym42 .t_string .t_stat v9 v11).val]) r70 (first (rest (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3))) z3.2.1
    have z6 : FreeList [v9.val,v11.val] := projected (k:=",") (xs:=[v9.val,v11.val]) r42 (first (inputs "Some" [(@F.sym42 .t_string .t_stat v9 v11).val] (first (rest (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3))))) z5.1
    have z9 : Free (@F.execution_ctx_lexical_env_1 v4).val := @make_execution_ctx_lexical_env_1 v4 before.2.1
    have z10 : Free v5.val := moved g2 z9
    have z11 : Free (@F.lexical_env_alloc_decl_2 v2 v5).val := @make_lexical_env_alloc_decl_2 v2 v5 z4.1 z10
    have z12 : Free (@F.sym42 (.seq .t_env_loc) .t_state v6 v3).val := moved g3 z11
    have z13 : FreeList [v6.val,v3.val] := projected (k:=",") (xs:=[v6.val,v3.val]) r42 (transfer g3 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v2 (Stored.stateFits v2 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3))))); exact (@total_lexical_env_alloc_decl_2 v2 v5 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))) (transfer g2 (by exact (@total_execution_ctx_lexical_env_1 v4 i2 (by rw [widthContext v4 (Stored.contextFits v4 i2)]; decide)).2)) (by rw [widthState v2 (Stored.stateFits v2 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))))]; decide) w_0_0 w_0_1).2)) z12
    have z14 : Free (@F.sym47 .t_env_loc v8 v7).val := moved g4.symm z13.1
    have z15 : FreeList [v8.val,v7.val] := @expose_sym47 .t_env_loc v8 v7 rfl (transfer g4.symm (first (inputs "," [v6.val,v3.val] (transfer g3 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v2 (Stored.stateFits v2 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3))))); exact (@total_lexical_env_alloc_decl_2 v2 v5 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))) (transfer g2 (by exact (@total_execution_ctx_lexical_env_1 v4 i2 (by rw [widthContext v4 (Stored.contextFits v4 i2)]; decide)).2)) (by rw [widthState v2 (Stored.stateFits v2 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))))]; decide) w_0_0 w_0_1).2))))) z14
    have z16 : Free (@F.res_value_1 v10).val := @make_res_value_1 v10 z4.2.1
    have z17 : Free (@F.resvalue_value_1 v0).val := moved g5.symm z16
    have z18 : FreeList [v0.val] := @expose_resvalue_value_1 v0 (transfer g5.symm (by exact (@total_res_value_1 v10 (first (inputs "res_type" [v10.val] (transfer g1 (@total_restype_throw_0).2))) (by rw [widthRes v10 (Stored.resFits v10 (first (inputs "res_type" [v10.val] (transfer g1 (@total_restype_throw_0).2))))]; decide)).2)) z17
    have z19 : Free (@F.None_0 .t_bool).val := assembled (k:="None") (xs:=[]) r69 trivial
    have z20 : Free (@F.throw_irrelevant_0).val := bounded_bool (@F.throw_irrelevant_0) (@total_throw_irrelevant_0).2
    have z21 : Free (@F.spec_env_record_create_set_mutable_binding_5 v8 v9 (@F.None_0 .t_bool) v0 (@F.throw_irrelevant_0)).val := assembled (k:="spec_env_record_create_set_mutable_binding") (xs:=[v8.val,v9.val,(@F.None_0 .t_bool).val,v0.val,(@F.throw_irrelevant_0).val]) r699 ⟨z15.1, z6.1, z19, z18.1, z20, trivial⟩
    have h6 : Ready (.expr v3 v4 (F.spec_env_record_create_set_mutable_binding_5 v8 v9 (F.None_0) v0 (F.throw_irrelevant_0)) v13) := ⟨⟨(first (rest (inputs "," [v6.val,v3.val] (transfer g3 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v2 (Stored.stateFits v2 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3))))); exact (@total_lexical_env_alloc_decl_2 v2 v5 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))) (transfer g2 (by exact (@total_execution_ctx_lexical_env_1 v4 i2 (by rw [widthContext v4 (Stored.contextFits v4 i2)]; decide)).2)) (by rw [widthState v2 (Stored.stateFits v2 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))))]; decide) w_0_0 w_0_1).2))))), i2, (@total_spec_env_record_create_set_mutable_binding_5 v8 v9 (@F.None_0 .t_bool) v0 (@F.throw_irrelevant_0) (Witness.total v8 rfl) (first (inputs "," [v9.val,v11.val] (first (inputs "Some" [(@F.sym42 .t_string .t_stat v9 v11).val] (first (rest (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3))))))) (@total_None_0 .t_bool).2 (first (inputs "resvalue_value" [v0.val] (transfer g5.symm (by exact (@total_res_value_1 v10 (first (inputs "res_type" [v10.val] (transfer g1 (@total_restype_throw_0).2))) (by rw [widthRes v10 (Stored.resFits v10 (first (inputs "res_type" [v10.val] (transfer g1 (@total_restype_throw_0).2))))]; decide)).2)))) (@total_throw_irrelevant_0).2).2⟩, ⟨z13.2.1, before.2.1, z21⟩⟩
    have d6 : v13.val.ok = true := (firstChild prior h6).1
    have z24 : Free v13.val := (firstChild prior h6).2
    have z25 : Free (@F.stat_try_2_4 v13 v6 v11 v12).val := assembled (k:="stat_try_2") (xs:=[v13.val,v6.val,v11.val,v12.val]) r964 ⟨z24, z13.1, z6.2.1, z3.2.2.1, trivial⟩
    have h7 : Ready (.stat v3 v4 (F.stat_try_2_4 v13 v6 v11 v12) v14) := ⟨⟨(first (rest (inputs "," [v6.val,v3.val] (transfer g3 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v2 (Stored.stateFits v2 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3))))); exact (@total_lexical_env_alloc_decl_2 v2 v5 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))) (transfer g2 (by exact (@total_execution_ctx_lexical_env_1 v4 i2 (by rw [widthContext v4 (Stored.contextFits v4 i2)]; decide)).2)) (by rw [widthState v2 (Stored.stateFits v2 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))))]; decide) w_0_0 w_0_1).2))))), i2, (@total_stat_try_2_4 v13 v6 v11 v12 d6 (first (inputs "," [v6.val,v3.val] (transfer g3 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v2 (Stored.stateFits v2 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3))))); exact (@total_lexical_env_alloc_decl_2 v2 v5 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))) (transfer g2 (by exact (@total_execution_ctx_lexical_env_1 v4 i2 (by rw [widthContext v4 (Stored.contextFits v4 i2)]; decide)).2)) (by rw [widthState v2 (Stored.stateFits v2 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))))]; decide) w_0_0 w_0_1).2)))) (first (rest (inputs "," [v9.val,v11.val] (first (inputs "Some" [(@F.sym42 .t_string .t_stat v9 v11).val] (first (rest (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))))))) (first (rest (rest (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3))))).2⟩, ⟨z13.2.1, before.2.1, z25⟩⟩
    have d7 : v14.val.ok = true := (later prior h7).1
    have z28 : Free v14.val := (later prior h7).2
    exact ⟨⟨d7, z28⟩, twoMore h6 h7⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v0.val.ok = true := entry.2.1
    have i3 : (@F.stat_try_2_4 (@F.out_void_1 v2) v3 v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_void_1 v2).val,v3.val,v4.val,v5.val] := projected (k:="stat_try_2") (xs:=[(@F.out_void_1 v2).val,v3.val,v4.val,v5.val]) r964 i3 before.2.2
    have z4 : FreeList [v2.val] := @expose_out_void_1 v2 (first (inputs "stat_try_2" [(@F.out_void_1 v2).val,v3.val,v4.val,v5.val] i3)) z3.1
    have z5 : Free (@F.execution_ctx_with_lex_2 v0 v3).val := @make_execution_ctx_with_lex_2 v0 v3 before.2.1 z3.2.1
    have h1 : Ready (.stat v2 (F.execution_ctx_with_lex_2 v0 v3) v4 v7) := ⟨⟨(first (inputs "out_void" [v2.val] (first (inputs "stat_try_2" [(@F.out_void_1 v2).val,v3.val,v4.val,v5.val] i3)))), (@total_execution_ctx_with_lex_2 v0 v3 i2 (first (rest (inputs "stat_try_2" [(@F.out_void_1 v2).val,v3.val,v4.val,v5.val] i3)))).2, (first (rest (rest (inputs "stat_try_2" [(@F.out_void_1 v2).val,v3.val,v4.val,v5.val] i3))))⟩, ⟨z4.1, z5, z3.2.2.1⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z8 : Free v7.val := (firstChild prior h1).2
    have z9 : Free (@F.stat_try_3_2 v7 v5).val := assembled (k:="stat_try_3") (xs:=[v7.val,v5.val]) r965 ⟨z8, z3.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v2 v0 (F.stat_try_3_2 v7 v5) v6) := ⟨⟨(first (inputs "out_void" [v2.val] (first (inputs "stat_try_2" [(@F.out_void_1 v2).val,v3.val,v4.val,v5.val] i3)))), i2, (@total_stat_try_3_2 v7 v5 d1 (first (rest (rest (rest (inputs "stat_try_2" [(@F.out_void_1 v2).val,v3.val,v4.val,v5.val] i3)))))).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z12 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_try_3_2 (@F.out_ter_2 v1 v3) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 v3).val,v4.val] := projected (k:="stat_try_3") (xs:=[(@F.out_ter_2 v1 v3).val,v4.val]) r965 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_out_ter_2 v1 v3 (first (inputs "stat_try_3" [(@F.out_ter_2 v1 v3).val,v4.val] i3)) z3.1
    have z5 : Free (@F.stat_try_4_2 v3 v4).val := assembled (k:="stat_try_4") (xs:=[v3.val,v4.val]) r966 ⟨z4.2.1, z3.2.1, trivial⟩
    have h1 : Ready (.stat v1 v2 (F.stat_try_4_2 v3 v4) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_try_3" [(@F.out_ter_2 v1 v3).val,v4.val] i3)))), i2, (@total_stat_try_4_2 v3 v4 (first (rest (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_try_3" [(@F.out_ter_2 v1 v3).val,v4.val] i3))))) (first (rest (inputs "stat_try_3" [(@F.out_ter_2 v1 v3).val,v4.val] i3)))).2⟩, ⟨z4.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 _v1 v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_try_4_2 v2 (@F.None_0 .t_stat)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.None_0 .t_stat).val] := projected (k:="stat_try_4") (xs:=[v2.val,(@F.None_0 .t_stat).val]) r966 i3 before.2.2
    have z4 : Free (@F.out_ter_2 v0 v2).val := @make_out_ter_2 v0 v2 before.1 z3.1
    exact ⟨⟨(@total_out_ter_2 v0 v2 i1 (first (inputs "stat_try_4" [v2.val,(@F.None_0 .t_stat).val] i3))).2, z4⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_try_4_2 v2 (@F.Some_1 .t_stat v3)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.Some_1 .t_stat v3).val] := projected (k:="stat_try_4") (xs:=[v2.val,(@F.Some_1 .t_stat v3).val]) r966 i3 before.2.2
    have z4 : FreeList [v3.val] := projected (k:="Some") (xs:=[v3.val]) r70 (first (rest (inputs "stat_try_4" [v2.val,(@F.Some_1 .t_stat v3).val] i3))) z3.2.1
    have h1 : Ready (.stat v0 v1 v3 v5) := ⟨⟨i1, i2, (first (inputs "Some" [v3.val] (first (rest (inputs "stat_try_4" [v2.val,(@F.Some_1 .t_stat v3).val] i3)))))⟩, ⟨before.1, before.2.1, z4.1⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z7 : Free v5.val := (firstChild prior h1).2
    have z8 : Free (@F.stat_try_5_2 v2 v5).val := assembled (k:="stat_try_5") (xs:=[v2.val,v5.val]) r967 ⟨z3.1, z7, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_try_5_2 v2 v5) v4) := ⟨⟨i1, i2, (@total_stat_try_5_2 v2 v5 (first (inputs "stat_try_4" [v2.val,(@F.Some_1 .t_stat v3).val] i3)) d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z11 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 entry before _prior => by
    have i3 : (@F.stat_try_5_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 v4))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val] := projected (k:="stat_try_5") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val]) r967 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 v4).val] := @expose_out_ter_2 v1 (@F.res_normal_1 v4) (first (rest (inputs "stat_try_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val] i3))) z3.2.1
    have z6 : Free (@F.out_ter_2 v1 v3).val := @make_out_ter_2 v1 v3 z4.1 z3.1
    exact ⟨⟨(@total_out_ter_2 v1 v3 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (rest (inputs "stat_try_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val] i3))))) (first (inputs "stat_try_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val] i3))).2, z6⟩, noMore⟩)
  (fun v0 _v1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z3 : Free (@F.res_empty_0).val := @make_res_empty_0
    have z4 : Free (@F.out_ter_2 v0 (@F.res_empty_0)).val := @make_out_ter_2 v0 (@F.res_empty_0) before.1 z3
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_empty_0) i1 (@total_res_empty_0).2).2, z4⟩, noMore⟩)
  (fun _v0 _v1 v2 v3 g1 g2 _g3 _entry before _prior => by
    have z3 : Free (@F.out_of_ext_expr_1 v2).val := @make_out_of_ext_expr_1 v2 before.2.2
    have z4 : Free (@F.Some_1 .t_out v3).val := moved g1.symm z3
    have z5 : FreeList [v3.val] := projected (k:="Some") (xs:=[v3.val]) r70 (@total_Some_1 .t_out v3 (first (inputs "abort" [v3.val] (positive g2)))).2 z4
    exact ⟨⟨(first (inputs "abort" [v3.val] (positive g2))), z5.1⟩, noMore⟩)
  (fun v0 v1 v2 g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z3 : Free (@F.execution_ctx_this_binding_1 v1).val := @make_execution_ctx_this_binding_1 v1 before.2.1
    have z4 : Free v2.val := moved g1 z3
    have z5 : Free (@F.resvalue_value_1 v2).val := @make_resvalue_value_1 v2 z4
    have z6 : Free (@F.res_normal_1 (@F.resvalue_value_1 v2)).val := @make_res_normal_1 (@F.resvalue_value_1 v2) z5
    have z7 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v2))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v2)) before.1 z6
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v2)) i1 (@total_res_normal_1 (@F.resvalue_value_1 v2) (@total_resvalue_value_1 v2 (transfer g1 (by exact (@total_execution_ctx_this_binding_1 v1 i2 (by rw [widthContext v1 (Stored.contextFits v1 i2)]; decide)).2))).2).2).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_identifier_1 v2)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val] := projected (k:="expr_identifier") (xs:=[v2.val]) r249 i3 before.2.2
    have z4 : Free (@F.spec_identifier_resolution_2 v1 v2).val := @make_spec_identifier_resolution_2 v1 v2 before.2.1 z3.1
    have h1 : Ready (.spec v0 v1 (F.spec_identifier_resolution_2 v1 v2) v3) := ⟨⟨i1, i2, (by exact (@total_spec_identifier_resolution_2 v1 v2 i2 (first (inputs "expr_identifier" [v2.val] i3)) (by rw [widthContext v1 (Stored.contextFits v1 i2)]; decide)).2)⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z7 : Free v3.val := (firstChild prior h1).2
    have z8 : Free (@F.expr_identifier_1_1 v3).val := assembled (k:="expr_identifier_1") (xs:=[v3.val]) r250 ⟨z7, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.expr_identifier_1_1 v3) v4) := ⟨⟨i1, i2, (@total_expr_identifier_1_1 v3 d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z11 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.expr_identifier_1_1 (@F.ret_2 .t_ref v1 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.ret_2 .t_ref v1 v3).val] := projected (k:="expr_identifier_1") (xs:=[(@F.ret_2 .t_ref v1 v3).val]) r250 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_ret_2 .t_ref v1 v3 (first (inputs "expr_identifier_1" [(@F.ret_2 .t_ref v1 v3).val] i3)) z3.1
    have z5 : Free (@F.resvalue_ref_1 v3).val := @make_resvalue_ref_1 v3 z4.2.1
    have z6 : Free (@F.res_normal_1 (@F.resvalue_ref_1 v3)).val := @make_res_normal_1 (@F.resvalue_ref_1 v3) z5
    have z7 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)) z4.1 z6
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)) (first (inputs "ret" [v1.val,v3.val] (first (inputs "expr_identifier_1" [(@F.ret_2 .t_ref v1 v3).val] i3)))) (@total_res_normal_1 (@F.resvalue_ref_1 v3) (@total_resvalue_ref_1 v3 (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "expr_identifier_1" [(@F.ret_2 .t_ref v1 v3).val] i3)))))).2).2).2, z7⟩, noMore⟩)
  (fun v0 _v1 v2 v3 g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (show E .t_ext_expr from (@F.expr_literal_1 v2)).val.ok = true := entry.2.2
    have z4 : Free (@F.convert_literal_to_prim_1 v2).val := bounded_prim (@F.convert_literal_to_prim_1 v2) (Stored.readLiteral v2 (first (inputs "expr_literal" [v2.val] i3))).2
    have z5 : Free (@F.value_prim_1 (@F.convert_literal_to_prim_1 v2)).val := @make_value_prim_1 (@F.convert_literal_to_prim_1 v2) z4
    have z6 : Free v3.val := moved g1 z5
    have z7 : Free (@F.resvalue_value_1 v3).val := @make_resvalue_value_1 v3 z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 v3)).val := @make_res_normal_1 (@F.resvalue_value_1 v3) z7
    have z9 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) before.1 z8
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) i1 (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (transfer g1 (@total_value_prim_1 (@F.convert_literal_to_prim_1 v2) (Stored.readLiteral v2 (first (inputs "expr_literal" [v2.val] i3))).2).2)).2).2).2, z9⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_array_1 v2)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val] := projected (k:="expr_array") (xs:=[v2.val]) r199 i3 before.2.2
    have z4 : Free (@F.prealloc_array_0).val := bounded_prealloc (@F.prealloc_array_0) (@total_prealloc_array_0).2
    have z5 : Free (@F.nil_0 .t_value).val := @make_nil_0 .t_value
    have z6 : Free (@F.spec_construct_prealloc_2 (@F.prealloc_array_0) (@F.nil_0 .t_value)).val := assembled (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_array_0).val,(@F.nil_0 .t_value).val]) r666 ⟨z4, z5, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_array_0) (F.nil_0)) v3) := ⟨⟨i1, i2, (@total_spec_construct_prealloc_2 (@F.prealloc_array_0) (@F.nil_0 .t_value) (@total_prealloc_array_0).2 (@total_nil_0 .t_value).2).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z9 : Free v3.val := (firstChild prior h1).2
    have z10 : Free (@F.expr_array_0_2 v3 v2).val := assembled (k:="expr_array_0") (xs:=[v3.val,v2.val]) r200 ⟨z9, z3.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.expr_array_0_2 v3 v2) v4) := ⟨⟨i1, i2, (@total_expr_array_0_2 v3 v2 d1 (first (inputs "expr_array" [v2.val] i3))).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z13 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_0_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] := projected (k:="expr_array_0") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val]) r200 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "expr_array_0" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)) z3.1
    have z7 : Free v3.val := bounded_object_loc v3 (Witness.total v3 rfl)
    have z8 : Free (@F.expr_array_1_2 v3 v4).val := assembled (k:="expr_array_1") (xs:=[v3.val,v4.val]) r201 ⟨z7, z3.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.expr_array_1_2 v3 v4) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "expr_array_0" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))), i2, (@total_expr_array_1_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "expr_array_0" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z11 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _g2 g3 g4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_1_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="expr_array_1") (xs:=[v2.val,v3.val]) r201 i3 before.2.2
    have z4 : Free (@F.LibList_append_2 (.opt .t_expr) v5 v6).val := moved g1.symm z3.2.1
    have z5 : FreeList [v5.val,v6.val] := @expose_LibList_append_2 (.opt .t_expr) v5 v6 rfl (transfer g1.symm (first (rest (inputs "expr_array_1" [v2.val,v3.val] i3)))) z4
    have z6 : Free (@F.length_1 (.opt .t_expr) v6).val := bounded_int (@F.length_1 (.opt .t_expr) v6) (SiteModel.Rep.clean (widthRep v6 (first (rest (inputs "Forall" [(@F.eqSection_1 (.opt .t_expr) (@F.None_0 .t_expr)).val,v6.val] (positive g3))))))
    have z7 : Free v7.val := moved g4 z6
    have z8 : Free (@F.expr_array_2_3 v2 v5 v7).val := assembled (k:="expr_array_2") (xs:=[v2.val,v5.val,v7.val]) r202 ⟨z3.1, z5.1, z7, trivial⟩
    have h5 : Ready (.expr v0 v1 (F.expr_array_2_3 v2 v5 v7) v4) := ⟨⟨i1, i2, (@total_expr_array_2_3 v2 v5 v7 (Witness.total v2 rfl) (first (inputs "LibList.append" [v5.val,v6.val] (transfer g1.symm (first (rest (inputs "expr_array_1" [v2.val,v3.val] i3)))))) (transfer g4 (SiteModel.Rep.clean (widthRep v6 (first (rest (inputs "Forall" [(@F.eqSection_1 (.opt .t_expr) (@F.None_0 .t_expr)).val,v6.val] (positive g3)))))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d5 : v4.val.ok = true := (firstChild prior h5).1
    have z11 : Free v4.val := (firstChild prior h5).2
    exact ⟨⟨d5, z11⟩, oneMore h5⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_2_3 v2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val] := projected (k:="expr_array_2") (xs:=[v2.val,v3.val,v4.val]) r202 i3 before.2.2
    have z4 : Free (@F.sym44).val := bounded_int (@F.sym44) (@total_sym44).2
    have z5 : Free (@F.expr_array_3_3 v2 v3 (@F.sym44)).val := assembled (k:="expr_array_3") (xs:=[v2.val,v3.val,(@F.sym44).val]) r203 ⟨z3.1, z3.2.1, z4, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.expr_array_3_3 v2 v3 (F.sym44)) v5) := ⟨⟨i1, i2, (@total_expr_array_3_3 v2 v3 (@F.sym44) (Witness.total v2 rfl) (first (rest (inputs "expr_array_2" [v2.val,v3.val,v4.val] i3))) (@total_sym44).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    have z9 : Free (@F.expr_array_add_length_3 v2 v4 v5).val := assembled (k:="expr_array_add_length") (xs:=[v2.val,v4.val,v5.val]) r209 ⟨z3.1, z3.2.2.1, z8, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.expr_array_add_length_3 v2 v4 v5) v6) := ⟨⟨i1, i2, (@total_expr_array_add_length_3 v2 v4 v5 (Witness.total v2 rfl) (first (rest (rest (inputs "expr_array_2" [v2.val,v3.val,v4.val] i3)))) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z12 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.expr_array_3_3 v2 (@F.nil_0 (.opt .t_expr)) v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.nil_0 (.opt .t_expr)).val,v3.val] := projected (k:="expr_array_3") (xs:=[v2.val,(@F.nil_0 (.opt .t_expr)).val,v3.val]) r203 i3 before.2.2
    have z4 : Free (@F.value_object_1 v2).val := @make_value_object_1 v2 z3.1
    have z5 : Free (@F.resvalue_value_1 (@F.value_object_1 v2)).val := @make_resvalue_value_1 (@F.value_object_1 v2) z4
    have z6 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) z5
    have z7 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) before.1 z6
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) (@total_resvalue_value_1 (@F.value_object_1 v2) (@total_value_object_1 v2 (Witness.total v2 rfl)).2).2).2).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 _g2 g3 g4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_3_3 v2 (@F.sym47 (.opt .t_expr) (@F.None_0 .t_expr) v3) v8).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.sym47 (.opt .t_expr) (@F.None_0 .t_expr) v3).val,v8.val] := projected (k:="expr_array_3") (xs:=[v2.val,(@F.sym47 (.opt .t_expr) (@F.None_0 .t_expr) v3).val,v8.val]) r203 i3 before.2.2
    have z5 : Free (@F.LibList_append_2 (.opt .t_expr) v5 v6).val := moved g1.symm z3.2.1
    have z6 : FreeList [v5.val,v6.val] := @expose_LibList_append_2 (.opt .t_expr) v5 v6 rfl (transfer g1.symm (first (rest (inputs "expr_array_3" [v2.val,(@F.sym47 (.opt .t_expr) (@F.None_0 .t_expr) v3).val,v8.val] i3)))) z5
    have z7 : Free (@F.length_1 (.opt .t_expr) v5).val := bounded_int (@F.length_1 (.opt .t_expr) v5) (SiteModel.Rep.clean (widthRep v5 (first (rest (inputs "Forall" [(@F.eqSection_1 (.opt .t_expr) (@F.None_0 .t_expr)).val,v5.val] (positive g3))))))
    have z8 : Free v7.val := moved g4 z7
    have z9 : Free (@F.expr_array_3_3 v2 v6 v7).val := assembled (k:="expr_array_3") (xs:=[v2.val,v6.val,v7.val]) r203 ⟨z3.1, z6.2.1, z8, trivial⟩
    have h5 : Ready (.expr v0 v1 (F.expr_array_3_3 v2 v6 v7) v4) := ⟨⟨i1, i2, (@total_expr_array_3_3 v2 v6 v7 (Witness.total v2 rfl) (first (rest (inputs "LibList.append" [v5.val,v6.val] (transfer g1.symm (first (rest (inputs "expr_array_3" [v2.val,(@F.sym47 (.opt .t_expr) (@F.None_0 .t_expr) v3).val,v8.val] i3))))))) (transfer g4 (SiteModel.Rep.clean (widthRep v5 (first (rest (inputs "Forall" [(@F.eqSection_1 (.opt .t_expr) (@F.None_0 .t_expr)).val,v5.val] (positive g3)))))))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d5 : v4.val.ok = true := (firstChild prior h5).1
    have z12 : Free v4.val := (firstChild prior h5).2
    exact ⟨⟨d5, z12⟩, oneMore h5⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_3_3 v2 (@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5) v7).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5).val,v7.val] := projected (k:="expr_array_3") (xs:=[v2.val,(@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5).val,v7.val]) r203 i3 before.2.2
    have z4 : FreeList [(@F.Some_1 .t_expr v6).val,v5.val] := @expose_sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5 rfl (first (rest (inputs "expr_array_3" [v2.val,(@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5).val,v7.val] i3))) z3.2.1
    have z5 : FreeList [v6.val] := projected (k:="Some") (xs:=[v6.val]) r70 (first (inputs "::" [(@F.Some_1 .t_expr v6).val,v5.val] (first (rest (inputs "expr_array_3" [v2.val,(@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5).val,v7.val] i3))))) z4.1
    have z6 : Free (@F.spec_expr_get_value_1 v6).val := assembled (k:="spec_expr_get_value") (xs:=[v6.val]) r724 ⟨z5.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_1 v6) v3) := ⟨⟨i1, i2, (@total_spec_expr_get_value_1 v6 (first (inputs "Some" [v6.val] (first (inputs "::" [(@F.Some_1 .t_expr v6).val,v5.val] (first (rest (inputs "expr_array_3" [v2.val,(@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5).val,v7.val] i3)))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z9 : Free v3.val := (firstChild prior h1).2
    have z10 : Free (@F.expr_array_3_1_4 v2 v3 v5 v7).val := assembled (k:="expr_array_3_1") (xs:=[v2.val,v3.val,v5.val,v7.val]) r204 ⟨z3.1, z9, z4.2.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.expr_array_3_1_4 v2 v3 v5 v7) v4) := ⟨⟨i1, i2, (@total_expr_array_3_1_4 v2 v3 v5 v7 (Witness.total v2 rfl) d1 (first (rest (inputs "::" [(@F.Some_1 .t_expr v6).val,v5.val] (first (rest (inputs "expr_array_3" [v2.val,(@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5).val,v7.val] i3)))))) (first (rest (rest (inputs "expr_array_3" [v2.val,(@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5).val,v7.val] i3))))).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z13 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_3_1_4 v3 (@F.ret_2 .t_value v1 v4) v7 v8).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val] := projected (k:="expr_array_3_1") (xs:=[v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val]) r204 i3 before.2.2
    have z4 : FreeList [v1.val,v4.val] := @expose_ret_2 .t_value v1 v4 (first (rest (inputs "expr_array_3_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val] i3))) z3.2.1
    have z5 : Free (@F.lit27).val := bounded_string (@F.lit27) (@total_lit27).2
    have z6 : Free (@F.spec_object_get_2 v3 (@F.lit27)).val := assembled (k:="spec_object_get") (xs:=[v3.val,(@F.lit27).val]) r828 ⟨z3.1, z5, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v5) := ⟨⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_array_3_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val] i3))))), i2, (@total_spec_object_get_2 v3 (@F.lit27) (Witness.total v3 rfl) (@total_lit27).2).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z9 : Free v5.val := (firstChild prior h1).2
    have z10 : Free (@F.expr_array_3_2_5 v3 v4 v5 v7 v8).val := assembled (k:="expr_array_3_2") (xs:=[v3.val,v4.val,v5.val,v7.val,v8.val]) r205 ⟨z3.1, z4.2.1, z9, z3.2.2.1, z3.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.expr_array_3_2_5 v3 v4 v5 v7 v8) v6) := ⟨⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_array_3_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val] i3))))), i2, (@total_expr_array_3_2_5 v3 v4 v5 v7 v8 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_array_3_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val] i3)))))) d1 (first (rest (rest (inputs "expr_array_3_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val] i3)))) (first (rest (rest (rest (inputs "expr_array_3_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val] i3)))))).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z13 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_3_2_5 v3 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v7 v8).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] := projected (k:="expr_array_3_2") (xs:=[v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val]) r205 i3 before.2.2
    have z4 : FreeList [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (rest (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] i3)))) z3.2.2.1
    have z5 : FreeList [(@F.resvalue_value_1 v4).val] := @expose_res_normal_1 (@F.resvalue_value_1 v4) (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] i3))))))) z4.2.1
    have z6 : FreeList [v4.val] := @expose_resvalue_value_1 v4 (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] i3))))))))) z5.1
    have z7 : Free (@F.spec_to_uint32_1 v4).val := assembled (k:="spec_to_uint32") (xs:=[v4.val]) r901 ⟨z6.1, trivial⟩
    have h1 : Ready (.spec v0 v2 (F.spec_to_uint32_1 v4) v6) := ⟨⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] i3)))))), i2, (@total_spec_to_uint32_1 v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] i3)))))))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z10 : Free v6.val := (firstChild prior h1).2
    have z11 : Free (@F.expr_array_3_3_5 v3 v5 v6 v7 v8).val := assembled (k:="expr_array_3_3") (xs:=[v3.val,v5.val,v6.val,v7.val,v8.val]) r206 ⟨z3.1, z3.2.1, z10, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v2 (F.expr_array_3_3_5 v3 v5 v6 v7 v8) v9) := ⟨⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] i3)))))), i2, (@total_expr_array_3_3_5 v3 v5 v6 v7 v8 (Witness.total v3 rfl) (first (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] i3))) d1 (first (rest (rest (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] i3))))) (first (rest (rest (rest (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] i3))))))).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d2 : v9.val.ok = true := (later prior h2).1
    have z14 : Free v9.val := (later prior h2).2
    exact ⟨⟨d2, z14⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_3_3_5 v3 v4 (@F.ret_2 .t_int v0 v5) v6 v7).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] := projected (k:="expr_array_3_3") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val]) r206 i3 before.2.2
    have z4 : FreeList [v0.val,v5.val] := @expose_ret_2 .t_int v0 v5 (first (rest (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] i3)))) z3.2.2.1
    have z5 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7))).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7))) (SiteModel.Rep.clean (primNumber (@F.JsNumber_of_int_1 (@F.sym40 v5 v7)) (numberOfInt (@F.sym40 v5 v7) (plusRep v5 v7 (Stored.integerFits v5 (first (rest (inputs "ret" [v0.val,v5.val] (first (rest (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] i3)))))))) (Stored.integerFits v7 (first (rest (rest (rest (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] i3)))))))))))
    have z6 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7)))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7))) z5
    have z7 : Free (@F.spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7))))).val := assembled (k:="spec_to_string") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7)))).val]) r898 ⟨z6, trivial⟩
    have h1 : Ready (.expr v0 v2 (F.spec_to_string_1 (F.JsNumber_of_int_1 (F.sym40 v5 v7))) v8) := ⟨⟨(first (inputs "ret" [v0.val,v5.val] (first (rest (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] i3)))))), i2, (@total_spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7)))) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7))) (primNumber (@F.JsNumber_of_int_1 (@F.sym40 v5 v7)) (numberOfInt (@F.sym40 v5 v7) (plusRep v5 v7 (Stored.integerFits v5 (first (rest (inputs "ret" [v0.val,v5.val] (first (rest (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] i3)))))))) (Stored.integerFits v7 (first (rest (rest (rest (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] i3))))))))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v8.val.ok = true := (firstChild prior h1).1
    have z10 : Free v8.val := (firstChild prior h1).2
    have z11 : Free (@F.expr_array_3_4_4 v3 v4 v8 v6).val := assembled (k:="expr_array_3_4") (xs:=[v3.val,v4.val,v8.val,v6.val]) r207 ⟨z3.1, z3.2.1, z10, z3.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v2 (F.expr_array_3_4_4 v3 v4 v8 v6) v9) := ⟨⟨(first (inputs "ret" [v0.val,v5.val] (first (rest (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] i3)))))), i2, (@total_expr_array_3_4_4 v3 v4 v8 v6 (Witness.total v3 rfl) (first (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] i3))) d1 (first (rest (rest (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] i3)))))).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d2 : v9.val.ok = true := (later prior h2).1
    have z14 : Free v9.val := (later prior h2).2
    exact ⟨⟨d2, z14⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_3_4_4 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))) v6).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] := projected (k:="expr_array_3_4") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val]) r207 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) (first (rest (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3)))) z3.2.2.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3))))))) z4.2.1
    have z6 : FreeList [(@F.value_prim_1 (@F.prim_string_1 v5)).val] := @expose_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)) (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3))))))))) z5.1
    have z7 : FreeList [(@F.prim_string_1 v5).val] := @expose_value_prim_1 (@F.prim_string_1 v5) (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3))))))))))) z6.1
    have z8 : FreeList [v5.val] := @expose_prim_string_1 v5 (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3))))))))))))) z7.1
    have z9 : Free (@F.descriptor_intro_data_4 v4 (@F.true_0) (@F.true_0) (@F.true_0)).val := @make_descriptor_intro_data_4 v4 (@F.true_0) (@F.true_0) (@F.true_0) (by obtain ⟨w_0_0, w_0_1⟩ := shapeValue v4 (Stored.valueFits v4 (first (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3)))); exact (@total_descriptor_intro_data_4 v4 (@F.true_0) (@F.true_0) (@F.true_0) (first (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3))) (@total_true_0).2 (@total_true_0).2 (@total_true_0).2 w_0_0 w_0_1).2) z3.2.1
    have z10 : Free v9.val := moved g1 z9
    have z11 : Free (@F.false_0).val := bounded_bool (@F.false_0) (@total_false_0).2
    have z12 : Free (@F.spec_object_define_own_prop_4 v3 v5 v9 (@F.false_0)).val := assembled (k:="spec_object_define_own_prop") (xs:=[v3.val,v5.val,v9.val,(@F.false_0).val]) r788 ⟨z3.1, z8.1, z10, z11, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 v5 v9 (F.false_0)) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3)))))), i2, (@total_spec_object_define_own_prop_4 v3 v5 v9 (@F.false_0) (Witness.total v3 rfl) (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3))))))))))))))) (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapeValue v4 (Stored.valueFits v4 (first (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3)))); exact (@total_descriptor_intro_data_4 v4 (@F.true_0) (@F.true_0) (@F.true_0) (first (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3))) (@total_true_0).2 (@total_true_0).2 (@total_true_0).2 w_0_0 w_0_1).2)) (@total_false_0).2).2⟩, ⟨z4.1, before.2.1, z12⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z15 : Free v7.val := (firstChild prior h2).2
    have z16 : Free (@F.expr_array_3_5_3 v3 v7 v6).val := assembled (k:="expr_array_3_5") (xs:=[v3.val,v7.val,v6.val]) r208 ⟨z3.1, z15, z3.2.2.2.1, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.expr_array_3_5_3 v3 v7 v6) v8) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3)))))), i2, (@total_expr_array_3_5_3 v3 v7 v6 (Witness.total v3 rfl) d2 (first (rest (rest (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3)))))).2⟩, ⟨z4.1, before.2.1, z16⟩⟩
    have d3 : v8.val.ok = true := (later prior h3).1
    have z19 : Free v8.val := (later prior h3).2
    exact ⟨⟨d3, z19⟩, twoMore h2 h3⟩)
  step

end JsProof.JSCert.Typed.NoSymbols
