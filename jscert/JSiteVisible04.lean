import JSiteVisible

namespace JsProof.JSCert.Typed.Total.Site.Visible
open Concrete Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily04 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family04 cfg g xs) : Transfer g xs :=
  Execution.Family04.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_A_3_7 (@F.false_0) v2 v3 v5 v4 v6 v7).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_switch_default_A_1_6 (F.false_0) v2 v3 v4 v6 v7) v8) := ⟨i1, i2, (@total_stat_switch_default_A_1_6 (@F.false_0) v2 v3 v4 v6 v7 (@total_false_0).2 (first (rest (inputs "stat_switch_default_A_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3))) (first (rest (rest (inputs "stat_switch_default_A_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3)))) (first (rest (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3))))))) (first (rest (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3))))))))).2⟩
    have d1 : v8.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_A_3_7 (@F.true_0) v2 v3 v5 v4 v6 v7).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_switch_default_A_4_6 v3 v2 v5 v4 v6 v7) v8) := ⟨i1, i2, (@total_stat_switch_default_A_4_6 v3 v2 v5 v4 v6 v7 (first (rest (rest (inputs "stat_switch_default_A_3" [(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3)))) (first (rest (inputs "stat_switch_default_A_3" [(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3))) (first (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3))))))) (first (rest (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] i3))))))))).2⟩
    have d1 : v8.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_A_4_6 v3 v9 v4 v5 v6 v7).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_block_1 v4) v2) := ⟨i1, i2, (@total_stat_block_1 v4 (first (rest (rest (inputs "stat_switch_default_A_4" [v3.val,v9.val,v4.val,v5.val,v6.val,v7.val] i3))))).2⟩
    have d1 : v2.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_switch_default_A_5_6 v3 v2 v9 v5 v6 v7) v8) := ⟨i1, i2, (@total_stat_switch_default_A_5_6 v3 v2 v9 v5 v6 v7 (first (inputs "stat_switch_default_A_4" [v3.val,v9.val,v4.val,v5.val,v6.val,v7.val] i3)) d1 (first (rest (inputs "stat_switch_default_A_4" [v3.val,v9.val,v4.val,v5.val,v6.val,v7.val] i3))) (first (rest (rest (rest (inputs "stat_switch_default_A_4" [v3.val,v9.val,v4.val,v5.val,v6.val,v7.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_switch_default_A_4" [v3.val,v9.val,v4.val,v5.val,v6.val,v7.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_4" [v3.val,v9.val,v4.val,v5.val,v6.val,v7.val] i3)))))))).2⟩
    have d2 : v8.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_A_5_6 v4 (@F.out_ter_2 v0 (@F.res_normal_1 v5)) v3 v7 v9 v8).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v0 v2 (F.stat_switch_default_A_1_6 (F.true_0) v3 v6 v7 v9 v8) v10) := ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 v5).val] (first (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] i3))))), i2, (@total_stat_switch_default_A_1_6 (@F.true_0) v3 v6 v7 v9 v8 (@total_true_0).2 (first (rest (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] i3)))) (transfer g1 (alternatives (v5 ≠ (F.resvalue_empty_0)) v5 v4 (first (inputs "res_normal" [v5.val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 v5).val] (first (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] i3)))))))) (first (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] i3)))) (first (rest (rest (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] i3)))))))).2⟩
    have d2 : v10.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 _v2 v3 v4 v5 v6 v7 v8 g1 _g2 _scope entry _prior => by
    have i3 : (@F.stat_switch_default_A_5_6 v4 (@F.out_ter_2 v0 v5) v3 v6 v8 v7).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_overwrite_value_if_empty_2 v4 v5) (first (inputs "out_ter" [v0.val,v5.val] (first (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 v5).val,v3.val,v6.val,v8.val,v7.val] i3))))) (@total_res_overwrite_value_if_empty_2 v4 v5 (first (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 v5).val,v3.val,v6.val,v8.val,v7.val] i3)) (first (inputs "abrupt_res" [v5.val] (positive g1)))).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_B_1_4 v2 v3 v4 (@F.nil_0 .t_switchclause)).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_switch_default_5_4 v2 v3 v4 (F.nil_0)) v5) := ⟨i1, i2, (@total_stat_switch_default_5_4 v2 v3 v4 (@F.nil_0 .t_switchclause) (first (inputs "stat_switch_default_B_1" [v2.val,v3.val,v4.val,(@F.nil_0 .t_switchclause).val] i3)) (first (rest (inputs "stat_switch_default_B_1" [v2.val,v3.val,v4.val,(@F.nil_0 .t_switchclause).val] i3))) (first (rest (rest (inputs "stat_switch_default_B_1" [v2.val,v3.val,v4.val,(@F.nil_0 .t_switchclause).val] i3)))) (@total_nil_0 .t_switchclause).2).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_B_1_4 v4 v5 v7 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_1 v2) v9) := ⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (inputs "switchclause_intro" [v2.val,v6.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v6).val,v8.val] (first (rest (rest (rest (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] i3)))))))))).2⟩
    have d1 : v9.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_switch_default_B_2_6 v9 v4 v5 v6 v7 v8) v3) := ⟨i1, i2, (@total_stat_switch_default_B_2_6 v9 v4 v5 v6 v7 v8 d1 (first (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] i3)) (first (rest (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] i3))) (first (rest (inputs "switchclause_intro" [v2.val,v6.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v6).val,v8.val] (first (rest (rest (rest (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] i3)))))))))) (first (rest (rest (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] i3)))) (first (rest (inputs "::" [(@F.switchclause_intro_2 v2 v6).val,v8.val] (first (rest (rest (rest (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] i3))))))))).2⟩
    have d2 : v3.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_B_2_6 (@F.ret_2 .t_value v0 v5) v4 v6 v7 v9 v8).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v0 v2 (F.stat_switch_default_B_3_6 v3 v4 v6 v7 v9 v8) v10) := ⟨(first (inputs "ret" [v0.val,v5.val] (first (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3)))), i2, (@total_stat_switch_default_B_3_6 v3 v4 v6 v7 v9 v8 (transfer g1 (@total_strict_equality_test_2 v5 v4 (first (rest (inputs "ret" [v0.val,v5.val] (first (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3))))) (first (rest (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3)))).2) (first (rest (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3))) (first (rest (rest (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3)))) (first (rest (rest (rest (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3)))))))).2⟩
    have d2 : v10.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_B_3_6 (@F.false_0) v2 v3 v5 v6 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_switch_default_B_1_4 v2 v3 v6 v4) v7) := ⟨i1, i2, (@total_stat_switch_default_B_1_4 v2 v3 v6 v4 (first (rest (inputs "stat_switch_default_B_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v6.val,v4.val] i3))) (first (rest (rest (inputs "stat_switch_default_B_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v6.val,v4.val] i3)))) (first (rest (rest (rest (rest (inputs "stat_switch_default_B_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v6.val,v4.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_B_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v6.val,v4.val] i3)))))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_B_3_6 (@F.true_0) v8 v3 v4 v6 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_block_1 v4) v2) := ⟨i1, i2, (@total_stat_block_1 v4 (first (rest (rest (rest (inputs "stat_switch_default_B_3" [(@F.true_0).val,v8.val,v3.val,v4.val,v6.val,v5.val] i3)))))).2⟩
    have d1 : v2.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_switch_default_B_4_3 v2 v6 v5) v7) := ⟨i1, i2, (@total_stat_switch_default_B_4_3 v2 v6 v5 d1 (first (rest (rest (rest (rest (inputs "stat_switch_default_B_3" [(@F.true_0).val,v8.val,v3.val,v4.val,v6.val,v5.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_B_3" [(@F.true_0).val,v8.val,v3.val,v4.val,v6.val,v5.val] i3)))))))).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_B_4_3 (@F.out_ter_2 v0 (@F.res_normal_1 v3)) v5 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v2 (F.stat_switch_default_7_2 v3 v4) v6) := ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 v3).val] (first (inputs "stat_switch_default_B_4" [(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val,v5.val,v4.val] i3)))), i2, (@total_stat_switch_default_7_2 v3 v4 (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 v3).val] (first (inputs "stat_switch_default_B_4" [(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val,v5.val,v4.val] i3))))))) (first (rest (rest (inputs "stat_switch_default_B_4" [(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val,v5.val,v4.val] i3))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_5_4 v5 v6 v4 v7).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_block_1 v4) v3) := ⟨i1, i2, (@total_stat_block_1 v4 (first (rest (rest (inputs "stat_switch_default_5" [v5.val,v6.val,v4.val,v7.val] i3))))).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_switch_default_6_2 v3 v7) v2) := ⟨i1, i2, (@total_stat_switch_default_6_2 v3 v7 d1 (first (rest (rest (rest (inputs "stat_switch_default_5" [v5.val,v6.val,v4.val,v7.val] i3)))))).2⟩
    have d2 : v2.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_6_2 (@F.out_ter_2 v0 (@F.res_normal_1 v4)) v5).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v2 (F.stat_switch_default_7_2 v4 v5) v3) := ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 v4).val] (first (inputs "stat_switch_default_6" [(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v5.val] i3)))), i2, (@total_stat_switch_default_7_2 v4 v5 (first (inputs "res_normal" [v4.val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 v4).val] (first (inputs "stat_switch_default_6" [(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v5.val] i3))))))) (first (rest (inputs "stat_switch_default_6" [(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v5.val] i3)))).2⟩
    have d1 : v3.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_switch_default_7_2 v2 (@F.nil_0 .t_switchclause)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 v2) i1 (@total_res_normal_1 v2 (first (inputs "stat_switch_default_7" [v2.val,(@F.nil_0 .t_switchclause).val] i3))).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_7_2 v3 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6)).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_block_1 v2) v5) := ⟨i1, i2, (@total_stat_block_1 v2 (first (rest (inputs "switchclause_intro" [v7.val,v2.val] (first (inputs "::" [(@F.switchclause_intro_2 v7 v2).val,v6.val] (first (rest (inputs "stat_switch_default_7" [v3.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6).val] i3))))))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_switch_default_8_3 v3 v5 v6) v4) := ⟨i1, i2, (@total_stat_switch_default_8_3 v3 v5 v6 (first (inputs "stat_switch_default_7" [v3.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6).val] i3)) d1 (first (rest (inputs "::" [(@F.switchclause_intro_2 v7 v2).val,v6.val] (first (rest (inputs "stat_switch_default_7" [v3.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6).val] i3))))))).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_8_3 v3 (@F.out_ter_2 v0 (@F.res_normal_1 v4)) v6).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v0 v2 (F.stat_switch_default_7_2 v5 v6) v7) := ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 v4).val] (first (rest (inputs "stat_switch_default_8" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v6.val] i3))))), i2, (@total_stat_switch_default_7_2 v5 v6 (transfer g1 (alternatives (v4 ≠ (F.resvalue_empty_0)) v4 v3 (first (inputs "res_normal" [v4.val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 v4).val] (first (rest (inputs "stat_switch_default_8" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v6.val] i3)))))))) (first (inputs "stat_switch_default_8" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v6.val] i3)))) (first (rest (rest (inputs "stat_switch_default_8" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v6.val] i3))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 _v2 v3 v4 v5 g1 _g2 _scope entry _prior => by
    have i3 : (@F.stat_switch_default_8_3 v5 (@F.out_ter_2 v0 v3) v4).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_overwrite_value_if_empty_2 v5 v3) (first (inputs "out_ter" [v0.val,v3.val] (first (rest (inputs "stat_switch_default_8" [v5.val,(@F.out_ter_2 v0 v3).val,v4.val] i3))))) (@total_res_overwrite_value_if_empty_2 v5 v3 (first (inputs "stat_switch_default_8" [v5.val,(@F.out_ter_2 v0 v3).val,v4.val] i3)) (first (inputs "abrupt_res" [v3.val] (positive g1)))).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_label_2 v2 v3)).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 v3 v4) := ⟨i1, i2, (first (rest (inputs "stat_label" [v2.val,v3.val] i3)))⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_label_1_2 (F.label_string_1 v2) v4) v5) := ⟨i1, i2, (@total_stat_label_1_2 (@F.label_string_1 v2) v4 (@total_label_string_1 v2 (first (inputs "stat_label" [v2.val,v3.val] i3))).2 d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 _v3 v4 _g1 _scope entry _prior => by
    have i3 : (@F.stat_label_1_2 v2 (@F.out_ter_2 v1 v4)).val.ok = true := entry.2.2
    exact ⟨(first (rest (inputs "stat_label_1" [v2.val,(@F.out_ter_2 v1 v4).val] i3))), noneReady⟩)
  (fun _v0 v1 _v2 v3 v4 v5 g1 _scope entry _prior => by
    have i3 : (@F.stat_label_1_2 v5 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 v4) (first (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_label_1" [v5.val,(@F.out_ter_2 v1 v3).val] i3))))) (@total_res_normal_1 v4 (first (rest (inputs "res_intro" [(@F.restype_break_0).val,v4.val,v5.val] (transfer g1.symm (first (rest (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_label_1" [v5.val,(@F.out_ter_2 v1 v3).val] i3))))))))))).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_throw_1 v2)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := ⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (inputs "stat_throw" [v2.val] i3))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_throw_1_1 v4) v3) := ⟨i1, i2, (@total_stat_throw_1_1 v4 d1).2⟩
    have d2 : v3.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.stat_throw_1_1 (@F.ret_2 .t_value v1 v3)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_throw_1 (@F.resvalue_value_1 v3)) (first (inputs "ret" [v1.val,v3.val] (first (inputs "stat_throw_1" [(@F.ret_2 .t_value v1 v3).val] i3)))) (@total_res_throw_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "stat_throw_1" [(@F.ret_2 .t_value v1 v3).val] i3)))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_try_3 v2 v3 v4)).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 v2 v6) := ⟨i1, i2, (first (inputs "stat_try" [v2.val,v3.val,v4.val] i3))⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_try_1_3 v6 v3 v4) v5) := ⟨i1, i2, (@total_stat_try_1_3 v6 v3 v4 d1 (first (rest (inputs "stat_try" [v2.val,v3.val,v4.val] i3))) (first (rest (rest (inputs "stat_try" [v2.val,v3.val,v4.val] i3))))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_try_1_3 (@F.out_ter_2 v1 v3) v4 v5).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v1 v2 (F.stat_try_4_2 v3 v5) v6) := ⟨(first (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val] i3)))), i2, (@total_stat_try_4_2 v3 v5 (first (rest (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val] i3))))) (first (rest (rest (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val] i3))))).2⟩
    have d2 : v6.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  step

theorem transferFamily05 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family05 cfg g xs) : Transfer g xs :=
  Execution.Family05.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_try_1_3 (@F.out_ter_2 v1 v3) (@F.None_0 (.pair .t_string .t_stat)) v4).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v1 v2 (F.stat_try_4_2 v3 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,(@F.None_0 (.pair .t_string .t_stat)).val,v4.val] i3)))), i2, (@total_stat_try_4_2 v3 v4 (first (rest (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,(@F.None_0 (.pair .t_string .t_stat)).val,v4.val] i3))))) (first (rest (rest (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,(@F.None_0 (.pair .t_string .t_stat)).val,v4.val] i3))))).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 _v7 v8 v9 v10 v11 v12 v13 v14 g1 g2 g3 _g4 g5 _scope entry prior => by
    have i2 : v4.val.ok = true := entry.2.1
    have i3 : (@F.stat_try_1_3 (@F.out_ter_2 v2 v10) (@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)) v12).val.ok = true := entry.2.2
    have h6 : Inputs (.expr v3 v4 (F.spec_env_record_create_set_mutable_binding_5 v8 v9 (F.None_0) v0 (F.throw_irrelevant_0)) v13) := ⟨(first (rest (inputs "," [v6.val,v3.val] (transfer g3 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v2 (Stored.stateFits v2 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3))))); exact (@total_lexical_env_alloc_decl_2 v2 v5 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))) (transfer g2 (by exact (@total_execution_ctx_lexical_env_1 v4 i2 (by rw [widthContext v4 (Stored.contextFits v4 i2)]; decide)).2)) (by rw [widthState v2 (Stored.stateFits v2 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))))]; decide) w_0_0 w_0_1).2))))), i2, (@total_spec_env_record_create_set_mutable_binding_5 v8 v9 (@F.None_0 .t_bool) v0 (@F.throw_irrelevant_0) (Witness.total v8 rfl) (first (inputs "," [v9.val,v11.val] (first (inputs "Some" [(@F.sym42 .t_string .t_stat v9 v11).val] (first (rest (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3))))))) (@total_None_0 .t_bool).2 (first (inputs "resvalue_value" [v0.val] (transfer g5.symm (by exact (@total_res_value_1 v10 (first (inputs "res_type" [v10.val] (transfer g1 (@total_restype_throw_0).2))) (by rw [widthRes v10 (Stored.resFits v10 (first (inputs "res_type" [v10.val] (transfer g1 (@total_restype_throw_0).2))))]; decide)).2)))) (@total_throw_irrelevant_0).2).2⟩
    have d6 : v13.val.ok = true := head prior h6
    have h7 : Inputs (.stat v3 v4 (F.stat_try_2_4 v13 v6 v11 v12) v14) := ⟨(first (rest (inputs "," [v6.val,v3.val] (transfer g3 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v2 (Stored.stateFits v2 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3))))); exact (@total_lexical_env_alloc_decl_2 v2 v5 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))) (transfer g2 (by exact (@total_execution_ctx_lexical_env_1 v4 i2 (by rw [widthContext v4 (Stored.contextFits v4 i2)]; decide)).2)) (by rw [widthState v2 (Stored.stateFits v2 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))))]; decide) w_0_0 w_0_1).2))))), i2, (@total_stat_try_2_4 v13 v6 v11 v12 d6 (first (inputs "," [v6.val,v3.val] (transfer g3 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v2 (Stored.stateFits v2 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3))))); exact (@total_lexical_env_alloc_decl_2 v2 v5 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))) (transfer g2 (by exact (@total_execution_ctx_lexical_env_1 v4 i2 (by rw [widthContext v4 (Stored.contextFits v4 i2)]; decide)).2)) (by rw [widthState v2 (Stored.stateFits v2 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))))]; decide) w_0_0 w_0_1).2)))) (first (rest (inputs "," [v9.val,v11.val] (first (inputs "Some" [(@F.sym42 .t_string .t_stat v9 v11).val] (first (rest (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))))))) (first (rest (rest (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3))))).2⟩
    have d7 : v14.val.ok = true := second prior h7
    exact ⟨d7, twoReady h6 h7⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v0.val.ok = true := entry.2.1
    have i3 : (@F.stat_try_2_4 (@F.out_void_1 v2) v3 v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v2 (F.execution_ctx_with_lex_2 v0 v3) v4 v7) := ⟨(first (inputs "out_void" [v2.val] (first (inputs "stat_try_2" [(@F.out_void_1 v2).val,v3.val,v4.val,v5.val] i3)))), (@total_execution_ctx_with_lex_2 v0 v3 i2 (first (rest (inputs "stat_try_2" [(@F.out_void_1 v2).val,v3.val,v4.val,v5.val] i3)))).2, (first (rest (rest (inputs "stat_try_2" [(@F.out_void_1 v2).val,v3.val,v4.val,v5.val] i3))))⟩
    have d1 : v7.val.ok = true := head prior h1
    have h2 : Inputs (.stat v2 v0 (F.stat_try_3_2 v7 v5) v6) := ⟨(first (inputs "out_void" [v2.val] (first (inputs "stat_try_2" [(@F.out_void_1 v2).val,v3.val,v4.val,v5.val] i3)))), i2, (@total_stat_try_3_2 v7 v5 d1 (first (rest (rest (rest (inputs "stat_try_2" [(@F.out_void_1 v2).val,v3.val,v4.val,v5.val] i3)))))).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_try_3_2 (@F.out_ter_2 v1 v3) v4).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v1 v2 (F.stat_try_4_2 v3 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_try_3" [(@F.out_ter_2 v1 v3).val,v4.val] i3)))), i2, (@total_stat_try_4_2 v3 v4 (first (rest (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_try_3" [(@F.out_ter_2 v1 v3).val,v4.val] i3))))) (first (rest (inputs "stat_try_3" [(@F.out_ter_2 v1 v3).val,v4.val] i3)))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_try_4_2 v2 (@F.None_0 .t_stat)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 v2 i1 (first (inputs "stat_try_4" [v2.val,(@F.None_0 .t_stat).val] i3))).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_try_4_2 v2 (@F.Some_1 .t_stat v3)).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 v3 v5) := ⟨i1, i2, (first (inputs "Some" [v3.val] (first (rest (inputs "stat_try_4" [v2.val,(@F.Some_1 .t_stat v3).val] i3)))))⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_try_5_2 v2 v5) v4) := ⟨i1, i2, (@total_stat_try_5_2 v2 v5 (first (inputs "stat_try_4" [v2.val,(@F.Some_1 .t_stat v3).val] i3)) d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _scope entry _prior => by
    have i3 : (@F.stat_try_5_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 v4))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 v3 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (rest (inputs "stat_try_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val] i3))))) (first (inputs "stat_try_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val] i3))).2, noneReady⟩)
  (fun v0 _v1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_empty_0) i1 (@total_res_empty_0).2).2, noneReady⟩)
  (fun _v0 _v1 _v2 v3 _g1 g2 _g3 _scope _entry _prior => by
    exact ⟨(first (inputs "abort" [v3.val] (positive g2))), noneReady⟩)
  (fun v0 v1 v2 g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v2)) i1 (@total_res_normal_1 (@F.resvalue_value_1 v2) (@total_resvalue_value_1 v2 (transfer g1 (by exact (@total_execution_ctx_this_binding_1 v1 i2 (by rw [widthContext v1 (Stored.contextFits v1 i2)]; decide)).2))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_identifier_1 v2)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_identifier_resolution_2 v1 v2) v3) := ⟨i1, i2, (by exact (@total_spec_identifier_resolution_2 v1 v2 i2 (first (inputs "expr_identifier" [v2.val] i3)) (by rw [widthContext v1 (Stored.contextFits v1 i2)]; decide)).2)⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_identifier_1_1 v3) v4) := ⟨i1, i2, (@total_expr_identifier_1_1 v3 d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.expr_identifier_1_1 (@F.ret_2 .t_ref v1 v3)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)) (first (inputs "ret" [v1.val,v3.val] (first (inputs "expr_identifier_1" [(@F.ret_2 .t_ref v1 v3).val] i3)))) (@total_res_normal_1 (@F.resvalue_ref_1 v3) (@total_resvalue_ref_1 v3 (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "expr_identifier_1" [(@F.ret_2 .t_ref v1 v3).val] i3)))))).2).2).2, noneReady⟩)
  (fun v0 _v1 v2 v3 g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (show E .t_ext_expr from (@F.expr_literal_1 v2)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) i1 (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (transfer g1 (@total_value_prim_1 (@F.convert_literal_to_prim_1 v2) (Stored.readLiteral v2 (first (inputs "expr_literal" [v2.val] i3))).2).2)).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_array_1 v2)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_array_0) (F.nil_0)) v3) := ⟨i1, i2, (@total_spec_construct_prealloc_2 (@F.prealloc_array_0) (@F.nil_0 .t_value) (@total_prealloc_array_0).2 (@total_nil_0 .t_value).2).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_array_0_2 v3 v2) v4) := ⟨i1, i2, (@total_expr_array_0_2 v3 v2 d1 (first (inputs "expr_array" [v2.val] i3))).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_0_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.expr_array_1_2 v3 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "expr_array_0" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))), i2, (@total_expr_array_1_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "expr_array_0" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _g2 g3 g4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_1_2 v2 v3).val.ok = true := entry.2.2
    have h5 : Inputs (.expr v0 v1 (F.expr_array_2_3 v2 v5 v7) v4) := ⟨i1, i2, (@total_expr_array_2_3 v2 v5 v7 (Witness.total v2 rfl) (first (inputs "LibList.append" [v5.val,v6.val] (transfer g1.symm (first (rest (inputs "expr_array_1" [v2.val,v3.val] i3)))))) (transfer g4 (SiteModel.Rep.clean (widthRep v6 (first (rest (inputs "Forall" [(@F.eqSection_1 (.opt .t_expr) (@F.None_0 .t_expr)).val,v6.val] (positive g3)))))))).2⟩
    have d5 : v4.val.ok = true := head prior h5
    exact ⟨d5, oneReady h5⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_2_3 v2 v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.expr_array_3_3 v2 v3 (F.sym44)) v5) := ⟨i1, i2, (@total_expr_array_3_3 v2 v3 (@F.sym44) (Witness.total v2 rfl) (first (rest (inputs "expr_array_2" [v2.val,v3.val,v4.val] i3))) (@total_sym44).2).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_array_add_length_3 v2 v4 v5) v6) := ⟨i1, i2, (@total_expr_array_add_length_3 v2 v4 v5 (Witness.total v2 rfl) (first (rest (rest (inputs "expr_array_2" [v2.val,v3.val,v4.val] i3)))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 _v3 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) (@total_resvalue_value_1 (@F.value_object_1 v2) (@total_value_object_1 v2 (Witness.total v2 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 _g2 g3 g4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_3_3 v2 (@F.sym47 (.opt .t_expr) (@F.None_0 .t_expr) v3) v8).val.ok = true := entry.2.2
    have h5 : Inputs (.expr v0 v1 (F.expr_array_3_3 v2 v6 v7) v4) := ⟨i1, i2, (@total_expr_array_3_3 v2 v6 v7 (Witness.total v2 rfl) (first (rest (inputs "LibList.append" [v5.val,v6.val] (transfer g1.symm (first (rest (inputs "expr_array_3" [v2.val,(@F.sym47 (.opt .t_expr) (@F.None_0 .t_expr) v3).val,v8.val] i3))))))) (transfer g4 (SiteModel.Rep.clean (widthRep v5 (first (rest (inputs "Forall" [(@F.eqSection_1 (.opt .t_expr) (@F.None_0 .t_expr)).val,v5.val] (positive g3)))))))).2⟩
    have d5 : v4.val.ok = true := head prior h5
    exact ⟨d5, oneReady h5⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_3_3 v2 (@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5) v7).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_1 v6) v3) := ⟨i1, i2, (@total_spec_expr_get_value_1 v6 (first (inputs "Some" [v6.val] (first (inputs "::" [(@F.Some_1 .t_expr v6).val,v5.val] (first (rest (inputs "expr_array_3" [v2.val,(@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5).val,v7.val] i3)))))))).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_array_3_1_4 v2 v3 v5 v7) v4) := ⟨i1, i2, (@total_expr_array_3_1_4 v2 v3 v5 v7 (Witness.total v2 rfl) d1 (first (rest (inputs "::" [(@F.Some_1 .t_expr v6).val,v5.val] (first (rest (inputs "expr_array_3" [v2.val,(@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5).val,v7.val] i3)))))) (first (rest (rest (inputs "expr_array_3" [v2.val,(@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5).val,v7.val] i3))))).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_3_1_4 v3 (@F.ret_2 .t_value v1 v4) v7 v8).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v5) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_array_3_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val] i3))))), i2, (@total_spec_object_get_2 v3 (@F.lit27) (Witness.total v3 rfl) (@total_lit27).2).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_array_3_2_5 v3 v4 v5 v7 v8) v6) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_array_3_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val] i3))))), i2, (@total_expr_array_3_2_5 v3 v4 v5 v7 v8 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_array_3_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val] i3)))))) d1 (first (rest (rest (inputs "expr_array_3_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val] i3)))) (first (rest (rest (rest (inputs "expr_array_3_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val] i3)))))).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_3_2_5 v3 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v7 v8).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v2 (F.spec_to_uint32_1 v4) v6) := ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] i3)))))), i2, (@total_spec_to_uint32_1 v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] i3)))))))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v2 (F.expr_array_3_3_5 v3 v5 v6 v7 v8) v9) := ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] i3)))))), i2, (@total_expr_array_3_3_5 v3 v5 v6 v7 v8 (Witness.total v3 rfl) (first (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] i3))) d1 (first (rest (rest (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] i3))))) (first (rest (rest (rest (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] i3))))))).2⟩
    have d2 : v9.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_3_3_5 v3 v4 (@F.ret_2 .t_int v0 v5) v6 v7).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v2 (F.spec_to_string_1 (F.JsNumber_of_int_1 (F.sym40 v5 v7))) v8) := ⟨(first (inputs "ret" [v0.val,v5.val] (first (rest (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] i3)))))), i2, (@total_spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7)))) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7))) (primNumber (@F.JsNumber_of_int_1 (@F.sym40 v5 v7)) (numberOfInt (@F.sym40 v5 v7) (plusRep v5 v7 (Stored.integerFits v5 (first (rest (inputs "ret" [v0.val,v5.val] (first (rest (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] i3)))))))) (Stored.integerFits v7 (first (rest (rest (rest (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] i3))))))))))))).2⟩
    have d1 : v8.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v2 (F.expr_array_3_4_4 v3 v4 v8 v6) v9) := ⟨(first (inputs "ret" [v0.val,v5.val] (first (rest (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] i3)))))), i2, (@total_expr_array_3_4_4 v3 v4 v8 v6 (Witness.total v3 rfl) (first (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] i3))) d1 (first (rest (rest (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] i3)))))).2⟩
    have d2 : v9.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_3_4_4 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))) v6).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 v5 v9 (F.false_0)) v7) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3)))))), i2, (@total_spec_object_define_own_prop_4 v3 v5 v9 (@F.false_0) (Witness.total v3 rfl) (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3))))))))))))))) (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapeValue v4 (Stored.valueFits v4 (first (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3)))); exact (@total_descriptor_intro_data_4 v4 (@F.true_0) (@F.true_0) (@F.true_0) (first (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3))) (@total_true_0).2 (@total_true_0).2 (@total_true_0).2 w_0_0 w_0_1).2)) (@total_false_0).2).2⟩
    have d2 : v7.val.ok = true := head prior h2
    have h3 : Inputs (.expr v1 v2 (F.expr_array_3_5_3 v3 v7 v6) v8) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3)))))), i2, (@total_expr_array_3_5_3 v3 v7 v6 (Witness.total v3 rfl) d2 (first (rest (rest (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3)))))).2⟩
    have d3 : v8.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  step

theorem transferFamily06 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family06 cfg g xs) : Transfer g xs :=
  Execution.Family06.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 _v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_3_5_3 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))) v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.expr_array_3_3 v3 v4 (F.sym44)) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7)))).val] (first (rest (inputs "expr_array_3_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))).val,v4.val] i3))))), i2, (@total_expr_array_3_3 v3 v4 (@F.sym44) (Witness.total v3 rfl) (first (rest (rest (inputs "expr_array_3_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))).val,v4.val] i3)))) (@total_sym44).2).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_add_length_3 v3 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v2 (F.expr_array_add_length_0_2 v3 v5) v4) := ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (rest (rest (inputs "expr_array_add_length" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))))), i2, (@total_expr_array_add_length_0_2 v3 v5 (Witness.total v3 rfl) (first (rest (inputs "expr_array_add_length" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_add_length_0_2 v2 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit27)) v3) := ⟨i1, i2, (@total_spec_object_get_2 v2 (@F.lit27) (Witness.total v2 rfl) (@total_lit27).2).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_array_add_length_1_3 v2 v5 v3) v4) := ⟨i1, i2, (@total_expr_array_add_length_1_3 v2 v5 v3 (Witness.total v2 rfl) (first (rest (inputs "expr_array_add_length_0" [v2.val,v5.val] i3))) d1).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_add_length_1_3 v3 v7 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_to_uint32_1 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_add_length_1" [v3.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))), i2, (@total_spec_to_uint32_1 v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_add_length_1" [v3.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))))))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_array_add_length_2_3 v3 v5 v7) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_add_length_1" [v3.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))), i2, (@total_expr_array_add_length_2_3 v3 v5 v7 (Witness.total v3 rfl) d1 (first (rest (inputs "expr_array_add_length_1" [v3.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_add_length_2_3 v3 (@F.ret_2 .t_int v1 v5) v7).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_to_uint32_1 (F.JsNumber_of_int_1 (F.sym40 v5 v7))) v4) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_array_add_length_2" [v3.val,(@F.ret_2 .t_int v1 v5).val,v7.val] i3))))), i2, (@total_spec_to_uint32_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7)))) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7))) (primNumber (@F.JsNumber_of_int_1 (@F.sym40 v5 v7)) (numberOfInt (@F.sym40 v5 v7) (plusRep v5 v7 (Stored.integerFits v5 (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_array_add_length_2" [v3.val,(@F.ret_2 .t_int v1 v5).val,v7.val] i3))))))) (Stored.integerFits v7 (first (rest (rest (inputs "expr_array_add_length_2" [v3.val,(@F.ret_2 .t_int v1 v5).val,v7.val] i3))))))))))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_array_add_length_3_2 v3 v4) v6) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_array_add_length_2" [v3.val,(@F.ret_2 .t_int v1 v5).val,v7.val] i3))))), i2, (@total_expr_array_add_length_3_2 v3 v4 (Witness.total v3 rfl) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_array_add_length_3_2 v3 (@F.ret_2 .t_int v0 v4)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v2 (F.spec_object_put_4 v3 (F.lit27) v4 (F.throw_false_0)) v6) := ⟨(first (inputs "ret" [v0.val,v4.val] (first (rest (inputs "expr_array_add_length_3" [v3.val,(@F.ret_2 .t_int v0 v4).val] i3))))), i2, (@total_spec_object_put_4 v3 (@F.lit27) (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.throw_false_0) (Witness.total v3 rfl) (@total_lit27).2 (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) (primNumber (@F.JsNumber_of_int_1 v4) (numberOfInt v4 (Stored.integerFits v4 (first (rest (inputs "ret" [v0.val,v4.val] (first (rest (inputs "expr_array_add_length_3" [v3.val,(@F.ret_2 .t_int v0 v4).val] i3))))))))))) (@total_throw_false_0).2).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v2 (F.expr_array_add_length_4_2 v3 v6) v5) := ⟨(first (inputs "ret" [v0.val,v4.val] (first (rest (inputs "expr_array_add_length_3" [v3.val,(@F.ret_2 .t_int v0 v4).val] i3))))), i2, (@total_expr_array_add_length_4_2 v3 v6 (Witness.total v3 rfl) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _gextra1 _scope entry _prior => by
    have i3 : (@F.expr_array_add_length_4_2 v3 (@F.out_ter_2 v1 v4)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "out_ter" [v1.val,v4.val] (first (rest (inputs "expr_array_add_length_4" [v3.val,(@F.out_ter_2 v1 v4).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_object_1 v2)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v3) := ⟨i1, i2, (@total_spec_construct_prealloc_2 (@F.prealloc_object_0) (@F.nil_0 .t_value) (@total_prealloc_object_0).2 (@total_nil_0 .t_value).2).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_object_0_2 v3 v2) v4) := ⟨i1, i2, (@total_expr_object_0_2 v3 v2 d1 (first (inputs "expr_object" [v2.val] i3))).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_0_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.expr_object_1_2 v3 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "expr_object_0" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))), i2, (@total_expr_object_1_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "expr_object_0" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) (@total_resvalue_value_1 (@F.value_object_1 v2) (@total_value_object_1 v2 (Witness.total v2 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_1_2 v3 (@F.sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6)).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.expr_object_2_4 v3 v2 v5 v6) v7) := ⟨i1, i2, (@total_expr_object_2_4 v3 v2 v5 v6 (Witness.total v3 rfl) (transfer g1 (Stored.readProperty v4 (first (inputs "," [v4.val,v5.val] (first (inputs "::" [(@F.sym42 .t_propname .t_propbody v4 v5).val,v6.val] (first (rest (inputs "expr_object_1" [v3.val,(@F.sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6).val] i3)))))))).2) (first (rest (inputs "," [v4.val,v5.val] (first (inputs "::" [(@F.sym42 .t_propname .t_propbody v4 v5).val,v6.val] (first (rest (inputs "expr_object_1" [v3.val,(@F.sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6).val] i3)))))))) (first (rest (inputs "::" [(@F.sym42 .t_propname .t_propbody v4 v5).val,v6.val] (first (rest (inputs "expr_object_1" [v3.val,(@F.sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6).val] i3))))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_2_4 v3 v4 (@F.propbody_val_1 v2) v5).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_1 v2) v6) := ⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (inputs "propbody_val" [v2.val] (first (rest (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_val_1 v2).val,v5.val] i3))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_object_3_val_4 v3 v4 v6 v5) v7) := ⟨i1, i2, (@total_expr_object_3_val_4 v3 v4 v6 v5 (Witness.total v3 rfl) (first (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_val_1 v2).val,v5.val] i3))) d1 (first (rest (rest (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_val_1 v2).val,v5.val] i3)))))).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_3_val_4 v3 v4 (@F.ret_2 .t_value v0 v6) v8).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v2 (F.expr_object_4_4 v3 v4 v5 v8) v7) := ⟨(first (inputs "ret" [v0.val,v6.val] (first (rest (rest (inputs "expr_object_3_val" [v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val] i3)))))), i2, (@total_expr_object_4_4 v3 v4 (@F.descriptor_of_attributes_1 v5) v8 (Witness.total v3 rfl) (first (rest (inputs "expr_object_3_val" [v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val] i3))) (SiteModel.Rep.clean (description v5 (transferRep g1 (dataField (@F.attributes_data_intro_4 v6 (@F.true_0) (@F.true_0) (@F.true_0)) (dataIntro v6 (@F.true_0) (@F.true_0) (@F.true_0) (Stored.valueFits v6 (first (rest (inputs "ret" [v0.val,v6.val] (first (rest (rest (inputs "expr_object_3_val" [v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val] i3)))))))) (@total_true_0).2 (@total_true_0).2 (@total_true_0).2))))) (first (rest (rest (rest (inputs "expr_object_3_val" [v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val] i3)))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_2_4 v3 v4 (@F.propbody_get_1 v2) v7).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_create_new_function_in_3 v1 (F.nil_0) v2) v6) := ⟨i1, i2, (@total_spec_create_new_function_in_3 v1 (@F.nil_0 .t_string) v2 i2 (@total_nil_0 .t_string).2 (first (inputs "propbody_get" [v2.val] (first (rest (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_get_1 v2).val,v7.val] i3))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_object_3_get_4 v3 v4 v6 v7) v5) := ⟨i1, i2, (@total_expr_object_3_get_4 v3 v4 v6 v7 (Witness.total v3 rfl) (first (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_get_1 v2).val,v7.val] i3))) d1 (first (rest (rest (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_get_1 v2).val,v7.val] i3)))))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 gextra1 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_3_get_4 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))) v7).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v2 (F.expr_object_4_4 v4 v5 v3 v7) v8) := ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (inputs "expr_object_3_get" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] i3)))))), i2, (repair_get_child v0 v3 v4 v5 v6 v7 i3 gextra1 g1).2⟩
    have d2 : v8.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_2_4 v2 v3 (@F.propbody_set_2 v8 v7) v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_create_new_function_in_3 v1 v8 v7) v6) := ⟨i1, i2, (@total_spec_create_new_function_in_3 v1 v8 v7 i2 (first (inputs "propbody_set" [v8.val,v7.val] (first (rest (rest (inputs "expr_object_2" [v2.val,v3.val,(@F.propbody_set_2 v8 v7).val,v4.val] i3)))))) (first (rest (inputs "propbody_set" [v8.val,v7.val] (first (rest (rest (inputs "expr_object_2" [v2.val,v3.val,(@F.propbody_set_2 v8 v7).val,v4.val] i3)))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_object_3_set_4 v2 v3 v6 v4) v5) := ⟨i1, i2, (@total_expr_object_3_set_4 v2 v3 v6 v4 (Witness.total v2 rfl) (first (rest (inputs "expr_object_2" [v2.val,v3.val,(@F.propbody_set_2 v8 v7).val,v4.val] i3))) d1 (first (rest (rest (rest (inputs "expr_object_2" [v2.val,v3.val,(@F.propbody_set_2 v8 v7).val,v4.val] i3)))))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 gextra1 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_3_set_4 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))) v7).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v2 (F.expr_object_4_4 v4 v5 v3 v7) v8) := ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (inputs "expr_object_3_set" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] i3)))))), i2, (repair_set_child v0 v3 v4 v5 v6 v7 i3 gextra1 g1).2⟩
    have d2 : v8.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_4_4 v3 v4 v2 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.spec_object_define_own_prop_4 v3 v4 v2 (F.false_0)) v7) := ⟨i1, i2, (@total_spec_object_define_own_prop_4 v3 v4 v2 (@F.false_0) (Witness.total v3 rfl) (first (rest (inputs "expr_object_4" [v3.val,v4.val,v2.val,v5.val] i3))) (first (rest (rest (inputs "expr_object_4" [v3.val,v4.val,v2.val,v5.val] i3)))) (@total_false_0).2).2⟩
    have d1 : v7.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_object_5_3 v3 v5 v7) v6) := ⟨i1, i2, (@total_expr_object_5_3 v3 v5 v7 (Witness.total v3 rfl) (first (rest (rest (rest (inputs "expr_object_4" [v3.val,v4.val,v2.val,v5.val] i3))))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_object_5_3 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v2 (F.expr_object_1_2 v4 v5) v6) := ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 v3).val] (first (rest (rest (inputs "expr_object_5" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val] i3)))))), i2, (@total_expr_object_1_2 v4 v5 (Witness.total v4 rfl) (first (rest (inputs "expr_object_5" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val] i3)))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_member_2 v3 v0)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.expr_access_2 v3 (F.expr_literal_1 (F.literal_string_1 v0))) v4) := ⟨i1, i2, (@total_expr_access_2 v3 (@F.expr_literal_1 (@F.literal_string_1 v0)) (first (inputs "expr_member" [v3.val,v0.val] i3)) (@total_expr_literal_1 (@F.literal_string_1 v0) (@total_literal_string_1 v0 (first (rest (inputs "expr_member" [v3.val,v0.val] i3)))).2).2).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_access_2 v2 v3)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := ⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (inputs "expr_access" [v2.val,v3.val] i3))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_access_1_2 v4 v3) v5) := ⟨i1, i2, (@total_expr_access_1_2 v4 v3 d1 (first (rest (inputs "expr_access" [v2.val,v3.val] i3)))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_access_1_2 (@F.ret_2 .t_value v1 v3) v4).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_expr_get_value_1 v4) v5) := ⟨(first (inputs "ret" [v1.val,v3.val] (first (inputs "expr_access_1" [(@F.ret_2 .t_value v1 v3).val,v4.val] i3)))), i2, (@total_spec_expr_get_value_1 v4 (first (rest (inputs "expr_access_1" [(@F.ret_2 .t_value v1 v3).val,v4.val] i3)))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_access_2_2 v3 v5) v6) := ⟨(first (inputs "ret" [v1.val,v3.val] (first (inputs "expr_access_1" [(@F.ret_2 .t_value v1 v3).val,v4.val] i3)))), i2, (@total_expr_access_2_2 v3 v5 (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "expr_access_1" [(@F.ret_2 .t_value v1 v3).val,v4.val] i3))))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_access_2_2 v3 (@F.ret_2 .t_value v1 v4)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_check_object_coercible_1 v3) v5) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_access_2" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))))), i2, (@total_spec_check_object_coercible_1 v3 (first (inputs "expr_access_2" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_access_3_3 v3 v5 v4) v6) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_access_2" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))))), i2, (@total_expr_access_3_3 v3 v5 v4 (first (inputs "expr_access_2" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3)) d1 (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_access_2" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))))))).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_access_3_3 v3 (@F.out_void_1 v1) v4).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_to_string_1 v4) v5) := ⟨(first (inputs "out_void" [v1.val] (first (rest (inputs "expr_access_3" [v3.val,(@F.out_void_1 v1).val,v4.val] i3))))), i2, (@total_spec_to_string_1 v4 (first (rest (rest (inputs "expr_access_3" [v3.val,(@F.out_void_1 v1).val,v4.val] i3))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_access_4_2 v3 v5) v6) := ⟨(first (inputs "out_void" [v1.val] (first (rest (inputs "expr_access_3" [v3.val,(@F.out_void_1 v1).val,v4.val] i3))))), i2, (@total_expr_access_4_2 v3 v5 (first (inputs "expr_access_3" [v3.val,(@F.out_void_1 v1).val,v4.val] i3)) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  step

theorem transferFamily07 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family07 cfg g xs) : Transfer g xs :=
  Execution.Family07.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 g1 _scope entry _prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_access_4_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v5)) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "expr_access_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))) (@total_res_normal_1 (@F.resvalue_ref_1 v5) (@total_resvalue_ref_1 v5 (transfer g1 (@total_ref_create_value_3 v3 v4 (@F.execution_ctx_strict_1 v2) (first (inputs "expr_access_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "expr_access_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))))))) (by exact (@total_execution_ctx_strict_1 v2 i2 (by rw [widthContext v2 (Stored.contextFits v2 i2)]; decide)).2)).2)).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_new_2 v2 v3)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := ⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (inputs "expr_new" [v2.val,v3.val] i3))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_new_1_2 v4 v3) v5) := ⟨i1, i2, (@total_expr_new_1_2 v4 v3 d1 (first (rest (inputs "expr_new" [v2.val,v3.val] i3)))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_new_1_2 (@F.ret_2 .t_value v1 v4) v3).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_list_expr_1 v3) v5) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (inputs "expr_new_1" [(@F.ret_2 .t_value v1 v4).val,v3.val] i3)))), i2, (@total_spec_list_expr_1 v3 (first (rest (inputs "expr_new_1" [(@F.ret_2 .t_value v1 v4).val,v3.val] i3)))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_new_2_2 v4 v5) v6) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (inputs "expr_new_1" [(@F.ret_2 .t_value v1 v4).val,v3.val] i3)))), i2, (@total_expr_new_2_2 v4 v5 (first (rest (inputs "ret" [v1.val,v4.val] (first (inputs "expr_new_1" [(@F.ret_2 .t_value v1 v4).val,v3.val] i3))))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_new_2_2 v4 (@F.ret_2 (.seq .t_value) v0 v5)).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v2 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨(first (inputs "ret" [v0.val,v5.val] (first (rest (inputs "expr_new_2" [v4.val,(@F.ret_2 (.seq .t_value) v0 v5).val] i3))))), i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 v3 v4 _v5 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have h2 : Inputs (.expr v0 v2 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨(first (rest (inputs "object_method" [(@F.object_construct__0).val,v0.val,v4.val,(@F.None_0 .t_construct).val] (positive g1)))), i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_new_2_2 (@F.value_object_1 v3) (@F.ret_2 (.seq .t_value) v0 v4)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v2 (F.spec_construct_2 v3 v4) v5) := ⟨(first (inputs "ret" [v0.val,v4.val] (first (rest (inputs "expr_new_2" [(@F.value_object_1 v3).val,(@F.ret_2 (.seq .t_value) v0 v4).val] i3))))), i2, (@total_spec_construct_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "ret" [v0.val,v4.val] (first (rest (inputs "expr_new_2" [(@F.value_object_1 v3).val,(@F.ret_2 (.seq .t_value) v0 v4).val] i3))))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_call_2 v2 v3)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 v2 v4) := ⟨i1, i2, (first (inputs "expr_call" [v2.val,v3.val] i3))⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.expr v0 v1 (F.expr_call_1_3 v4 (F.is_syntactic_eval_1 v2) v3) v5) := ⟨i1, i2, (@total_expr_call_1_3 v4 (@F.is_syntactic_eval_1 v2) v3 d1 (@total_is_syntactic_eval_1 v2 (first (inputs "expr_call" [v2.val,v3.val] i3))).2 (first (rest (inputs "expr_call" [v2.val,v3.val] i3)))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_call_1_3 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_get_value_1 v3) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] i3)))), i2, (@total_spec_get_value_1 v3 (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] i3)))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_call_2_4 v3 v4 v5 v6) v7) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] i3)))), i2, (@total_expr_call_2_4 (@F.res_normal_1 v3) v4 v5 v6 (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] i3))))) (first (rest (inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] i3))) (first (rest (rest (inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] i3)))) d1).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_call_2_4 (@F.res_normal_1 v3) v6 v5 (@F.ret_2 .t_value v1 v4)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_list_expr_1 v5) v7) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (rest (rest (inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] i3))))))), i2, (@total_spec_list_expr_1 v5 (first (rest (rest (inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] i3))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_call_3_4 v3 v4 v6 v7) v8) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (rest (rest (inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] i3))))))), i2, (@total_expr_call_3_4 (@F.res_normal_1 v3) v4 v6 v7 (first (inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] i3)) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (rest (rest (inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] i3)))))))) (first (rest (inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] i3))) d1).2⟩
    have d2 : v8.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_call_3_4 (@F.res_normal_1 v4) v5 v6 (@F.ret_2 (.seq .t_value) v1 v7)).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨(first (inputs "ret" [v1.val,v7.val] (first (rest (rest (rest (inputs "expr_call_3" [(@F.res_normal_1 v4).val,v5.val,v6.val,(@F.ret_2 (.seq .t_value) v1 v7).val] i3))))))), i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩
    have d2 : v3.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 g1 _scope entry prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.expr_call_3_4 (@F.res_normal_1 v5) (@F.value_object_1 v0) v6 (@F.ret_2 (.seq .t_value) v2 v7)).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v2 v3 (F.expr_call_4_4 v5 v0 v6 v7) v4) := ⟨(first (inputs "is_callable" [v2.val,(@F.value_object_1 v0).val] (positive g1))), i2, (@total_expr_call_4_4 (@F.res_normal_1 v5) v0 v6 v7 (first (inputs "expr_call_3" [(@F.res_normal_1 v5).val,(@F.value_object_1 v0).val,v6.val,(@F.ret_2 (.seq .t_value) v2 v7).val] i3)) (Witness.total v0 rfl) (first (rest (rest (inputs "expr_call_3" [(@F.res_normal_1 v5).val,(@F.value_object_1 v0).val,v6.val,(@F.ret_2 (.seq .t_value) v2 v7).val] i3)))) (first (rest (inputs "ret" [v2.val,v7.val] (first (rest (rest (rest (inputs "expr_call_3" [(@F.res_normal_1 v5).val,(@F.value_object_1 v0).val,v6.val,(@F.ret_2 (.seq .t_value) v2 v7).val] i3))))))))).2⟩
    have d2 : v4.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 g2 _scope entry prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_call_4_4 (@F.res_normal_1 (@F.resvalue_ref_1 v4)) v5 v6 v7).val.ok = true := entry.2.2
    have h3 : Inputs (.expr v1 v2 (F.expr_call_5_4 v5 v6 v7 (F.out_ter_2 v1 v0)) v3) := ⟨i1, i2, (@total_expr_call_5_4 v5 v6 v7 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v0))) (Witness.total v5 rfl) (first (rest (rest (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_ref_1 v4)).val,v5.val,v6.val,v7.val] i3)))) (first (rest (rest (rest (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_ref_1 v4)).val,v5.val,v6.val,v7.val] i3))))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v0)) i1 (@total_res_normal_1 (@F.resvalue_value_1 v0) (@total_resvalue_value_1 v0 (first (rest (inputs "ref_is_value" [v4.val,v0.val] (positive g2))))).2).2).2).2⟩
    have d3 : v3.val.ok = true := head prior h3
    exact ⟨d3, oneReady h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _scope entry prior => by
    have i1 : v2.val.ok = true := entry.1
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.expr_call_4_4 (@F.res_normal_1 (@F.resvalue_ref_1 v5)) v6 v7 v8).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v2 v3 (F.spec_env_record_implicit_this_value_1 v0) v1) := ⟨i1, i2, (@total_spec_env_record_implicit_this_value_1 v0 (Witness.total v0 rfl)).2⟩
    have d2 : v1.val.ok = true := head prior h2
    have h3 : Inputs (.expr v2 v3 (F.expr_call_5_4 v6 v7 v8 v1) v4) := ⟨i1, i2, (@total_expr_call_5_4 v6 v7 v8 v1 (Witness.total v6 rfl) (first (rest (rest (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_ref_1 v5)).val,v6.val,v7.val,v8.val] i3)))) (first (rest (rest (rest (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_ref_1 v5)).val,v6.val,v7.val,v8.val] i3))))) d2).2⟩
    have d3 : v4.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_call_4_4 (@F.res_normal_1 (@F.resvalue_value_1 v2)) v3 v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v1 (F.expr_call_5_4 v3 v4 v5 (F.out_ter_2 v0 (F.undef_0))) v6) := ⟨i1, i2, (@total_expr_call_5_4 v3 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))) (Witness.total v3 rfl) (first (rest (rest (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_value_1 v2)).val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "expr_call_4" [(@F.res_normal_1 (@F.resvalue_value_1 v2)).val,v3.val,v4.val,v5.val] i3))))) (@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2).2).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_call_5_4 (show E .t_object_loc from (@F.prealloc_global_eval_0)) v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_call_global_eval_2 v3 v4) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (rest (inputs "expr_call_5" [(show E .t_object_loc from (@F.prealloc_global_eval_0)).val,v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))))), i2, (@total_spec_call_global_eval_2 v3 v4 (first (rest (inputs "expr_call_5" [(show E .t_object_loc from (@F.prealloc_global_eval_0)).val,v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))) (first (rest (rest (inputs "expr_call_5" [(show E .t_object_loc from (@F.prealloc_global_eval_0)).val,v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_call_5_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)))).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v1 v2 (F.spec_call_3 v3 v6 v5) v7) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "expr_call_5" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))))), i2, (@total_spec_call_3 v3 v6 v5 (Witness.total v3 rfl) (first (inputs "resvalue_value" [v6.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v6).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "expr_call_5" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3)))))))))))) (first (rest (rest (inputs "expr_call_5" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_function_3 (@F.None_0 .t_string) v2 v3)).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 (F.spec_creating_function_object_4 v2 v3 v4 (F.funcbody_is_strict_1 v3)) v5) := ⟨i1, i2, (@total_spec_creating_function_object_4 v2 v3 v4 (@F.funcbody_is_strict_1 v3) (first (rest (inputs "expr_function" [(@F.None_0 .t_string).val,v2.val,v3.val] i3))) (first (rest (rest (inputs "expr_function" [(@F.None_0 .t_string).val,v2.val,v3.val] i3)))) (transfer g1 (by exact (@total_execution_ctx_lexical_env_1 v1 i2 (by rw [widthContext v1 (Stored.contextFits v1 i2)]; decide)).2)) (Stored.readBodyStrict v3 (first (rest (rest (inputs "expr_function" [(@F.None_0 .t_string).val,v2.val,v3.val] i3))))).2).2⟩
    have d2 : v5.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 _v3 v4 v5 v6 v7 v8 v9 v10 v11 g1 _g2 g3 _scope entry prior => by
    have i1 : v6.val.ok = true := entry.1
    have i2 : v7.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_function_3 (@F.Some_1 .t_string v8) v9 v10)).val.ok = true := entry.2.2
    have h4 : Inputs (.expr v1 v7 (F.spec_env_record_create_immutable_binding_2 v2 v8) v5) := ⟨(first (inputs "env_record_binds" [v1.val,v2.val,v4.val] (positive g3))), i2, (@total_spec_env_record_create_immutable_binding_2 v2 v8 (Witness.total v2 rfl) (first (inputs "Some" [v8.val] (first (inputs "expr_function" [(@F.Some_1 .t_string v8).val,v9.val,v10.val] i3))))).2⟩
    have d4 : v5.val.ok = true := head prior h4
    have h5 : Inputs (.expr v1 v7 (F.expr_function_1_6 v8 v9 v10 v2 v0 v5) v11) := ⟨(first (inputs "env_record_binds" [v1.val,v2.val,v4.val] (positive g3))), i2, (@total_expr_function_1_6 v8 v9 v10 v2 v0 v5 (first (inputs "Some" [v8.val] (first (inputs "expr_function" [(@F.Some_1 .t_string v8).val,v9.val,v10.val] i3)))) (first (rest (inputs "expr_function" [(@F.Some_1 .t_string v8).val,v9.val,v10.val] i3))) (first (rest (rest (inputs "expr_function" [(@F.Some_1 .t_string v8).val,v9.val,v10.val] i3)))) (Witness.total v2 rfl) (first (inputs "," [v0.val,v1.val] (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v6 (Stored.stateFits v6 i1); exact (@total_lexical_env_alloc_decl_2 v6 (@F.execution_ctx_lexical_env_1 v7) i1 (by exact (@total_execution_ctx_lexical_env_1 v7 i2 (by rw [widthContext v7 (Stored.contextFits v7 i2)]; decide)).2) (by rw [widthState v6 (Stored.stateFits v6 i1)]; decide) w_0_0 w_0_1).2)))) d4).2⟩
    have d5 : v11.val.ok = true := second prior h5
    exact ⟨d5, twoReady h4 h5⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.expr_function_1_6 v4 v5 v6 v7 v8 (@F.out_void_1 v2)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v2 v3 (F.spec_creating_function_object_4 v5 v6 v8 (F.funcbody_is_strict_1 v6)) v0) := ⟨(first (inputs "out_void" [v2.val] (first (rest (rest (rest (rest (rest (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] i3))))))))), i2, (@total_spec_creating_function_object_4 v5 v6 v8 (@F.funcbody_is_strict_1 v6) (first (rest (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] i3))) (first (rest (rest (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] i3)))) (first (rest (rest (rest (rest (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] i3)))))) (Stored.readBodyStrict v6 (first (rest (rest (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] i3))))).2).2⟩
    have d1 : v0.val.ok = true := head prior h1
    have h2 : Inputs (.expr v2 v3 (F.expr_function_2_3 v4 v7 v0) v9) := ⟨(first (inputs "out_void" [v2.val] (first (rest (rest (rest (rest (rest (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] i3))))))))), i2, (@total_expr_function_2_3 v4 v7 v0 (first (inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] i3)) (Witness.total v7 rfl) d1).2⟩
    have d2 : v9.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.expr_function_2_3 v4 v5 (@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6))))).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v2 v3 (F.spec_env_record_initialize_immutable_binding_3 v5 v4 v6) v0) := ⟨(first (inputs "out_ter" [v2.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6))).val] (first (rest (rest (inputs "expr_function_2" [v4.val,v5.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6)))).val] i3)))))), i2, (@total_spec_env_record_initialize_immutable_binding_3 v5 v4 (@F.value_object_1 v6) (Witness.total v5 rfl) (first (inputs "expr_function_2" [v4.val,v5.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6)))).val] i3)) (@total_value_object_1 v6 (Witness.total v6 rfl)).2).2⟩
    have d1 : v0.val.ok = true := head prior h1
    have h2 : Inputs (.expr v2 v3 (F.expr_function_3_2 v6 v0) v7) := ⟨(first (inputs "out_ter" [v2.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6))).val] (first (rest (rest (inputs "expr_function_2" [v4.val,v5.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6)))).val] i3)))))), i2, (@total_expr_function_3_2 v6 v0 (Witness.total v6 rfl) d1).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.expr_function_3_2 v3 (@F.out_void_1 v1)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "out_void" [v1.val] (first (rest (inputs "expr_function_3" [v3.val,(@F.out_void_1 v1).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_unary_op_2 v2 v3)).val.ok = true := entry.2.2
    have h2 : Inputs (.expr v0 v1 v3 v4) := ⟨i1, i2, (first (rest (inputs "expr_unary_op" [v2.val,v3.val] i3)))⟩
    have d2 : v4.val.ok = true := head prior h2
    have h3 : Inputs (.expr v0 v1 (F.expr_prepost_1_2 v2 v4) v5) := ⟨i1, i2, (@total_expr_prepost_1_2 v2 v4 (Witness.total v2 rfl) d2).2⟩
    have d3 : v5.val.ok = true := second prior h3
    exact ⟨d3, twoReady h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_prepost_1_2 v4 (@F.out_ter_2 v1 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v1 v2 (F.spec_get_value_1 v3) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (rest (inputs "expr_prepost_1" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))))), i2, (@total_spec_get_value_1 v3 (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (rest (inputs "expr_prepost_1" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))))))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_prepost_2_3 v4 v3 v5) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (rest (inputs "expr_prepost_1" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))))), i2, (@total_expr_prepost_2_3 v4 (@F.res_normal_1 v3) v5 (Witness.total v4 rfl) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (rest (inputs "expr_prepost_1" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3)))))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_prepost_2_3 v4 (@F.res_normal_1 v3) (@F.ret_2 .t_value v1 v5)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v1 v2 (F.spec_to_number_1 v5) v6) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "expr_prepost_2" [v4.val,(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val] i3)))))), i2, (@total_spec_to_number_1 v5 (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "expr_prepost_2" [v4.val,(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val] i3)))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.expr v1 v2 (F.expr_prepost_3_3 v4 v3 v6) v7) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "expr_prepost_2" [v4.val,(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val] i3)))))), i2, (@total_expr_prepost_3_3 v4 (@F.res_normal_1 v3) v6 (Witness.total v4 rfl) (first (rest (inputs "expr_prepost_2" [v4.val,(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val] i3))) d1).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  step

end JsProof.JSCert.Typed.Total.Site.Visible
