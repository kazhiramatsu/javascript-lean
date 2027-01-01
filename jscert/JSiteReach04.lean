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

theorem transferFamily04 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family04 cfg g xs) : Transfer base g xs :=
  Execution.Family04.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 v1 v2 v3 v4 _v5 v6 v7 v8 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_switch_default_A_1_6 (F.false_0) v2 v3 v4 v6 v7) v8) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_switch_default_A_1_6 (F.false_0) v2 v3 v4 v6 v7) v8) := ⟨origin.1, (.inl (neutral (k:="stat_switch_default_A_1") (xs:=[(@F.false_0).val,v2.val,v3.val,v4.val,v6.val,v7.val]) r945 marker945))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_switch_default_A_1_6 (F.false_0) v2 v3 v4 v6 v7) v8) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_switch_default_A_4_6 v3 v2 v5 v4 v6 v7) v8) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_switch_default_A_4_6 v3 v2 v5 v4 v6 v7) v8) := ⟨origin.1, (.inl (neutral (k:="stat_switch_default_A_4") (xs:=[v3.val,v2.val,v5.val,v4.val,v6.val,v7.val]) r948 marker948))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_switch_default_A_4_6 v3 v2 v5 v4 v6 v7) v8) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_block_1 v4) v2) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_block_1 v4) v2) := ⟨origin.1, (.inl (neutral (k:="stat_block") (xs:=[v4.val]) r904 marker904))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_block_1 v4) v2) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_switch_default_A_5_6 v3 v2 v9 v5 v6 v7) v8) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_switch_default_A_5_6 v3 v2 v9 v5 v6 v7) v8) := ⟨origin.1, (.inl ((node (k:="stat_switch_default_A_5") (xs:=[v3.val,v2.val,v9.val,v5.val,v6.val,v7.val]) r949 marker949 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_switch_default_A_5_6 v3 v2 v9 v5 v6 v7) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 _g1 entry _result origin prior => by
    have i3 : (@F.stat_switch_default_A_5_6 v4 (@F.out_ter_2 v0 (@F.res_normal_1 v5)) v3 v7 v9 v8).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 (@F.res_normal_1 v5) (Site.first (Site.rest (Site.inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] i3)))).mp (availableSlot ((readNode (k:="stat_switch_default_A_5") (xs:=[v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val]) r949 marker949 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] i3))))
    have p2 : Post base (.stat v0 v2 (F.stat_switch_default_A_1_6 (F.true_0) v3 v6 v7 v9 v8) v10) := firstChild prior
    have h2 : Entry base (.stat v0 v2 (F.stat_switch_default_A_1_6 (F.true_0) v3 v6 v7 v9 v8) v10) := ⟨z3, (.inl (neutral (k:="stat_switch_default_A_1") (xs:=[(@F.true_0).val,v3.val,v6.val,v7.val,v9.val,v8.val]) r945 marker945))⟩
    have d2 : Return base (.stat v0 v2 (F.stat_switch_default_A_1_6 (F.true_0) v3 v6 v7 v9 v8) v10) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 v3 v4 v5 v6 v7 v8 _g1 _g2 entry result origin _prior => by
    have i3 : (@F.stat_switch_default_A_5_6 v4 (@F.out_ter_2 v0 v5) v3 v6 v8 v7).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 v5 (Site.first (Site.rest (Site.inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 v5).val,v3.val,v6.val,v8.val,v7.val] i3)))).mp (availableSlot ((readNode (k:="stat_switch_default_A_5") (xs:=[v4.val,(@F.out_ter_2 v0 v5).val,v3.val,v6.val,v8.val,v7.val]) r949 marker949 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 v5).val,v3.val,v6.val,v8.val,v7.val] i3))))
    exact ⟨((Reach.outState v0 (@F.res_overwrite_value_if_empty_2 v4 v5) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_switch_default_5_4 v2 v3 v4 (F.nil_0)) v5) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_switch_default_5_4 v2 v3 v4 (F.nil_0)) v5) := ⟨origin.1, (.inl (neutral (k:="stat_switch_default_5") (xs:=[v2.val,v3.val,v4.val,(@F.nil_0 .t_switchclause).val]) r941 marker941))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_switch_default_5_4 v2 v3 v4 (F.nil_0)) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v9) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v9) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v2.val]) r724 marker724))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v9) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_switch_default_B_2_6 v9 v4 v5 v6 v7 v8) v3) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_switch_default_B_2_6 v9 v4 v5 v6 v7 v8) v3) := ⟨origin.1, (.inl ((node (k:="stat_switch_default_B_2") (xs:=[v9.val,v4.val,v5.val,v6.val,v7.val,v8.val]) r951 marker951 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_switch_default_B_2_6 v9 v4 v5 v6 v7 v8) v3) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 _g1 entry _result origin prior => by
    have i3 : (@F.stat_switch_default_B_2_6 (@F.ret_2 .t_value v0 v5) v4 v6 v7 v9 v8).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.returned v0 v5 (Site.first (Site.inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3))).mp (availableSlot ((readNode (k:="stat_switch_default_B_2") (xs:=[(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val]) r951 marker951 i3) origin.2).1 (Site.first (Site.inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] i3)))
    have p2 : Post base (.stat v0 v2 (F.stat_switch_default_B_3_6 v3 v4 v6 v7 v9 v8) v10) := firstChild prior
    have h2 : Entry base (.stat v0 v2 (F.stat_switch_default_B_3_6 v3 v4 v6 v7 v9 v8) v10) := ⟨z3, (.inl (neutral (k:="stat_switch_default_B_3") (xs:=[v3.val,v4.val,v6.val,v7.val,v9.val,v8.val]) r952 marker952))⟩
    have d2 : Return base (.stat v0 v2 (F.stat_switch_default_B_3_6 v3 v4 v6 v7 v9 v8) v10) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _v5 v6 v7 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_switch_default_B_1_4 v2 v3 v6 v4) v7) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_switch_default_B_1_4 v2 v3 v6 v4) v7) := ⟨origin.1, (.inl (neutral (k:="stat_switch_default_B_1") (xs:=[v2.val,v3.val,v6.val,v4.val]) r950 marker950))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_switch_default_B_1_4 v2 v3 v6 v4) v7) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 _v3 v4 v5 v6 v7 _v8 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_block_1 v4) v2) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_block_1 v4) v2) := ⟨origin.1, (.inl (neutral (k:="stat_block") (xs:=[v4.val]) r904 marker904))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_block_1 v4) v2) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_switch_default_B_4_3 v2 v6 v5) v7) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_switch_default_B_4_3 v2 v6 v5) v7) := ⟨origin.1, (.inl ((node (k:="stat_switch_default_B_4") (xs:=[v2.val,v6.val,v5.val]) r953 marker953 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_switch_default_B_4_3 v2 v6 v5) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.stat_switch_default_B_4_3 (@F.out_ter_2 v0 (@F.res_normal_1 v3)) v5 v4).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 (@F.res_normal_1 v3) (Site.first (Site.inputs "stat_switch_default_B_4" [(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val,v5.val,v4.val] i3))).mp (availableSlot ((readNode (k:="stat_switch_default_B_4") (xs:=[(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val,v5.val,v4.val]) r953 marker953 i3) origin.2).1 (Site.first (Site.inputs "stat_switch_default_B_4" [(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val,v5.val,v4.val] i3)))
    have p1 : Post base (.stat v0 v2 (F.stat_switch_default_7_2 v3 v4) v6) := firstChild prior
    have h1 : Entry base (.stat v0 v2 (F.stat_switch_default_7_2 v3 v4) v6) := ⟨z3, (.inl (neutral (k:="stat_switch_default_7") (xs:=[v3.val,v4.val]) r943 marker943))⟩
    have d1 : Return base (.stat v0 v2 (F.stat_switch_default_7_2 v3 v4) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 _v5 _v6 v7 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_block_1 v4) v3) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_block_1 v4) v3) := ⟨origin.1, (.inl (neutral (k:="stat_block") (xs:=[v4.val]) r904 marker904))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_block_1 v4) v3) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_switch_default_6_2 v3 v7) v2) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_switch_default_6_2 v3 v7) v2) := ⟨origin.1, (.inl ((node (k:="stat_switch_default_6") (xs:=[v3.val,v7.val]) r942 marker942 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_switch_default_6_2 v3 v7) v2) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.stat_switch_default_6_2 (@F.out_ter_2 v0 (@F.res_normal_1 v4)) v5).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 (@F.res_normal_1 v4) (Site.first (Site.inputs "stat_switch_default_6" [(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v5.val] i3))).mp (availableSlot ((readNode (k:="stat_switch_default_6") (xs:=[(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v5.val]) r942 marker942 i3) origin.2).1 (Site.first (Site.inputs "stat_switch_default_6" [(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v5.val] i3)))
    have p1 : Post base (.stat v0 v2 (F.stat_switch_default_7_2 v4 v5) v3) := firstChild prior
    have h1 : Entry base (.stat v0 v2 (F.stat_switch_default_7_2 v4 v5) v3) := ⟨z3, (.inl (neutral (k:="stat_switch_default_7") (xs:=[v4.val,v5.val]) r943 marker943))⟩
    have d1 : Return base (.stat v0 v2 (F.stat_switch_default_7_2 v4 v5) v3) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 v2) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _v7 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_block_1 v2) v5) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_block_1 v2) v5) := ⟨origin.1, (.inl (neutral (k:="stat_block") (xs:=[v2.val]) r904 marker904))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_block_1 v2) v5) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_switch_default_8_3 v3 v5 v6) v4) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_switch_default_8_3 v3 v5 v6) v4) := ⟨origin.1, (.inl ((node (k:="stat_switch_default_8") (xs:=[v3.val,v5.val,v6.val]) r944 marker944 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_switch_default_8_3 v3 v5 v6) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 _g1 entry _result origin prior => by
    have i3 : (@F.stat_switch_default_8_3 v3 (@F.out_ter_2 v0 (@F.res_normal_1 v4)) v6).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 (@F.res_normal_1 v4) (Site.first (Site.rest (Site.inputs "stat_switch_default_8" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v6.val] i3)))).mp (availableSlot ((readNode (k:="stat_switch_default_8") (xs:=[v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v6.val]) r944 marker944 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "stat_switch_default_8" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v6.val] i3))))
    have p2 : Post base (.stat v0 v2 (F.stat_switch_default_7_2 v5 v6) v7) := firstChild prior
    have h2 : Entry base (.stat v0 v2 (F.stat_switch_default_7_2 v5 v6) v7) := ⟨z3, (.inl (neutral (k:="stat_switch_default_7") (xs:=[v5.val,v6.val]) r943 marker943))⟩
    have d2 : Return base (.stat v0 v2 (F.stat_switch_default_7_2 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 v3 v4 v5 _g1 _g2 entry result origin _prior => by
    have i3 : (@F.stat_switch_default_8_3 v5 (@F.out_ter_2 v0 v3) v4).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 v3 (Site.first (Site.rest (Site.inputs "stat_switch_default_8" [v5.val,(@F.out_ter_2 v0 v3).val,v4.val] i3)))).mp (availableSlot ((readNode (k:="stat_switch_default_8") (xs:=[v5.val,(@F.out_ter_2 v0 v3).val,v4.val]) r944 marker944 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "stat_switch_default_8" [v5.val,(@F.out_ter_2 v0 v3).val,v4.val] i3))))
    exact ⟨((Reach.outState v0 (@F.res_overwrite_value_if_empty_2 v5 v3) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 v3 v4) := firstChild prior
    have h1 : Entry base (.stat v0 v1 v3 v4) := ⟨origin.1, (.inl (statement v3 p1.1.2.2))⟩
    have d1 : Return base (.stat v0 v1 v3 v4) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_label_1_2 (F.label_string_1 v2) v4) v5) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_label_1_2 (F.label_string_1 v2) v4) v5) := ⟨origin.1, (.inl ((node (k:="stat_label_1") (xs:=[(@F.label_string_1 v2).val,v4.val]) r935 marker935 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_label_1_2 (F.label_string_1 v2) v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 _v3 v4 _g1 entry result origin _prior => by
    have i3 : (@F.stat_label_1_2 v2 (@F.out_ter_2 v1 v4)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 v4 (Site.first (Site.rest (Site.inputs "stat_label_1" [v2.val,(@F.out_ter_2 v1 v4).val] i3)))).mp (availableSlot ((readNode (k:="stat_label_1") (xs:=[v2.val,(@F.out_ter_2 v1 v4).val]) r935 marker935 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "stat_label_1" [v2.val,(@F.out_ter_2 v1 v4).val] i3))))
    exact ⟨((Reach.outState v1 v4 result).mpr z3), noMore⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 entry result origin _prior => by
    have i3 : (@F.stat_label_1_2 v5 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 v3 (Site.first (Site.rest (Site.inputs "stat_label_1" [v5.val,(@F.out_ter_2 v1 v3).val] i3)))).mp (availableSlot ((readNode (k:="stat_label_1") (xs:=[v5.val,(@F.out_ter_2 v1 v3).val]) r935 marker935 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "stat_label_1" [v5.val,(@F.out_ter_2 v1 v3).val] i3))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 v4) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v2.val]) r724 marker724))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_throw_1_1 v4) v3) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_throw_1_1 v4) v3) := ⟨origin.1, (.inl ((node (k:="stat_throw_1") (xs:=[v4.val]) r961 marker961 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_throw_1_1 v4) v3) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.stat_throw_1_1 (@F.ret_2 .t_value v1 v3)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v3 (Site.first (Site.inputs "stat_throw_1" [(@F.ret_2 .t_value v1 v3).val] i3))).mp (availableSlot ((readNode (k:="stat_throw_1") (xs:=[(@F.ret_2 .t_value v1 v3).val]) r961 marker961 i3) origin.2).1 (Site.first (Site.inputs "stat_throw_1" [(@F.ret_2 .t_value v1 v3).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_throw_1 (@F.resvalue_value_1 v3)) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 v2 v6) := firstChild prior
    have h1 : Entry base (.stat v0 v1 v2 v6) := ⟨origin.1, (.inl (statement v2 p1.1.2.2))⟩
    have d1 : Return base (.stat v0 v1 v2 v6) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_try_1_3 v6 v3 v4) v5) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_try_1_3 v6 v3 v4) v5) := ⟨origin.1, (.inl ((node (k:="stat_try_1") (xs:=[v6.val,v3.val,v4.val]) r963 marker963 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_try_1_3 v6 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry _result origin prior => by
    have i3 : (@F.stat_try_1_3 (@F.out_ter_2 v1 v3) v4 v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 v3 (Site.first (Site.inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val] i3))).mp (availableSlot ((readNode (k:="stat_try_1") (xs:=[(@F.out_ter_2 v1 v3).val,v4.val,v5.val]) r963 marker963 i3) origin.2).1 (Site.first (Site.inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val] i3)))
    have p2 : Post base (.stat v1 v2 (F.stat_try_4_2 v3 v5) v6) := firstChild prior
    have h2 : Entry base (.stat v1 v2 (F.stat_try_4_2 v3 v5) v6) := ⟨z3, (.inl (neutral (k:="stat_try_4") (xs:=[v3.val,v5.val]) r966 marker966))⟩
    have d2 : Return base (.stat v1 v2 (F.stat_try_4_2 v3 v5) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  step

theorem transferFamily05 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family05 cfg g xs) : Transfer base g xs :=
  Execution.Family05.rec (motive := fun g xs _ => Transfer base g xs)
  (fun _v0 v1 v2 v3 v4 v5 _g1 entry _result origin prior => by
    have i3 : (@F.stat_try_1_3 (@F.out_ter_2 v1 v3) (@F.None_0 (.pair .t_string .t_stat)) v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 v3 (Site.first (Site.inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,(@F.None_0 (.pair .t_string .t_stat)).val,v4.val] i3))).mp (availableSlot ((readNode (k:="stat_try_1") (xs:=[(@F.out_ter_2 v1 v3).val,(@F.None_0 (.pair .t_string .t_stat)).val,v4.val]) r963 marker963 i3) origin.2).1 (Site.first (Site.inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,(@F.None_0 (.pair .t_string .t_stat)).val,v4.val] i3)))
    have p2 : Post base (.stat v1 v2 (F.stat_try_4_2 v3 v4) v5) := firstChild prior
    have h2 : Entry base (.stat v1 v2 (F.stat_try_4_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="stat_try_4") (xs:=[v3.val,v4.val]) r966 marker966))⟩
    have d2 : Return base (.stat v1 v2 (F.stat_try_4_2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 _v7 v8 v9 v10 v11 v12 v13 v14 _g1 g2 g3 _g4 _g5 entry _result origin prior => by
    have i2 : v4.val.ok = true := entry.2.1
    have i3 : (@F.stat_try_1_3 (@F.out_ter_2 v2 v10) (@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)) v12).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := (Reach.outState v2 v10 (Site.first (Site.inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3))).mp (availableSlot ((readNode (k:="stat_try_1") (xs:=[(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val]) r963 marker963 i3) origin.2).1 (Site.first (Site.inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))
    have z4 : Retains base v3.val := unpack v6 v3 (@F.lexical_env_alloc_decl_2 v2 v5) g3 (transfer g3 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v2 (Stored.stateFits v2 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3))))); exact (@total_lexical_env_alloc_decl_2 v2 v5 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))) (transfer g2 (by exact (@total_execution_ctx_lexical_env_1 v4 i2 (by rw [widthContext v4 (Stored.contextFits v4 i2)]; decide)).2)) (by rw [widthState v2 (Stored.stateFits v2 (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] i3)))))]; decide) w_0_0 w_0_1).2)) (Reach.declarative v2 v5 z3)
    have p6 : Post base (.expr v3 v4 (F.spec_env_record_create_set_mutable_binding_5 v8 v9 (F.None_0) v0 (F.throw_irrelevant_0)) v13) := firstChild prior
    have h6 : Entry base (.expr v3 v4 (F.spec_env_record_create_set_mutable_binding_5 v8 v9 (F.None_0) v0 (F.throw_irrelevant_0)) v13) := ⟨z4, (.inl (neutral (k:="spec_env_record_create_set_mutable_binding") (xs:=[v8.val,v9.val,(@F.None_0 .t_bool).val,v0.val,(@F.throw_irrelevant_0).val]) r699 marker699))⟩
    have d6 : Return base (.expr v3 v4 (F.spec_env_record_create_set_mutable_binding_5 v8 v9 (F.None_0) v0 (F.throw_irrelevant_0)) v13) := p6.2.2 h6
    have p7 : Post base (.stat v3 v4 (F.stat_try_2_4 v13 v6 v11 v12) v14) := later prior
    have h7 : Entry base (.stat v3 v4 (F.stat_try_2_4 v13 v6 v11 v12) v14) := ⟨z4, (.inl ((node (k:="stat_try_2") (xs:=[v13.val,v6.val,v11.val,v12.val]) r964 marker964 p7.1.2.2).mpr ⟨fun _ => d6, trivial⟩))⟩
    have d7 : Return base (.stat v3 v4 (F.stat_try_2_4 v13 v6 v11 v12) v14) := p7.2.2 h7
    exact ⟨d7, twoMore h6 h7⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.stat_try_2_4 (@F.out_void_1 v2) v3 v4 v5).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := (Reach.outVoid v2 (Site.first (Site.inputs "stat_try_2" [(@F.out_void_1 v2).val,v3.val,v4.val,v5.val] i3))).mp (availableSlot ((readNode (k:="stat_try_2") (xs:=[(@F.out_void_1 v2).val,v3.val,v4.val,v5.val]) r964 marker964 i3) origin.2).1 (Site.first (Site.inputs "stat_try_2" [(@F.out_void_1 v2).val,v3.val,v4.val,v5.val] i3)))
    have p1 : Post base (.stat v2 (F.execution_ctx_with_lex_2 v0 v3) v4 v7) := firstChild prior
    have h1 : Entry base (.stat v2 (F.execution_ctx_with_lex_2 v0 v3) v4 v7) := ⟨z3, (.inl (statement v4 p1.1.2.2))⟩
    have d1 : Return base (.stat v2 (F.execution_ctx_with_lex_2 v0 v3) v4 v7) := p1.2.2 h1
    have p2 : Post base (.stat v2 v0 (F.stat_try_3_2 v7 v5) v6) := later prior
    have h2 : Entry base (.stat v2 v0 (F.stat_try_3_2 v7 v5) v6) := ⟨z3, (.inl ((node (k:="stat_try_3") (xs:=[v7.val,v5.val]) r965 marker965 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v2 v0 (F.stat_try_3_2 v7 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.stat_try_3_2 (@F.out_ter_2 v1 v3) v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 v3 (Site.first (Site.inputs "stat_try_3" [(@F.out_ter_2 v1 v3).val,v4.val] i3))).mp (availableSlot ((readNode (k:="stat_try_3") (xs:=[(@F.out_ter_2 v1 v3).val,v4.val]) r965 marker965 i3) origin.2).1 (Site.first (Site.inputs "stat_try_3" [(@F.out_ter_2 v1 v3).val,v4.val] i3)))
    have p1 : Post base (.stat v1 v2 (F.stat_try_4_2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.stat v1 v2 (F.stat_try_4_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="stat_try_4") (xs:=[v3.val,v4.val]) r966 marker966))⟩
    have d1 : Return base (.stat v1 v2 (F.stat_try_4_2 v3 v4) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 v2 result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 v3 v5) := firstChild prior
    have h1 : Entry base (.stat v0 v1 v3 v5) := ⟨origin.1, (.inl (statement v3 p1.1.2.2))⟩
    have d1 : Return base (.stat v0 v1 v3 v5) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_try_5_2 v2 v5) v4) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_try_5_2 v2 v5) v4) := ⟨origin.1, (.inl ((node (k:="stat_try_5") (xs:=[v2.val,v5.val]) r967 marker967 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_try_5_2 v2 v5) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 entry result origin _prior => by
    have i3 : (@F.stat_try_5_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 v4))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 v4) (Site.first (Site.rest (Site.inputs "stat_try_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val] i3)))).mp (availableSlot ((readNode (k:="stat_try_5") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val]) r967 marker967 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "stat_try_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val] i3))))
    exact ⟨((Reach.outState v1 v3 result).mpr z3), noMore⟩)
  (fun v0 _v1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_empty_0) result).mpr origin.1), noMore⟩)
  (fun _v0 _v1 v2 v3 g1 _g2 _g3 _entry _result origin _prior => by
    exact ⟨(fromAbort origin.2 (OutSelection.expr v2 v3 g1).2.1 (OutSelection.expr v2 v3 g1).2.2), noMore⟩)
  (fun v0 _v1 v2 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 v2)) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_identifier_resolution_2 v1 v2) v3) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_identifier_resolution_2 v1 v2) v3) := ⟨origin.1, (.inl (Reach.identifier v1 v2 p1.1.2.2))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_identifier_resolution_2 v1 v2) v3) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_identifier_1_1 v3) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_identifier_1_1 v3) v4) := ⟨origin.1, (.inl ((node (k:="expr_identifier_1") (xs:=[v3.val]) r250 marker250 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_identifier_1_1 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.expr_identifier_1_1 (@F.ret_2 .t_ref v1 v3)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v3 (Site.first (Site.inputs "expr_identifier_1" [(@F.ret_2 .t_ref v1 v3).val] i3))).mp (availableSlot ((readNode (k:="expr_identifier_1") (xs:=[(@F.ret_2 .t_ref v1 v3).val]) r250 marker250 i3) origin.2).1 (Site.first (Site.inputs "expr_identifier_1" [(@F.ret_2 .t_ref v1 v3).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)) result).mpr z3), noMore⟩)
  (fun v0 _v1 _v2 v3 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_array_0) (F.nil_0)) v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_array_0) (F.nil_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_array_0).val,(@F.nil_0 .t_value).val]) r666 marker666))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_array_0) (F.nil_0)) v3) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_array_0_2 v3 v2) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_array_0_2 v3 v2) v4) := ⟨origin.1, (.inl ((node (k:="expr_array_0") (xs:=[v3.val,v2.val]) r200 marker200 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_array_0_2 v3 v2) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.expr_array_0_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (Site.first (Site.inputs "expr_array_0" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3))).mp (availableSlot ((readNode (k:="expr_array_0") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val]) r200 marker200 i3) origin.2).1 (Site.first (Site.inputs "expr_array_0" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))
    have p1 : Post base (.expr v1 v2 (F.expr_array_1_2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.expr_array_1_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="expr_array_1") (xs:=[v3.val,v4.val]) r201 marker201))⟩
    have d1 : Return base (.expr v1 v2 (F.expr_array_1_2 v3 v4) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 _v3 v4 v5 _v6 v7 _g1 _g2 _g3 _g4 _entry _result origin prior => by
    have p5 : Post base (.expr v0 v1 (F.expr_array_2_3 v2 v5 v7) v4) := firstChild prior
    have h5 : Entry base (.expr v0 v1 (F.expr_array_2_3 v2 v5 v7) v4) := ⟨origin.1, (.inl (neutral (k:="expr_array_2") (xs:=[v2.val,v5.val,v7.val]) r202 marker202))⟩
    have d5 : Return base (.expr v0 v1 (F.expr_array_2_3 v2 v5 v7) v4) := p5.2.2 h5
    exact ⟨d5, oneMore h5⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.expr_array_3_3 v2 v3 (F.sym44)) v5) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.expr_array_3_3 v2 v3 (F.sym44)) v5) := ⟨origin.1, (.inl (neutral (k:="expr_array_3") (xs:=[v2.val,v3.val,(@F.sym44).val]) r203 marker203))⟩
    have d1 : Return base (.expr v0 v1 (F.expr_array_3_3 v2 v3 (F.sym44)) v5) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_array_add_length_3 v2 v4 v5) v6) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_array_add_length_3 v2 v4 v5) v6) := ⟨origin.1, (.inl ((node (k:="expr_array_add_length") (xs:=[v2.val,v4.val,v5.val]) r209 marker209 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_array_add_length_3 v2 v4 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 _v3 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 _v3 v4 _v5 v6 v7 _v8 _g1 _g2 _g3 _g4 _entry _result origin prior => by
    have p5 : Post base (.expr v0 v1 (F.expr_array_3_3 v2 v6 v7) v4) := firstChild prior
    have h5 : Entry base (.expr v0 v1 (F.expr_array_3_3 v2 v6 v7) v4) := ⟨origin.1, (.inl (neutral (k:="expr_array_3") (xs:=[v2.val,v6.val,v7.val]) r203 marker203))⟩
    have d5 : Return base (.expr v0 v1 (F.expr_array_3_3 v2 v6 v7) v4) := p5.2.2 h5
    exact ⟨d5, oneMore h5⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_1 v6) v3) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_1 v6) v3) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v6.val]) r724 marker724))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_1 v6) v3) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_array_3_1_4 v2 v3 v5 v7) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_array_3_1_4 v2 v3 v5 v7) v4) := ⟨origin.1, (.inl ((node (k:="expr_array_3_1") (xs:=[v2.val,v3.val,v5.val,v7.val]) r204 marker204 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_array_3_1_4 v2 v3 v5 v7) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry _result origin prior => by
    have i3 : (@F.expr_array_3_1_4 v3 (@F.ret_2 .t_value v1 v4) v7 v8).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v4 (Site.first (Site.rest (Site.inputs "expr_array_3_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val] i3)))).mp (availableSlot ((readNode (k:="expr_array_3_1") (xs:=[v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val]) r204 marker204 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_array_3_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val] i3))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v5) := ⟨z3, (.inl (neutral (k:="spec_object_get") (xs:=[v3.val,(@F.lit27).val]) r828 marker828))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v5) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_array_3_2_5 v3 v4 v5 v7 v8) v6) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_array_3_2_5 v3 v4 v5 v7 v8) v6) := ⟨z3, (.inl ((node (k:="expr_array_3_2") (xs:=[v3.val,v4.val,v5.val,v7.val,v8.val]) r205 marker205 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_array_3_2_5 v3 v4 v5 v7 v8) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.expr_array_3_2_5 v3 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v7 v8).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.rest (Site.rest (Site.inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] i3))))).mp (availableSlot ((readNode (k:="expr_array_3_2") (xs:=[v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val]) r205 marker205 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] i3)))))
    have p1 : Post base (.spec v0 v2 (F.spec_to_uint32_1 v4) v6) := firstChild prior
    have h1 : Entry base (.spec v0 v2 (F.spec_to_uint32_1 v4) v6) := ⟨z3, (.inl (neutral (k:="spec_to_uint32") (xs:=[v4.val]) r901 marker901))⟩
    have d1 : Return base (.spec v0 v2 (F.spec_to_uint32_1 v4) v6) := p1.2.2 h1
    have p2 : Post base (.expr v0 v2 (F.expr_array_3_3_5 v3 v5 v6 v7 v8) v9) := later prior
    have h2 : Entry base (.expr v0 v2 (F.expr_array_3_3_5 v3 v5 v6 v7 v8) v9) := ⟨z3, (.inl ((node (k:="expr_array_3_3") (xs:=[v3.val,v5.val,v6.val,v7.val,v8.val]) r206 marker206 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v2 (F.expr_array_3_3_5 v3 v5 v6 v7 v8) v9) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.expr_array_3_3_5 v3 v4 (@F.ret_2 .t_int v0 v5) v6 v7).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.returned v0 v5 (Site.first (Site.rest (Site.rest (Site.inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] i3))))).mp (availableSlot ((readNode (k:="expr_array_3_3") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val]) r206 marker206 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] i3)))))
    have p1 : Post base (.expr v0 v2 (F.spec_to_string_1 (F.JsNumber_of_int_1 (F.sym40 v5 v7))) v8) := firstChild prior
    have h1 : Entry base (.expr v0 v2 (F.spec_to_string_1 (F.JsNumber_of_int_1 (F.sym40 v5 v7))) v8) := ⟨z3, (.inl (neutral (k:="spec_to_string") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7)))).val]) r898 marker898))⟩
    have d1 : Return base (.expr v0 v2 (F.spec_to_string_1 (F.JsNumber_of_int_1 (F.sym40 v5 v7))) v8) := p1.2.2 h1
    have p2 : Post base (.expr v0 v2 (F.expr_array_3_4_4 v3 v4 v8 v6) v9) := later prior
    have h2 : Entry base (.expr v0 v2 (F.expr_array_3_4_4 v3 v4 v8 v6) v9) := ⟨z3, (.inl ((node (k:="expr_array_3_4") (xs:=[v3.val,v4.val,v8.val,v6.val]) r207 marker207 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v2 (F.expr_array_3_4_4 v3 v4 v8 v6) v9) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 entry _result origin prior => by
    have i3 : (@F.expr_array_3_4_4 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))) v6).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) (Site.first (Site.rest (Site.rest (Site.inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3))))).mp (availableSlot ((readNode (k:="expr_array_3_4") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val]) r207 marker207 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] i3)))))
    have p2 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 v5 v9 (F.false_0)) v7) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 v5 v9 (F.false_0)) v7) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v3.val,v5.val,v9.val,(@F.false_0).val]) r788 marker788))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 v5 v9 (F.false_0)) v7) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.expr_array_3_5_3 v3 v7 v6) v8) := later prior
    have h3 : Entry base (.expr v1 v2 (F.expr_array_3_5_3 v3 v7 v6) v8) := ⟨z3, (.inl ((node (k:="expr_array_3_5") (xs:=[v3.val,v7.val,v6.val]) r208 marker208 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.expr_array_3_5_3 v3 v7 v6) v8) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  step

end JsProof.JSCert.Typed.Reach
