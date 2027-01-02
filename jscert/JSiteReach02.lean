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

theorem transferFamily02 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family02 cfg g xs) : Transfer base g xs :=
  Execution.Family02.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.stat v0 v1 (F.stat_while_6_5 v2 v3 v4 v5 v6) v7) := firstChild prior
    have h2 : Entry base (.stat v0 v1 (F.stat_while_6_5 v2 v3 v4 v5 v6) v7) := ⟨origin.1, (.inl (neutral (k:="stat_while_6") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r980 marker980))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_while_6_5 v2 v3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 _v4 _v5 v6 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 v6 result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.stat v0 v1 (F.stat_while_1_4 v2 v3 v4 v5) v7) := firstChild prior
    have h2 : Entry base (.stat v0 v1 (F.stat_while_1_4 v2 v3 v4 v5) v7) := ⟨origin.1, (.inl (neutral (k:="stat_while_1") (xs:=[v2.val,v3.val,v4.val,v5.val]) r975 marker975))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_while_1_4 v2 v3 v4 v5) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_for_2_5 v2 (F.resvalue_empty_0) v3 v4 v5) v6) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_for_2_5 v2 (F.resvalue_empty_0) v3 v4 v5) v6) := ⟨origin.1, (.inl (neutral (k:="stat_for_2") (xs:=[v2.val,(@F.resvalue_empty_0).val,v3.val,v4.val,v5.val]) r922 marker922))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_for_2_5 v2 (F.resvalue_empty_0) v3 v4 v5) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_1 v3) v8) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_1 v3) v8) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v3.val]) r724 marker724))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_1 v3) v8) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_for_1_5 v2 v8 v4 v5 v6) v7) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_for_1_5 v2 v8 v4 v5 v6) v7) := ⟨origin.1, (.inl ((node (k:="stat_for_1") (xs:=[v2.val,v8.val,v4.val,v5.val,v6.val]) r921 marker921 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_for_1_5 v2 v8 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry _result origin prior => by
    have i3 : (@F.stat_for_1_5 v3 (@F.ret_2 .t_value v1 v4) v5 v6 v7).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v4 (Site.first (Site.rest (Site.inputs "stat_for_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] i3)))).mp (availableSlot ((readNode (k:="stat_for_1") (xs:=[v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val]) r921 marker921 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "stat_for_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] i3))))
    have p1 : Post base (.stat v1 v2 (F.stat_for_2_5 v3 (F.resvalue_empty_0) v5 v6 v7) v8) := firstChild prior
    have h1 : Entry base (.stat v1 v2 (F.stat_for_2_5 v3 (F.resvalue_empty_0) v5 v6 v7) v8) := ⟨z3, (.inl (neutral (k:="stat_for_2") (xs:=[v3.val,(@F.resvalue_empty_0).val,v5.val,v6.val,v7.val]) r922 marker922))⟩
    have d1 : Return base (.stat v1 v2 (F.stat_for_2_5 v3 (F.resvalue_empty_0) v5 v6 v7) v8) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_for_4_5 v2 v3 (F.None_0) v4 v5) v6) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_for_4_5 v2 v3 (F.None_0) v4 v5) v6) := ⟨origin.1, (.inl (neutral (k:="stat_for_4") (xs:=[v2.val,v3.val,(@F.None_0 .t_expr).val,v4.val,v5.val]) r924 marker924))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_for_4_5 v2 v3 (F.None_0) v4 v5) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v4) v8) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v4) v8) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value_conv") (xs:=[(@F.spec_to_boolean_0).val,v4.val]) r726 marker726))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v4) v8) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_for_3_6 v2 v3 v4 v8 v5 v6) v7) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_for_3_6 v2 v3 v4 v8 v5 v6) v7) := ⟨origin.1, (.inl ((node (k:="stat_for_3") (xs:=[v2.val,v3.val,v4.val,v8.val,v5.val,v6.val]) r923 marker923 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_for_3_6 v2 v3 v4 v8 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 v7 entry result origin _prior => by
    have i3 : (@F.stat_for_3_6 v3 v4 v5 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) v6 v7).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.value v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v6.val,v7.val] i3)))))).mp (availableSlot ((readNode (k:="stat_for_3") (xs:=[v3.val,v4.val,v5.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v6.val,v7.val]) r923 marker923 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v6.val,v7.val] i3))))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 v4) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 entry _result origin prior => by
    have i3 : (@F.stat_for_3_6 v3 v4 v5 (@F.vret_2 v1 v6) v7 v8).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.value v1 v6 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] i3)))))).mp (availableSlot ((readNode (k:="stat_for_3") (xs:=[v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val]) r923 marker923 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] i3))))))
    have p2 : Post base (.stat v1 v2 (F.stat_for_4_5 v3 v4 (F.Some_1 v5) v7 v8) v9) := firstChild prior
    have h2 : Entry base (.stat v1 v2 (F.stat_for_4_5 v3 v4 (F.Some_1 v5) v7 v8) v9) := ⟨z3, (.inl (neutral (k:="stat_for_4") (xs:=[v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v7.val,v8.val]) r924 marker924))⟩
    have d2 : Return base (.stat v1 v2 (F.stat_for_4_5 v3 v4 (F.Some_1 v5) v7 v8) v9) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 v6 v8) := firstChild prior
    have h1 : Entry base (.stat v0 v1 v6 v8) := ⟨origin.1, (.inl (statement v6 p1.1.2.2))⟩
    have d1 : Return base (.stat v0 v1 v6 v8) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_for_5_6 v2 v3 v4 v8 v5 v6) v7) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_for_5_6 v2 v3 v4 v8 v5 v6) v7) := ⟨origin.1, (.inl ((node (k:="stat_for_5") (xs:=[v2.val,v3.val,v4.val,v8.val,v5.val,v6.val]) r925 marker925 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_for_5_6 v2 v3 v4 v8 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 _g1 entry _result origin prior => by
    have i3 : (@F.stat_for_5_6 v3 v4 v7 (@F.out_ter_2 v1 v6) v8 v9).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 v6 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3)))))).mp (availableSlot ((readNode (k:="stat_for_5") (xs:=[v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val]) r925 marker925 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3))))))
    have p2 : Post base (.stat v1 v2 (F.stat_for_6_6 v3 v5 v7 v8 v9 v6) v10) := firstChild prior
    have h2 : Entry base (.stat v1 v2 (F.stat_for_6_6 v3 v5 v7 v8 v9 v6) v10) := ⟨z3, (.inl (neutral (k:="stat_for_6") (xs:=[v3.val,v5.val,v7.val,v8.val,v9.val,v6.val]) r926 marker926))⟩
    have d2 : Return base (.stat v1 v2 (F.stat_for_6_6 v3 v5 v7 v8 v9 v6) v10) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 v3 _v4 _v5 _v6 _v7 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 v3) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _entry _result origin prior => by
    have p2 : Post base (.stat v0 v1 (F.stat_for_7_6 v2 v3 v5 v6 v7 v4) v8) := firstChild prior
    have h2 : Entry base (.stat v0 v1 (F.stat_for_7_6 v2 v3 v5 v6 v7 v4) v8) := ⟨origin.1, (.inl (neutral (k:="stat_for_7") (xs:=[v2.val,v3.val,v5.val,v6.val,v7.val,v4.val]) r927 marker927))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_for_7_6 v2 v3 v5 v6 v7 v4) v8) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 v4 _v5 _v6 _v7 _g1 _g2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 v4 result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 _v4 v5 v6 v7 v8 _g1 _entry _result origin prior => by
    have p2 : Post base (.stat v0 v1 (F.stat_for_8_5 v2 v3 v5 v6 v7) v8) := firstChild prior
    have h2 : Entry base (.stat v0 v1 (F.stat_for_8_5 v2 v3 v5 v6 v7) v8) := ⟨origin.1, (.inl (neutral (k:="stat_for_8") (xs:=[v2.val,v3.val,v5.val,v6.val,v7.val]) r928 marker928))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_for_8_5 v2 v3 v5 v6 v7) v8) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_for_2_5 v2 v3 v4 (F.None_0) v5) v6) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_for_2_5 v2 v3 v4 (F.None_0) v5) v6) := ⟨origin.1, (.inl (neutral (k:="stat_for_2") (xs:=[v2.val,v3.val,v4.val,(@F.None_0 .t_expr).val,v5.val]) r922 marker922))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_for_2_5 v2 v3 v4 (F.None_0) v5) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_1 v5) v8) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_1 v5) v8) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v5.val]) r724 marker724))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_1 v5) v8) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_for_9_6 v2 v3 v4 v5 v8 v6) v7) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_for_9_6 v2 v3 v4 v5 v8 v6) v7) := ⟨origin.1, (.inl ((node (k:="stat_for_9") (xs:=[v2.val,v3.val,v4.val,v5.val,v8.val,v6.val]) r929 marker929 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_for_9_6 v2 v3 v4 v5 v8 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.stat_for_9_6 v3 v4 v6 v7 (@F.vret_2 v1 v5) v8).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.value v1 v5 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] i3))))))).mp (availableSlot ((readNode (k:="stat_for_9") (xs:=[v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val]) r929 marker929 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] i3)))))))
    have p1 : Post base (.stat v1 v2 (F.stat_for_2_5 v3 v4 v6 (F.Some_1 v7) v8) v9) := firstChild prior
    have h1 : Entry base (.stat v1 v2 (F.stat_for_2_5 v3 v4 v6 (F.Some_1 v7) v8) v9) := ⟨z3, (.inl (neutral (k:="stat_for_2") (xs:=[v3.val,v4.val,v6.val,(@F.Some_1 .t_expr v7).val,v8.val]) r922 marker922))⟩
    have d1 : Return base (.stat v1 v2 (F.stat_for_2_5 v3 v4 v6 (F.Some_1 v7) v8) v9) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_var_decl_1 v3) v8) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_var_decl_1 v3) v8) := ⟨origin.1, (.inl (neutral (k:="stat_var_decl") (xs:=[v3.val]) r968 marker968))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_var_decl_1 v3) v8) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_for_var_1_5 v8 v2 v4 v5 v6) v7) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_for_var_1_5 v8 v2 v4 v5 v6) v7) := ⟨origin.1, (.inl ((node (k:="stat_for_var_1") (xs:=[v8.val,v2.val,v4.val,v5.val,v6.val]) r931 marker931 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_for_var_1_5 v8 v2 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _gextra1 entry _result origin prior => by
    have i3 : (@F.stat_for_var_1_5 (@F.out_ter_2 v1 v3) v4 v5 v6 v7).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 v3 (Site.first (Site.inputs "stat_for_var_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] i3))).mp (availableSlot ((readNode (k:="stat_for_var_1") (xs:=[(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val]) r931 marker931 i3) origin.2).1 (Site.first (Site.inputs "stat_for_var_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] i3)))
    have p1 : Post base (.stat v1 v2 (F.stat_for_2_5 v4 (F.resvalue_empty_0) v5 v6 v7) v8) := firstChild prior
    have h1 : Entry base (.stat v1 v2 (F.stat_for_2_5 v4 (F.resvalue_empty_0) v5 v6 v7) v8) := ⟨z3, (.inl (neutral (k:="stat_for_2") (xs:=[v4.val,(@F.resvalue_empty_0).val,v5.val,v6.val,v7.val]) r922 marker922))⟩
    have d1 : Return base (.stat v1 v2 (F.stat_for_2_5 v4 (F.resvalue_empty_0) v5 v6 v7) v8) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_continue_1 v2) result).mpr origin.1), noMore⟩)
  (fun v0 _v1 v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_break_1 v2) result).mpr origin.1), noMore⟩)
  (fun v0 _v1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_return_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) result).mpr origin.1), noMore⟩)
  step

theorem transferFamily03 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family03 cfg g xs) : Transfer base g xs :=
  Execution.Family03.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v2.val]) r724 marker724))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_return_1_1 v4) v3) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_return_1_1 v4) v3) := ⟨origin.1, (.inl ((node (k:="stat_return_1") (xs:=[v4.val]) r937 marker937 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_return_1_1 v4) v3) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.stat_return_1_1 (@F.ret_2 .t_value v1 v3)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v3 (Site.first (Site.inputs "stat_return_1" [(@F.ret_2 .t_value v1 v3).val] i3))).mp (availableSlot ((readNode (k:="stat_return_1") (xs:=[(@F.ret_2 .t_value v1 v3).val]) r937 marker937 i3) origin.2).1 (Site.first (Site.inputs "stat_return_1" [(@F.ret_2 .t_value v1 v3).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_return_1 (@F.resvalue_value_1 v3)) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_object_0) v2) v4) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_object_0) v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value_conv") (xs:=[(@F.spec_to_object_0).val,v2.val]) r726 marker726))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_object_0) v2) v4) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_with_1_2 v3 v4) v5) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_with_1_2 v3 v4) v5) := ⟨origin.1, (.inl ((node (k:="stat_with_1") (xs:=[v3.val,v4.val]) r982 marker982 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_with_1_2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 g2 _g3 entry _result origin prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.stat_with_1_2 v4 (@F.vret_2 v1 (@F.value_object_1 v5))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.value v1 (@F.value_object_1 v5) (Site.first (Site.rest (Site.inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3)))).mp (availableSlot ((readNode (k:="stat_with_1") (xs:=[v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val]) r982 marker982 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3))))
    have z4 : Retains base v2.val := unpack v8 v2 (@F.lexical_env_alloc_object_4 v1 v7 v5 (@F.provide_this_true_0)) g2 (transfer g2 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v1 (Stored.stateFits v1 (first (inputs "vret" [v1.val,(@F.value_object_1 v5).val] (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3)))))); exact (@total_lexical_env_alloc_object_4 v1 v7 v5 (@F.provide_this_true_0) (first (inputs "vret" [v1.val,(@F.value_object_1 v5).val] (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3))))) (transfer g1 (by exact (@total_execution_ctx_lexical_env_1 v3 i2 (by rw [widthContext v3 (Stored.contextFits v3 i2)]; decide)).2)) (Witness.total v5 rfl) (@total_provide_this_true_0).2 (by rw [widthState v1 (Stored.stateFits v1 (first (inputs "vret" [v1.val,(@F.value_object_1 v5).val] (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3))))))]; decide) w_0_0 w_0_1).2)) (Reach.objectRecord v1 v7 v5 (@F.provide_this_true_0) z3)
    have p4 : Post base (.stat v2 v9 v4 v6) := firstChild prior
    have h4 : Entry base (.stat v2 v9 v4 v6) := ⟨z4, (.inl (statement v4 p4.1.2.2))⟩
    have d4 : Return base (.stat v2 v9 v4 v6) := p4.2.2 h4
    exact ⟨d4, oneMore h4⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v6) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v6) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v2.val]) r724 marker724))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v6) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_switch_1_3 v6 v5 v4) v3) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_switch_1_3 v6 v5 v4) v3) := ⟨origin.1, (.inl ((node (k:="stat_switch_1") (xs:=[v6.val,v5.val,v4.val]) r939 marker939 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_switch_1_3 v6 v5 v4) v3) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.stat_switch_1_3 (@F.ret_2 .t_value v0 v3) v7 (@F.switchbody_nodefault_1 v6)).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.returned v0 v3 (Site.first (Site.inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val] i3))).mp (availableSlot ((readNode (k:="stat_switch_1") (xs:=[(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val]) r939 marker939 i3) origin.2).1 (Site.first (Site.inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val] i3)))
    have p1 : Post base (.stat v0 v2 (F.stat_switch_nodefault_1_3 v3 (F.resvalue_empty_0) v6) v5) := firstChild prior
    have h1 : Entry base (.stat v0 v2 (F.stat_switch_nodefault_1_3 v3 (F.resvalue_empty_0) v6) v5) := ⟨z3, (.inl (neutral (k:="stat_switch_nodefault_1") (xs:=[v3.val,(@F.resvalue_empty_0).val,v6.val]) r954 marker954))⟩
    have d1 : Return base (.stat v0 v2 (F.stat_switch_nodefault_1_3 v3 (F.resvalue_empty_0) v6) v5) := p1.2.2 h1
    have p2 : Post base (.stat v0 v2 (F.stat_switch_2_2 v5 v7) v4) := later prior
    have h2 : Entry base (.stat v0 v2 (F.stat_switch_2_2 v5 v7) v4) := ⟨z3, (.inl ((node (k:="stat_switch_2") (xs:=[v5.val,v7.val]) r940 marker940 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v2 (F.stat_switch_2_2 v5 v7) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.stat_switch_1_3 (@F.ret_2 .t_value v0 v5) v9 (@F.switchbody_withdefault_3 v6 v8 v7)).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.returned v0 v5 (Site.first (Site.inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] i3))).mp (availableSlot ((readNode (k:="stat_switch_1") (xs:=[(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val]) r939 marker939 i3) origin.2).1 (Site.first (Site.inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] i3)))
    have p1 : Post base (.stat v0 v2 (F.stat_switch_default_A_1_6 (F.false_0) v5 (F.resvalue_empty_0) v6 v8 v7) v4) := firstChild prior
    have h1 : Entry base (.stat v0 v2 (F.stat_switch_default_A_1_6 (F.false_0) v5 (F.resvalue_empty_0) v6 v8 v7) v4) := ⟨z3, (.inl (neutral (k:="stat_switch_default_A_1") (xs:=[(@F.false_0).val,v5.val,(@F.resvalue_empty_0).val,v6.val,v8.val,v7.val]) r945 marker945))⟩
    have d1 : Return base (.stat v0 v2 (F.stat_switch_default_A_1_6 (F.false_0) v5 (F.resvalue_empty_0) v6 v8 v7) v4) := p1.2.2 h1
    have p2 : Post base (.stat v0 v2 (F.stat_switch_2_2 v4 v9) v3) := later prior
    have h2 : Entry base (.stat v0 v2 (F.stat_switch_2_2 v4 v9) v3) := ⟨z3, (.inl ((node (k:="stat_switch_2") (xs:=[v4.val,v9.val]) r940 marker940 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v2 (F.stat_switch_2_2 v4 v9) v3) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 _v2 v3 v4 _v5 v6 _g1 _g2 entry result origin _prior => by
    have i3 : (@F.stat_switch_2_2 (@F.out_ter_2 v0 v3) v6).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 v3 (Site.first (Site.inputs "stat_switch_2" [(@F.out_ter_2 v0 v3).val,v6.val] i3))).mp (availableSlot ((readNode (k:="stat_switch_2") (xs:=[(@F.out_ter_2 v0 v3).val,v6.val]) r940 marker940 i3) origin.2).1 (Site.first (Site.inputs "stat_switch_2" [(@F.out_ter_2 v0 v3).val,v6.val] i3)))
    exact ⟨((Reach.outState v0 (@F.res_normal_1 v4) result).mpr z3), noMore⟩)
  (fun _v0 v1 _v2 v3 v4 entry result origin _prior => by
    have i3 : (@F.stat_switch_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 v3) (Site.first (Site.inputs "stat_switch_2" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] i3))).mp (availableSlot ((readNode (k:="stat_switch_2") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val]) r940 marker940 i3) origin.2).1 (Site.first (Site.inputs "stat_switch_2" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 v3) result).mpr z3), noMore⟩)
  (fun v0 v1 _v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_switch_nodefault_5_2 v3 (F.nil_0)) v4) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_switch_nodefault_5_2 v3 (F.nil_0)) v4) := ⟨origin.1, (.inl (neutral (k:="stat_switch_nodefault_5") (xs:=[v3.val,(@F.nil_0 .t_switchclause).val]) r958 marker958))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_switch_nodefault_5_2 v3 (F.nil_0)) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v8) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v8) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v2.val]) r724 marker724))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v8) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_switch_nodefault_2_5 v8 v3 v4 v5 v6) v7) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_switch_nodefault_2_5 v8 v3 v4 v5 v6) v7) := ⟨origin.1, (.inl ((node (k:="stat_switch_nodefault_2") (xs:=[v8.val,v3.val,v4.val,v5.val,v6.val]) r955 marker955 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_switch_nodefault_2_5 v8 v3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 entry _result origin prior => by
    have i3 : (@F.stat_switch_nodefault_2_5 (@F.ret_2 .t_value v1 v5) v4 v6 v7 v8).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v5 (Site.first (Site.inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] i3))).mp (availableSlot ((readNode (k:="stat_switch_nodefault_2") (xs:=[(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val]) r955 marker955 i3) origin.2).1 (Site.first (Site.inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] i3)))
    have p2 : Post base (.stat v1 v2 (F.stat_switch_nodefault_3_5 v3 v4 v6 v7 v8) v9) := firstChild prior
    have h2 : Entry base (.stat v1 v2 (F.stat_switch_nodefault_3_5 v3 v4 v6 v7 v8) v9) := ⟨z3, (.inl (neutral (k:="stat_switch_nodefault_3") (xs:=[v3.val,v4.val,v6.val,v7.val,v8.val]) r956 marker956))⟩
    have d2 : Return base (.stat v1 v2 (F.stat_switch_nodefault_3_5 v3 v4 v6 v7 v8) v9) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _v5 v6 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_switch_nodefault_1_3 v2 v3 v4) v6) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_switch_nodefault_1_3 v2 v3 v4) v6) := ⟨origin.1, (.inl (neutral (k:="stat_switch_nodefault_1") (xs:=[v2.val,v3.val,v4.val]) r954 marker954))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_switch_nodefault_1_3 v2 v3 v4) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _v6 _v7 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_block_1 v2) v4) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_block_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="stat_block") (xs:=[v2.val]) r904 marker904))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_block_1 v2) v4) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_switch_nodefault_4_2 v4 v5) v3) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_switch_nodefault_4_2 v4 v5) v3) := ⟨origin.1, (.inl ((node (k:="stat_switch_nodefault_4") (xs:=[v4.val,v5.val]) r957 marker957 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_switch_nodefault_4_2 v4 v5) v3) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.stat_switch_nodefault_4_2 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 v3) (Site.first (Site.inputs "stat_switch_nodefault_4" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] i3))).mp (availableSlot ((readNode (k:="stat_switch_nodefault_4") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val]) r957 marker957 i3) origin.2).1 (Site.first (Site.inputs "stat_switch_nodefault_4" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] i3)))
    have p1 : Post base (.stat v1 v2 (F.stat_switch_nodefault_5_2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.stat v1 v2 (F.stat_switch_nodefault_5_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="stat_switch_nodefault_5") (xs:=[v3.val,v4.val]) r958 marker958))⟩
    have d1 : Return base (.stat v1 v2 (F.stat_switch_nodefault_5_2 v3 v4) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 v2) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _v7 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_block_1 v2) v4) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_block_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="stat_block") (xs:=[v2.val]) r904 marker904))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_block_1 v2) v4) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_switch_nodefault_6_3 v6 v4 v5) v3) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_switch_nodefault_6_3 v6 v4 v5) v3) := ⟨origin.1, (.inl ((node (k:="stat_switch_nodefault_6") (xs:=[v6.val,v4.val,v5.val]) r959 marker959 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_switch_nodefault_6_3 v6 v4 v5) v3) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _gextra1 _g1 entry _result origin prior => by
    have i3 : (@F.stat_switch_nodefault_6_3 v4 (@F.out_ter_2 v1 v3) v6).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 v3 (Site.first (Site.rest (Site.inputs "stat_switch_nodefault_6" [v4.val,(@F.out_ter_2 v1 v3).val,v6.val] i3)))).mp (availableSlot ((readNode (k:="stat_switch_nodefault_6") (xs:=[v4.val,(@F.out_ter_2 v1 v3).val,v6.val]) r959 marker959 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "stat_switch_nodefault_6" [v4.val,(@F.out_ter_2 v1 v3).val,v6.val] i3))))
    have p2 : Post base (.stat v1 v2 (F.stat_switch_nodefault_5_2 v5 v6) v7) := firstChild prior
    have h2 : Entry base (.stat v1 v2 (F.stat_switch_nodefault_5_2 v5 v6) v7) := ⟨z3, (.inl (neutral (k:="stat_switch_nodefault_5") (xs:=[v5.val,v6.val]) r958 marker958))⟩
    have d2 : Return base (.stat v1 v2 (F.stat_switch_nodefault_5_2 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 v3 v4 v5 v6 _g1 _g2 _g3 entry result origin _prior => by
    have i3 : (@F.stat_switch_nodefault_6_3 v6 (@F.out_ter_2 v0 v3) v5).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 v3 (Site.first (Site.rest (Site.inputs "stat_switch_nodefault_6" [v6.val,(@F.out_ter_2 v0 v3).val,v5.val] i3)))).mp (availableSlot ((readNode (k:="stat_switch_nodefault_6") (xs:=[v6.val,(@F.out_ter_2 v0 v3).val,v5.val]) r959 marker959 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "stat_switch_nodefault_6" [v6.val,(@F.out_ter_2 v0 v3).val,v5.val] i3))))
    exact ⟨((Reach.outState v0 v4 result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_switch_default_5_4 v2 v3 v4 v5) v6) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_switch_default_5_4 v2 v3 v4 v5) v6) := ⟨origin.1, (.inl (neutral (k:="stat_switch_default_5") (xs:=[v2.val,v3.val,v4.val,v5.val]) r941 marker941))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_switch_default_5_4 v2 v3 v4 v5) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_switch_default_B_1_4 v2 v3 v4 v5) v6) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_switch_default_B_1_4 v2 v3 v4 v5) v6) := ⟨origin.1, (.inl (neutral (k:="stat_switch_default_B_1") (xs:=[v2.val,v3.val,v4.val,v5.val]) r950 marker950))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_switch_default_B_1_4 v2 v3 v4 v5) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 v8 v9 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_switch_default_A_4_6 v5 v4 v6 v8 v7 v9) v3) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_switch_default_A_4_6 v5 v4 v6 v8 v7 v9) v3) := ⟨origin.1, (.inl (neutral (k:="stat_switch_default_A_4") (xs:=[v5.val,v4.val,v6.val,v8.val,v7.val,v9.val]) r948 marker948))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_switch_default_A_4_6 v5 v4 v6 v8 v7 v9) v3) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v9) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v9) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v2.val]) r724 marker724))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v9) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_switch_default_A_2_7 v9 v3 v4 v5 v7 v6 v8) v10) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_switch_default_A_2_7 v9 v3 v4 v5 v7 v6 v8) v10) := ⟨origin.1, (.inl ((node (k:="stat_switch_default_A_2") (xs:=[v9.val,v3.val,v4.val,v5.val,v7.val,v6.val,v8.val]) r946 marker946 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_switch_default_A_2_7 v9 v3 v4 v5 v7 v6 v8) v10) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _g1 entry _result origin prior => by
    have i3 : (@F.stat_switch_default_A_2_7 (@F.ret_2 .t_value v1 v5) v4 v6 v7 v8 v9 v10).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v5 (Site.first (Site.inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3))).mp (availableSlot ((readNode (k:="stat_switch_default_A_2") (xs:=[(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val]) r946 marker946 i3) origin.2).1 (Site.first (Site.inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3)))
    have p2 : Post base (.stat v1 v2 (F.stat_switch_default_A_3_7 v3 v4 v6 v7 v8 v9 v10) v11) := firstChild prior
    have h2 : Entry base (.stat v1 v2 (F.stat_switch_default_A_3_7 v3 v4 v6 v7 v8 v9 v10) v11) := ⟨z3, (.inl (neutral (k:="stat_switch_default_A_3") (xs:=[v3.val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val]) r947 marker947))⟩
    have d2 : Return base (.stat v1 v2 (F.stat_switch_default_A_3_7 v3 v4 v6 v7 v8 v9 v10) v11) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  step

end JsProof.JSCert.Typed.Reach
