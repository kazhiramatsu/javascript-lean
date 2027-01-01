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

theorem transferFamily00 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family00 cfg g xs) : Transfer base g xs :=
  Execution.Family00.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 v1 _v2 v3 v4 v5 g1 _g2 _g3 _entry _result origin prior => by
    have z1 : Retains base v0.val := move g1 (start origin)
    have p4 : Post base (.expr v0 v1 (F.spec_binding_inst_4 (F.codetype_global_0) (F.None_0) v3 (F.nil_0)) v5) := firstChild prior
    have h4 : Entry base (.expr v0 v1 (F.spec_binding_inst_4 (F.codetype_global_0) (F.None_0) v3 (F.nil_0)) v5) := ⟨z1, (.inl (neutral (k:="spec_binding_inst") (xs:=[(@F.codetype_global_0).val,(@F.None_0 .t_object_loc).val,v3.val,(@F.nil_0 .t_value).val]) r512 marker512))⟩
    have d4 : Return base (.expr v0 v1 (F.spec_binding_inst_4 (F.codetype_global_0) (F.None_0) v3 (F.nil_0)) v5) := p4.2.2 h4
    have p5 : Post base (.prog v0 v1 (F.javascript_1_2 v5 v3) v4) := later prior
    have h5 : Entry base (.prog v0 v1 (F.javascript_1_2 v5 v3) v4) := ⟨z1, (.inl ((node (k:="javascript_1") (xs:=[v5.val,v3.val]) r302 marker302 p5.1.2.2).mpr ⟨fun _ => d4, trivial⟩))⟩
    have d5 : Return base (.prog v0 v1 (F.javascript_1_2 v5 v3) v4) := p5.2.2 h5
    exact ⟨d5, twoMore h4 h5⟩)
  (fun _v0 _v1 v2 v3 g1 _g2 _g3 _entry _result origin _prior => by
    exact ⟨(fromAbort origin.2 (OutSelection.prog v2 v3 g1).2.1 (OutSelection.prog v2 v3 g1).2.2), noMore⟩)
  (fun _v0 v1 v2 v3 v4 entry _result origin prior => by
    have i3 : (@F.javascript_1_2 (@F.out_void_1 v1) v3).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outVoid v1 (Site.first (Site.inputs "javascript_1" [(@F.out_void_1 v1).val,v3.val] i3))).mp (availableSlot ((readNode (k:="javascript_1") (xs:=[(@F.out_void_1 v1).val,v3.val]) r302 marker302 i3) origin.2).1 (Site.first (Site.inputs "javascript_1" [(@F.out_void_1 v1).val,v3.val] i3)))
    have p1 : Post base (.prog v1 v2 v3 v4) := firstChild prior
    have h1 : Entry base (.prog v1 v2 v3 v4) := ⟨z3, (.inl (program v3 p1.1.2.2))⟩
    have d1 : Return base (.prog v1 v2 v3 v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 _v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_empty_0)) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.prog v0 v1 (F.prog_intro_2 v2 v4) v5) := firstChild prior
    have h1 : Entry base (.prog v0 v1 (F.prog_intro_2 v2 v4) v5) := ⟨origin.1, (.inl (neutral (k:="prog_intro") (xs:=[v2.val,v4.val]) r445 marker445))⟩
    have d1 : Return base (.prog v0 v1 (F.prog_intro_2 v2 v4) v5) := p1.2.2 h1
    have p2 : Post base (.prog v0 v1 (F.prog_1_2 v5 v3) v6) := later prior
    have h2 : Entry base (.prog v0 v1 (F.prog_1_2 v5 v3) v6) := ⟨origin.1, (.inl ((node (k:="prog_1") (xs:=[v5.val,v3.val]) r442 marker442 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.prog v0 v1 (F.prog_1_2 v5 v3) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 entry result origin _prior => by
    have i3 : (@F.prog_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@F.element_func_decl_3 v4 v5 v6)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 v3) (Site.first (Site.inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.element_func_decl_3 v4 v5 v6).val] i3))).mp (availableSlot ((readNode (k:="prog_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.element_func_decl_3 v4 v5 v6).val]) r442 marker442 i3) origin.2).1 (Site.first (Site.inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.element_func_decl_3 v4 v5 v6).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 v3) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.prog_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 v4)) (@F.element_stat_1 v3)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 v4) (Site.first (Site.inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,(@F.element_stat_1 v3).val] i3))).mp (availableSlot ((readNode (k:="prog_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,(@F.element_stat_1 v3).val]) r442 marker442 i3) origin.2).1 (Site.first (Site.inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,(@F.element_stat_1 v3).val] i3)))
    have p1 : Post base (.stat v1 v2 v3 v5) := firstChild prior
    have h1 : Entry base (.stat v1 v2 v3 v5) := ⟨z3, (.inl (statement v3 p1.1.2.2))⟩
    have d1 : Return base (.stat v1 v2 v3 v5) := p1.2.2 h1
    have p2 : Post base (.prog v1 v2 (F.prog_2_2 v4 v5) v6) := later prior
    have h2 : Entry base (.prog v1 v2 (F.prog_2_2 v4 v5) v6) := ⟨z3, (.inl ((node (k:="prog_2") (xs:=[v4.val,v5.val]) r443 marker443 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.prog v1 v2 (F.prog_2_2 v4 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 entry result origin _prior => by
    have i3 : (@F.prog_2_2 v5 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 v3 (Site.first (Site.rest (Site.inputs "prog_2" [v5.val,(@F.out_ter_2 v1 v3).val] i3)))).mp (availableSlot ((readNode (k:="prog_2") (xs:=[v5.val,(@F.out_ter_2 v1 v3).val]) r443 marker443 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "prog_2" [v5.val,(@F.out_ter_2 v1 v3).val] i3))))
    exact ⟨((Reach.outState v1 v4 result).mpr z3), noMore⟩)
  (fun _v0 _v1 v2 v3 g1 _g2 _g3 _gextra1 _entry _result origin _prior => by
    exact ⟨(fromAbort origin.2 (OutSelection.stat v2 v3 g1).2.1 (OutSelection.stat v2 v3 g1).2.2), noMore⟩)
  (fun v0 _v1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_empty_0)) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_block_1 v3) v4) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_block_1 v3) v4) := ⟨origin.1, (.inl (neutral (k:="stat_block") (xs:=[v3.val]) r904 marker904))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_block_1 v3) v4) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_block_1_2 v4 v2) v5) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_block_1_2 v4 v2) v5) := ⟨origin.1, (.inl ((node (k:="stat_block_1") (xs:=[v4.val,v2.val]) r905 marker905 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_block_1_2 v4 v2) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.stat_block_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 v4)) v3).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 v4) (Site.first (Site.inputs "stat_block_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,v3.val] i3))).mp (availableSlot ((readNode (k:="stat_block_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,v3.val]) r905 marker905 i3) origin.2).1 (Site.first (Site.inputs "stat_block_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,v3.val] i3)))
    have p1 : Post base (.stat v1 v2 v3 v6) := firstChild prior
    have h1 : Entry base (.stat v1 v2 v3 v6) := ⟨z3, (.inl (statement v3 p1.1.2.2))⟩
    have d1 : Return base (.stat v1 v2 v3 v6) := p1.2.2 h1
    have p2 : Post base (.stat v1 v2 (F.stat_block_2_2 v4 v6) v5) := later prior
    have h2 : Entry base (.stat v1 v2 (F.stat_block_2_2 v4 v6) v5) := ⟨z3, (.inl ((node (k:="stat_block_2") (xs:=[v4.val,v6.val]) r906 marker906 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v1 v2 (F.stat_block_2_2 v4 v6) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _g1 entry result origin _prior => by
    have i3 : (@F.stat_block_2_2 v4 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 v3 (Site.first (Site.rest (Site.inputs "stat_block_2" [v4.val,(@F.out_ter_2 v1 v3).val] i3)))).mp (availableSlot ((readNode (k:="stat_block_2") (xs:=[v4.val,(@F.out_ter_2 v1 v3).val]) r906 marker906 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "stat_block_2" [v4.val,(@F.out_ter_2 v1 v3).val] i3))))
    exact ⟨((Reach.outState v1 v3 result).mpr z3), noMore⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 _g2 entry result origin _prior => by
    have i3 : (@F.stat_block_2_2 v5 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 v3 (Site.first (Site.rest (Site.inputs "stat_block_2" [v5.val,(@F.out_ter_2 v1 v3).val] i3)))).mp (availableSlot ((readNode (k:="stat_block_2") (xs:=[v5.val,(@F.out_ter_2 v1 v3).val]) r906 marker906 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "stat_block_2" [v5.val,(@F.out_ter_2 v1 v3).val] i3))))
    exact ⟨((Reach.outState v1 v4 result).mpr z3), noMore⟩)
  (fun v0 _v1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_empty_0) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_var_decl_item_1 v4) v3) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_var_decl_item_1 v4) v3) := ⟨origin.1, (.inl (neutral (k:="stat_var_decl_item") (xs:=[v4.val]) r970 marker970))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_var_decl_item_1 v4) v3) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_var_decl_1_2 v3 v5) v2) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_var_decl_1_2 v3 v5) v2) := ⟨origin.1, (.inl ((node (k:="stat_var_decl_1") (xs:=[v3.val,v5.val]) r969 marker969 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_var_decl_1_2 v3 v5) v2) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.stat_var_decl_1_2 (@F.out_ter_2 v0 (@F.res_normal_1 v5)) v3).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 (@F.res_normal_1 v5) (Site.first (Site.inputs "stat_var_decl_1" [(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val] i3))).mp (availableSlot ((readNode (k:="stat_var_decl_1") (xs:=[(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val]) r969 marker969 i3) origin.2).1 (Site.first (Site.inputs "stat_var_decl_1" [(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val] i3)))
    have p1 : Post base (.stat v0 v2 (F.stat_var_decl_1 v3) v4) := firstChild prior
    have h1 : Entry base (.stat v0 v2 (F.stat_var_decl_1 v3) v4) := ⟨z3, (.inl (neutral (k:="stat_var_decl") (xs:=[v3.val]) r968 marker968))⟩
    have d1 : Return base (.stat v0 v2 (F.stat_var_decl_1 v3) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v2)))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_identifier_resolution_2 v1 v2) v4) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_identifier_resolution_2 v1 v2) v4) := ⟨origin.1, (.inl (Reach.identifier v1 v2 p1.1.2.2))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_identifier_resolution_2 v1 v2) v4) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_var_decl_item_1_3 v2 v4 v3) v5) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_var_decl_item_1_3 v2 v4 v3) v5) := ⟨origin.1, (.inl ((node (k:="stat_var_decl_item_1") (xs:=[v2.val,v4.val,v3.val]) r971 marker971 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_var_decl_item_1_3 v2 v4 v3) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.stat_var_decl_item_1_3 v3 (@F.ret_2 .t_ref v0 v5) v4).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.returned v0 v5 (Site.first (Site.rest (Site.inputs "stat_var_decl_item_1" [v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val] i3)))).mp (availableSlot ((readNode (k:="stat_var_decl_item_1") (xs:=[v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val]) r971 marker971 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "stat_var_decl_item_1" [v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val] i3))))
    have p1 : Post base (.spec v0 v2 (F.spec_expr_get_value_1 v4) v6) := firstChild prior
    have h1 : Entry base (.spec v0 v2 (F.spec_expr_get_value_1 v4) v6) := ⟨z3, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v4.val]) r724 marker724))⟩
    have d1 : Return base (.spec v0 v2 (F.spec_expr_get_value_1 v4) v6) := p1.2.2 h1
    have p2 : Post base (.stat v0 v2 (F.stat_var_decl_item_2_3 v3 v5 v6) v7) := later prior
    have h2 : Entry base (.stat v0 v2 (F.stat_var_decl_item_2_3 v3 v5 v6) v7) := ⟨z3, (.inl ((node (k:="stat_var_decl_item_2") (xs:=[v3.val,v5.val,v6.val]) r972 marker972 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v2 (F.stat_var_decl_item_2_3 v3 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.stat_var_decl_item_2_3 v7 v3 (@F.ret_2 .t_value v0 v4)).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.returned v0 v4 (Site.first (Site.rest (Site.rest (Site.inputs "stat_var_decl_item_2" [v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val] i3))))).mp (availableSlot ((readNode (k:="stat_var_decl_item_2") (xs:=[v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val]) r972 marker972 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "stat_var_decl_item_2" [v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val] i3)))))
    have p1 : Post base (.expr v0 v2 (F.spec_put_value_2 v3 v4) v6) := firstChild prior
    have h1 : Entry base (.expr v0 v2 (F.spec_put_value_2 v3 v4) v6) := ⟨z3, (.inl (neutral (k:="spec_put_value") (xs:=[(@F.resvalue_ref_1 v3).val,v4.val]) r855 marker855))⟩
    have d1 : Return base (.expr v0 v2 (F.spec_put_value_2 v3 v4) v6) := p1.2.2 h1
    have p2 : Post base (.stat v0 v2 (F.stat_var_decl_item_3_2 v7 v6) v5) := later prior
    have h2 : Entry base (.stat v0 v2 (F.stat_var_decl_item_3_2 v7 v6) v5) := ⟨z3, (.inl ((node (k:="stat_var_decl_item_3") (xs:=[v7.val,v6.val]) r973 marker973 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v2 (F.stat_var_decl_item_3_2 v7 v6) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.stat_var_decl_item_3_2 v3 (@F.out_void_1 v0)).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outVoid v0 (Site.first (Site.rest (Site.inputs "stat_var_decl_item_3" [v3.val,(@F.out_void_1 v0).val] i3)))).mp (availableSlot ((readNode (k:="stat_var_decl_item_3") (xs:=[v3.val,(@F.out_void_1 v0).val]) r973 marker973 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "stat_var_decl_item_3" [v3.val,(@F.out_void_1 v0).val] i3))))
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v2.val]) r724 marker724))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_expr_1_1 v4) v3) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_expr_1_1 v4) v3) := ⟨origin.1, (.inl ((node (k:="stat_expr_1") (xs:=[v4.val]) r919 marker919 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_expr_1_1 v4) v3) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.stat_expr_1_1 (@F.ret_2 .t_value v1 v3)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v3 (Site.first (Site.inputs "stat_expr_1" [(@F.ret_2 .t_value v1 v3).val] i3))).mp (availableSlot ((readNode (k:="stat_expr_1") (xs:=[(@F.ret_2 .t_value v1 v3).val]) r919 marker919 i3) origin.2).1 (Site.first (Site.inputs "stat_expr_1" [(@F.ret_2 .t_value v1 v3).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) result).mpr z3), noMore⟩)
  step

theorem transferFamily01 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family01 cfg g xs) : Transfer base g xs :=
  Execution.Family01.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v2) v5) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v2) v5) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value_conv") (xs:=[(@F.spec_to_boolean_0).val,v2.val]) r726 marker726))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v2) v5) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_if_1_3 v5 v3 v4) v6) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_if_1_3 v5 v3 v4) v6) := ⟨origin.1, (.inl ((node (k:="stat_if_1") (xs:=[v5.val,v3.val,v4.val]) r933 marker933 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_if_1_3 v5 v3 v4) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.stat_if_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) v3 v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.value v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (Site.first (Site.inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val,v3.val,v4.val] i3))).mp (availableSlot ((readNode (k:="stat_if_1") (xs:=[(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val,v3.val,v4.val]) r933 marker933 i3) origin.2).1 (Site.first (Site.inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val,v3.val,v4.val] i3)))
    have p1 : Post base (.stat v1 v2 v3 v5) := firstChild prior
    have h1 : Entry base (.stat v1 v2 v3 v5) := ⟨z3, (.inl (statement v3 p1.1.2.2))⟩
    have d1 : Return base (.stat v1 v2 v3 v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.stat_if_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) v3 (@F.Some_1 .t_stat v4)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.value v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (Site.first (Site.inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.Some_1 .t_stat v4).val] i3))).mp (availableSlot ((readNode (k:="stat_if_1") (xs:=[(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.Some_1 .t_stat v4).val]) r933 marker933 i3) origin.2).1 (Site.first (Site.inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.Some_1 .t_stat v4).val] i3)))
    have p1 : Post base (.stat v1 v2 v4 v5) := firstChild prior
    have h1 : Entry base (.stat v1 v2 v4 v5) := ⟨z3, (.inl (statement v4 p1.1.2.2))⟩
    have d1 : Return base (.stat v1 v2 v4 v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.stat_if_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) v3 (@F.None_0 .t_stat)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.value v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (Site.first (Site.inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.None_0 .t_stat).val] i3))).mp (availableSlot ((readNode (k:="stat_if_1") (xs:=[(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.None_0 .t_stat).val]) r933 marker933 i3) origin.2).1 (Site.first (Site.inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.None_0 .t_stat).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_empty_0)) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_do_while_1_4 v2 v3 v4 (F.resvalue_empty_0)) v5) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_do_while_1_4 v2 v3 v4 (F.resvalue_empty_0)) v5) := ⟨origin.1, (.inl (neutral (k:="stat_do_while_1") (xs:=[v2.val,v3.val,v4.val,(@F.resvalue_empty_0).val]) r911 marker911))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_do_while_1_4 v2 v3 v4 (F.resvalue_empty_0)) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 v3 v6) := firstChild prior
    have h1 : Entry base (.stat v0 v1 v3 v6) := ⟨origin.1, (.inl (statement v3 p1.1.2.2))⟩
    have d1 : Return base (.stat v0 v1 v3 v6) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_do_while_2_5 v2 v3 v4 v5 v6) v7) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_do_while_2_5 v2 v3 v4 v5 v6) v7) := ⟨origin.1, (.inl ((node (k:="stat_do_while_2") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r912 marker912 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_do_while_2_5 v2 v3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 entry _result origin prior => by
    have i3 : (@F.stat_do_while_2_5 v4 v5 v6 v7 (@F.out_ter_2 v2 v8)).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := (Reach.outState v2 v8 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] i3))))))).mp (availableSlot ((readNode (k:="stat_do_while_2") (xs:=[v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val]) r912 marker912 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] i3)))))))
    have p2 : Post base (.stat v2 v3 (F.stat_do_while_3_5 v4 v5 v6 v0 v8) v9) := firstChild prior
    have h2 : Entry base (.stat v2 v3 (F.stat_do_while_3_5 v4 v5 v6 v0 v8) v9) := ⟨z3, (.inl (neutral (k:="stat_do_while_3") (xs:=[v4.val,v5.val,v6.val,v0.val,v8.val]) r913 marker913))⟩
    have d2 : Return base (.stat v2 v3 (F.stat_do_while_3_5 v4 v5 v6 v0 v8) v9) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.stat v0 v1 (F.stat_do_while_6_4 v2 v3 v4 v5) v7) := firstChild prior
    have h2 : Entry base (.stat v0 v1 (F.stat_do_while_6_4 v2 v3 v4 v5) v7) := ⟨origin.1, (.inl (neutral (k:="stat_do_while_6") (xs:=[v2.val,v3.val,v4.val,v5.val]) r916 marker916))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_do_while_6_4 v2 v3 v4 v5) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.stat v0 v1 (F.stat_do_while_4_5 v2 v3 v4 v5 v6) v7) := firstChild prior
    have h2 : Entry base (.stat v0 v1 (F.stat_do_while_4_5 v2 v3 v4 v5 v6) v7) := ⟨origin.1, (.inl (neutral (k:="stat_do_while_4") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r914 marker914))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_do_while_4_5 v2 v3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 _v4 v5 _v6 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 v5) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.stat v0 v1 (F.stat_do_while_5_5 v2 v3 v4 v5 v6) v7) := firstChild prior
    have h2 : Entry base (.stat v0 v1 (F.stat_do_while_5_5 v2 v3 v4 v5 v6) v7) := ⟨origin.1, (.inl (neutral (k:="stat_do_while_5") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r915 marker915))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_do_while_5_5 v2 v3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 _v4 _v5 v6 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 v6 result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.stat v0 v1 (F.stat_do_while_6_4 v2 v3 v4 v5) v7) := firstChild prior
    have h2 : Entry base (.stat v0 v1 (F.stat_do_while_6_4 v2 v3 v4 v5) v7) := ⟨origin.1, (.inl (neutral (k:="stat_do_while_6") (xs:=[v2.val,v3.val,v4.val,v5.val]) r916 marker916))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_do_while_6_4 v2 v3 v4 v5) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v4) v6) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v4) v6) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value_conv") (xs:=[(@F.spec_to_boolean_0).val,v4.val]) r726 marker726))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v4) v6) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_do_while_7_5 v2 v3 v4 v5 v6) v7) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_do_while_7_5 v2 v3 v4 v5 v6) v7) := ⟨origin.1, (.inl ((node (k:="stat_do_while_7") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r917 marker917 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_do_while_7_5 v2 v3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 entry result origin _prior => by
    have i3 : (@F.stat_do_while_7_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.value v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] i3))))))).mp (availableSlot ((readNode (k:="stat_do_while_7") (xs:=[v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val]) r917 marker917 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] i3)))))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 v6) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.stat_do_while_7_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.value v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3))))))).mp (availableSlot ((readNode (k:="stat_do_while_7") (xs:=[v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val]) r917 marker917 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)))))))
    have p1 : Post base (.stat v1 v2 (F.stat_do_while_1_4 v3 v4 v5 v6) v7) := firstChild prior
    have h1 : Entry base (.stat v1 v2 (F.stat_do_while_1_4 v3 v4 v5 v6) v7) := ⟨z3, (.inl (neutral (k:="stat_do_while_1") (xs:=[v3.val,v4.val,v5.val,v6.val]) r911 marker911))⟩
    have d1 : Return base (.stat v1 v2 (F.stat_do_while_1_4 v3 v4 v5 v6) v7) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.stat v0 v1 (F.stat_while_1_4 v2 v3 v4 (F.resvalue_empty_0)) v5) := firstChild prior
    have h1 : Entry base (.stat v0 v1 (F.stat_while_1_4 v2 v3 v4 (F.resvalue_empty_0)) v5) := ⟨origin.1, (.inl (neutral (k:="stat_while_1") (xs:=[v2.val,v3.val,v4.val,(@F.resvalue_empty_0).val]) r975 marker975))⟩
    have d1 : Return base (.stat v0 v1 (F.stat_while_1_4 v2 v3 v4 (F.resvalue_empty_0)) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v3) v6) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v3) v6) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value_conv") (xs:=[(@F.spec_to_boolean_0).val,v3.val]) r726 marker726))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v3) v6) := p1.2.2 h1
    have p2 : Post base (.stat v0 v1 (F.stat_while_2_5 v2 v3 v4 v5 v6) v7) := later prior
    have h2 : Entry base (.stat v0 v1 (F.stat_while_2_5 v2 v3 v4 v5 v6) v7) := ⟨origin.1, (.inl ((node (k:="stat_while_2") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r976 marker976 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_while_2_5 v2 v3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 entry result origin _prior => by
    have i3 : (@F.stat_while_2_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.value v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] i3))))))).mp (availableSlot ((readNode (k:="stat_while_2") (xs:=[v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val]) r976 marker976 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] i3)))))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 v6) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry _result origin prior => by
    have i3 : (@F.stat_while_2_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.value v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3))))))).mp (availableSlot ((readNode (k:="stat_while_2") (xs:=[v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val]) r976 marker976 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)))))))
    have p1 : Post base (.stat v1 v2 v5 v7) := firstChild prior
    have h1 : Entry base (.stat v1 v2 v5 v7) := ⟨z3, (.inl (statement v5 p1.1.2.2))⟩
    have d1 : Return base (.stat v1 v2 v5 v7) := p1.2.2 h1
    have p2 : Post base (.stat v1 v2 (F.stat_while_3_5 v3 v4 v5 v6 v7) v8) := later prior
    have h2 : Entry base (.stat v1 v2 (F.stat_while_3_5 v3 v4 v5 v6 v7) v8) := ⟨z3, (.inl ((node (k:="stat_while_3") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val]) r977 marker977 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.stat v1 v2 (F.stat_while_3_5 v3 v4 v5 v6 v7) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 entry _result origin prior => by
    have i3 : (@F.stat_while_3_5 v4 v5 v6 v0 (@F.out_ter_2 v2 v8)).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := (Reach.outState v2 v8 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] i3))))))).mp (availableSlot ((readNode (k:="stat_while_3") (xs:=[v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val]) r977 marker977 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] i3)))))))
    have p2 : Post base (.stat v2 v3 (F.stat_while_4_5 v4 v5 v6 v7 v8) v9) := firstChild prior
    have h2 : Entry base (.stat v2 v3 (F.stat_while_4_5 v4 v5 v6 v7 v8) v9) := ⟨z3, (.inl (neutral (k:="stat_while_4") (xs:=[v4.val,v5.val,v6.val,v7.val,v8.val]) r978 marker978))⟩
    have d2 : Return base (.stat v2 v3 (F.stat_while_4_5 v4 v5 v6 v7 v8) v9) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.stat v0 v1 (F.stat_while_1_4 v2 v3 v4 v5) v7) := firstChild prior
    have h2 : Entry base (.stat v0 v1 (F.stat_while_1_4 v2 v3 v4 v5) v7) := ⟨origin.1, (.inl (neutral (k:="stat_while_1") (xs:=[v2.val,v3.val,v4.val,v5.val]) r975 marker975))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_while_1_4 v2 v3 v4 v5) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.stat v0 v1 (F.stat_while_5_5 v2 v3 v4 v5 v6) v7) := firstChild prior
    have h2 : Entry base (.stat v0 v1 (F.stat_while_5_5 v2 v3 v4 v5 v6) v7) := ⟨origin.1, (.inl (neutral (k:="stat_while_5") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r979 marker979))⟩
    have d2 : Return base (.stat v0 v1 (F.stat_while_5_5 v2 v3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 _v4 v5 _v6 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 v5) result).mpr origin.1), noMore⟩)
  step

end JsProof.JSCert.Typed.Reach
