import JSitePlainTransfer

namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total Total.Site Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily00 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family00 cfg g xs) : Transfer g xs :=
  Execution.Family00.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 g1 g2 g3 entry before prior => by
    have i1 : v2.val.ok = true := entry
    have z1 : Free (@F.state_initial_0).val := @make_state_initial_0
    have z2 : Free v0.val := moved g1 z1
    have z3 : Free (@F.strictness_false_0).val := bounded_bool (@F.strictness_false_0) (@total_strictness_false_0).2
    have z4 : Free (@F.add_infos_prog_2 (@F.strictness_false_0) v2).val := @make_add_infos_prog_2 (@F.strictness_false_0) v2 z3 before
    have z5 : Free v3.val := moved g2 z4
    have z6 : Free (@F.prog_intro_strictness_1 v3).val := bounded_bool (@F.prog_intro_strictness_1 v3) (Stored.readStrict v3 (transfer g2 (@total_add_infos_prog_2 (@F.strictness_false_0) v2 (@total_strictness_false_0).2 i1).2)).2
    have z7 : Free (@F.execution_ctx_initial_1 (@F.prog_intro_strictness_1 v3)).val := @make_execution_ctx_initial_1 (@F.prog_intro_strictness_1 v3) z6
    have z8 : Free v1.val := moved g3 z7
    have z9 : Free (@F.codetype_global_0).val := assembled (k:="codetype_global") (xs:=[]) r145 trivial
    have z10 : Free (@F.None_0 .t_object_loc).val := assembled (k:="None") (xs:=[]) r69 trivial
    have z11 : Free (@F.nil_0 .t_value).val := @make_nil_0 .t_value
    have z12 : Free (@F.spec_binding_inst_4 (@F.codetype_global_0) (@F.None_0 .t_object_loc) v3 (@F.nil_0 .t_value)).val := assembled (k:="spec_binding_inst") (xs:=[(@F.codetype_global_0).val,(@F.None_0 .t_object_loc).val,v3.val,(@F.nil_0 .t_value).val]) r512 ⟨z9, z10, z5, z11, trivial⟩
    have h4 : Ready (.expr v0 v1 (F.spec_binding_inst_4 (F.codetype_global_0) (F.None_0) v3 (F.nil_0)) v5) := ⟨⟨(transfer g1 (@total_state_initial_0).2), (transfer g3 (@total_execution_ctx_initial_1 (@F.prog_intro_strictness_1 v3) (Stored.readStrict v3 (transfer g2 (@total_add_infos_prog_2 (@F.strictness_false_0) v2 (@total_strictness_false_0).2 i1).2)).2).2), (@total_spec_binding_inst_4 (@F.codetype_global_0) (@F.None_0 .t_object_loc) v3 (@F.nil_0 .t_value) (@total_codetype_global_0).2 (@total_None_0 .t_object_loc).2 (transfer g2 (@total_add_infos_prog_2 (@F.strictness_false_0) v2 (@total_strictness_false_0).2 i1).2) (@total_nil_0 .t_value).2).2⟩, ⟨z2, z8, z12⟩⟩
    have d4 : v5.val.ok = true := (firstChild prior h4).1
    have z15 : Free v5.val := (firstChild prior h4).2
    have z16 : Free (@F.javascript_1_2 v5 v3).val := assembled (k:="javascript_1") (xs:=[v5.val,v3.val]) r302 ⟨z15, z5, trivial⟩
    have h5 : Ready (.prog v0 v1 (F.javascript_1_2 v5 v3) v4) := ⟨⟨(transfer g1 (@total_state_initial_0).2), (transfer g3 (@total_execution_ctx_initial_1 (@F.prog_intro_strictness_1 v3) (Stored.readStrict v3 (transfer g2 (@total_add_infos_prog_2 (@F.strictness_false_0) v2 (@total_strictness_false_0).2 i1).2)).2).2), (@total_javascript_1_2 v5 v3 d4 (transfer g2 (@total_add_infos_prog_2 (@F.strictness_false_0) v2 (@total_strictness_false_0).2 i1).2)).2⟩, ⟨z2, z8, z16⟩⟩
    have d5 : v4.val.ok = true := (later prior h5).1
    have z19 : Free v4.val := (later prior h5).2
    exact ⟨⟨d5, z19⟩, twoMore h4 h5⟩)
  (fun _v0 _v1 v2 v3 g1 g2 _g3 _entry before _prior => by
    have z3 : Free (@F.out_of_ext_prog_1 v2).val := @make_out_of_ext_prog_1 v2 before.2.2
    have z4 : Free (@F.Some_1 .t_out v3).val := moved g1.symm z3
    have z5 : FreeList [v3.val] := projected (k:="Some") (xs:=[v3.val]) r70 (@total_Some_1 .t_out v3 (first (inputs "abort" [v3.val] (positive g2)))).2 z4
    exact ⟨⟨(first (inputs "abort" [v3.val] (positive g2))), z5.1⟩, noMore⟩)
  (fun _v0 v1 v2 v3 v4 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.javascript_1_2 (@F.out_void_1 v1) v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_void_1 v1).val,v3.val] := projected (k:="javascript_1") (xs:=[(@F.out_void_1 v1).val,v3.val]) r302 i3 before.2.2
    have z4 : FreeList [v1.val] := @expose_out_void_1 v1 (first (inputs "javascript_1" [(@F.out_void_1 v1).val,v3.val] i3)) z3.1
    have h1 : Ready (.prog v1 v2 v3 v4) := ⟨⟨(first (inputs "out_void" [v1.val] (first (inputs "javascript_1" [(@F.out_void_1 v1).val,v3.val] i3)))), i2, (first (rest (inputs "javascript_1" [(@F.out_void_1 v1).val,v3.val] i3)))⟩, ⟨z4.1, before.2.1, z3.2.1⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 _v1 _v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z4 : Free (@F.resvalue_empty_0).val := assembled (k:="resvalue_empty") (xs:=[]) r482 trivial
    have z5 : Free (@F.res_normal_1 (@F.resvalue_empty_0)).val := @make_res_normal_1 (@F.resvalue_empty_0) z4
    have z6 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_empty_0))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_empty_0)) before.1 z5
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_empty_0)) i1 (@total_res_normal_1 (@F.resvalue_empty_0) (@total_resvalue_empty_0).2).2).2, z6⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_prog from (@F.prog_intro_2 v2 (@F.sym38 .t_element v4 v3))).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.sym38 .t_element v4 v3).val] := projected (k:="prog_intro") (xs:=[v2.val,(@F.sym38 .t_element v4 v3).val]) r445 i3 before.2.2
    have z4 : FreeList [v4.val,v3.val] := @expose_sym38 .t_element v4 v3 rfl (first (rest (inputs "prog_intro" [v2.val,(@F.sym38 .t_element v4 v3).val] i3))) z3.2.1
    have z5 : Free (@F.prog_intro_2 v2 v4).val := assembled (k:="prog_intro") (xs:=[v2.val,v4.val]) r445 ⟨z3.1, z4.1, trivial⟩
    have h1 : Ready (.prog v0 v1 (F.prog_intro_2 v2 v4) v5) := ⟨⟨i1, i2, (@total_prog_intro_2 v2 v4 (first (inputs "prog_intro" [v2.val,(@F.sym38 .t_element v4 v3).val] i3)) (first (inputs "&" [v4.val,v3.val] (first (rest (inputs "prog_intro" [v2.val,(@F.sym38 .t_element v4 v3).val] i3)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    have z9 : Free (@F.prog_1_2 v5 v3).val := assembled (k:="prog_1") (xs:=[v5.val,v3.val]) r442 ⟨z8, z4.2.1, trivial⟩
    have h2 : Ready (.prog v0 v1 (F.prog_1_2 v5 v3) v6) := ⟨⟨i1, i2, (@total_prog_1_2 v5 v3 d1 (first (rest (inputs "&" [v4.val,v3.val] (first (rest (inputs "prog_intro" [v2.val,(@F.sym38 .t_element v4 v3).val] i3))))))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z12 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 entry before _prior => by
    have i3 : (@F.prog_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@F.element_func_decl_3 v4 v5 v6)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.element_func_decl_3 v4 v5 v6).val] := projected (k:="prog_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.element_func_decl_3 v4 v5 v6).val]) r442 i3 before.2.2
    exact ⟨⟨(first (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.element_func_decl_3 v4 v5 v6).val] i3)), z3.1⟩, noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.prog_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 v4)) (@F.element_stat_1 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,(@F.element_stat_1 v3).val] := projected (k:="prog_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,(@F.element_stat_1 v3).val]) r442 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 v4).val] := @expose_out_ter_2 v1 (@F.res_normal_1 v4) (first (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,(@F.element_stat_1 v3).val] i3)) z3.1
    have z5 : FreeList [v4.val] := @expose_res_normal_1 v4 (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,(@F.element_stat_1 v3).val] i3))))) z4.2.1
    have z6 : FreeList [v3.val] := projected (k:="element_stat") (xs:=[v3.val]) r177 (first (rest (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,(@F.element_stat_1 v3).val] i3))) z3.2.1
    have h1 : Ready (.stat v1 v2 v3 v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,(@F.element_stat_1 v3).val] i3)))), i2, (first (inputs "element_stat" [v3.val] (first (rest (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,(@F.element_stat_1 v3).val] i3)))))⟩, ⟨z4.1, before.2.1, z6.1⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z9 : Free v5.val := (firstChild prior h1).2
    have z10 : Free (@F.prog_2_2 v4 v5).val := assembled (k:="prog_2") (xs:=[v4.val,v5.val]) r443 ⟨z5.1, z9, trivial⟩
    have h2 : Ready (.prog v1 v2 (F.prog_2_2 v4 v5) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,(@F.element_stat_1 v3).val] i3)))), i2, (@total_prog_2_2 v4 v5 (first (inputs "res_normal" [v4.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,(@F.element_stat_1 v3).val] i3))))))) d1).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z13 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 g1 entry before _prior => by
    have i3 : (@F.prog_2_2 v5 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [v5.val,(@F.out_ter_2 v1 v3).val] := projected (k:="prog_2") (xs:=[v5.val,(@F.out_ter_2 v1 v3).val]) r443 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_out_ter_2 v1 v3 (first (rest (inputs "prog_2" [v5.val,(@F.out_ter_2 v1 v3).val] i3))) z3.2.1
    have z5 : Free (@F.res_overwrite_value_if_empty_2 v5 v3).val := @make_res_overwrite_value_if_empty_2 v5 v3 z3.1 z4.2.1
    have z6 : Free v4.val := moved g1 z5
    have z7 : Free (@F.out_ter_2 v1 v4).val := @make_out_ter_2 v1 v4 z4.1 z6
    exact ⟨⟨(@total_out_ter_2 v1 v4 (first (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "prog_2" [v5.val,(@F.out_ter_2 v1 v3).val] i3))))) (transfer g1 (@total_res_overwrite_value_if_empty_2 v5 v3 (first (inputs "prog_2" [v5.val,(@F.out_ter_2 v1 v3).val] i3)) (first (rest (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "prog_2" [v5.val,(@F.out_ter_2 v1 v3).val] i3))))))).2)).2, z7⟩, noMore⟩)
  (fun _v0 _v1 v2 v3 g1 g2 _g3 _gextra1 _entry before _prior => by
    have z3 : Free (@F.out_of_ext_stat_1 v2).val := @make_out_of_ext_stat_1 v2 before.2.2
    have z4 : Free (@F.Some_1 .t_out v3).val := moved g1.symm z3
    have z5 : FreeList [v3.val] := projected (k:="Some") (xs:=[v3.val]) r70 (@total_Some_1 .t_out v3 (first (inputs "abort" [v3.val] (positive g2)))).2 z4
    exact ⟨⟨(first (inputs "abort" [v3.val] (positive g2))), z5.1⟩, noMore⟩)
  (fun v0 _v1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z4 : Free (@F.resvalue_empty_0).val := assembled (k:="resvalue_empty") (xs:=[]) r482 trivial
    have z5 : Free (@F.res_normal_1 (@F.resvalue_empty_0)).val := @make_res_normal_1 (@F.resvalue_empty_0) z4
    have z6 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_empty_0))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_empty_0)) before.1 z5
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_empty_0)) i1 (@total_res_normal_1 (@F.resvalue_empty_0) (@total_resvalue_empty_0).2).2).2, z6⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_block_1 (@F.sym41 .t_stat v3 (@F.sym47 .t_stat v2 (@F.nil_0 .t_stat))))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.sym41 .t_stat v3 (@F.sym47 .t_stat v2 (@F.nil_0 .t_stat))).val] := projected (k:="stat_block") (xs:=[(@F.sym41 .t_stat v3 (@F.sym47 .t_stat v2 (@F.nil_0 .t_stat))).val]) r904 i3 before.2.2
    have z4 : FreeList [v3.val,(@F.sym47 .t_stat v2 (@F.nil_0 .t_stat)).val] := @expose_sym41 .t_stat v3 (@F.sym47 .t_stat v2 (@F.nil_0 .t_stat)) rfl (first (inputs "stat_block" [(@F.sym41 .t_stat v3 (@F.sym47 .t_stat v2 (@F.nil_0 .t_stat))).val] i3)) z3.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_stat).val] := @expose_sym47 .t_stat v2 (@F.nil_0 .t_stat) rfl (first (rest (inputs "++" [v3.val,(@F.sym47 .t_stat v2 (@F.nil_0 .t_stat)).val] (first (inputs "stat_block" [(@F.sym41 .t_stat v3 (@F.sym47 .t_stat v2 (@F.nil_0 .t_stat))).val] i3))))) z4.2.1
    have z6 : Free (@F.stat_block_1 v3).val := assembled (k:="stat_block") (xs:=[v3.val]) r904 ⟨z4.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_block_1 v3) v4) := ⟨⟨i1, i2, (@total_stat_block_1 v3 (first (inputs "++" [v3.val,(@F.sym47 .t_stat v2 (@F.nil_0 .t_stat)).val] (first (inputs "stat_block" [(@F.sym41 .t_stat v3 (@F.sym47 .t_stat v2 (@F.nil_0 .t_stat))).val] i3))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z9 : Free v4.val := (firstChild prior h1).2
    have z10 : Free (@F.stat_block_1_2 v4 v2).val := assembled (k:="stat_block_1") (xs:=[v4.val,v2.val]) r905 ⟨z9, z5.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_block_1_2 v4 v2) v5) := ⟨⟨i1, i2, (@total_stat_block_1_2 v4 v2 d1 (first (inputs "::" [v2.val,(@F.nil_0 .t_stat).val] (first (rest (inputs "++" [v3.val,(@F.sym47 .t_stat v2 (@F.nil_0 .t_stat)).val] (first (inputs "stat_block" [(@F.sym41 .t_stat v3 (@F.sym47 .t_stat v2 (@F.nil_0 .t_stat))).val] i3)))))))).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z13 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_block_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 v4)) v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,v3.val] := projected (k:="stat_block_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,v3.val]) r905 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 v4).val] := @expose_out_ter_2 v1 (@F.res_normal_1 v4) (first (inputs "stat_block_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,v3.val] i3)) z3.1
    have z5 : FreeList [v4.val] := @expose_res_normal_1 v4 (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (inputs "stat_block_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,v3.val] i3))))) z4.2.1
    have h1 : Ready (.stat v1 v2 v3 v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (inputs "stat_block_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,v3.val] i3)))), i2, (first (rest (inputs "stat_block_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,v3.val] i3)))⟩, ⟨z4.1, before.2.1, z3.2.1⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    have z9 : Free (@F.stat_block_2_2 v4 v6).val := assembled (k:="stat_block_2") (xs:=[v4.val,v6.val]) r906 ⟨z5.1, z8, trivial⟩
    have h2 : Ready (.stat v1 v2 (F.stat_block_2_2 v4 v6) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (inputs "stat_block_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,v3.val] i3)))), i2, (@total_stat_block_2_2 v4 v6 (first (inputs "res_normal" [v4.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (inputs "stat_block_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,v3.val] i3))))))) d1).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z12 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _g1 entry before _prior => by
    have i3 : (@F.stat_block_2_2 v4 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,(@F.out_ter_2 v1 v3).val] := projected (k:="stat_block_2") (xs:=[v4.val,(@F.out_ter_2 v1 v3).val]) r906 i3 before.2.2
    exact ⟨⟨(first (rest (inputs "stat_block_2" [v4.val,(@F.out_ter_2 v1 v3).val] i3))), z3.2.1⟩, noMore⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 g2 entry before _prior => by
    have i3 : (@F.stat_block_2_2 v5 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [v5.val,(@F.out_ter_2 v1 v3).val] := projected (k:="stat_block_2") (xs:=[v5.val,(@F.out_ter_2 v1 v3).val]) r906 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_out_ter_2 v1 v3 (first (rest (inputs "stat_block_2" [v5.val,(@F.out_ter_2 v1 v3).val] i3))) z3.2.1
    have z5 : Free (@F.res_overwrite_value_if_empty_2 v5 v3).val := @make_res_overwrite_value_if_empty_2 v5 v3 z3.1 z4.2.1
    have z6 : Free v4.val := moved g2 z5
    have z7 : Free (@F.out_ter_2 v1 v4).val := @make_out_ter_2 v1 v4 z4.1 z6
    exact ⟨⟨(@total_out_ter_2 v1 v4 (first (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_block_2" [v5.val,(@F.out_ter_2 v1 v3).val] i3))))) (transfer g2 (@total_res_overwrite_value_if_empty_2 v5 v3 (first (inputs "stat_block_2" [v5.val,(@F.out_ter_2 v1 v3).val] i3)) (first (rest (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_block_2" [v5.val,(@F.out_ter_2 v1 v3).val] i3))))))).2)).2, z7⟩, noMore⟩)
  (fun v0 _v1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z4 : Free (@F.res_empty_0).val := @make_res_empty_0
    have z5 : Free (@F.out_ter_2 v0 (@F.res_empty_0)).val := @make_out_ter_2 v0 (@F.res_empty_0) before.1 z4
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_empty_0) i1 (@total_res_empty_0).2).2, z5⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_var_decl_1 (@F.sym47 (.pair .t_string (.opt .t_expr)) v4 v5))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.sym47 (.pair .t_string (.opt .t_expr)) v4 v5).val] := projected (k:="stat_var_decl") (xs:=[(@F.sym47 (.pair .t_string (.opt .t_expr)) v4 v5).val]) r968 i3 before.2.2
    have z4 : FreeList [v4.val,v5.val] := @expose_sym47 (.pair .t_string (.opt .t_expr)) v4 v5 rfl (first (inputs "stat_var_decl" [(@F.sym47 (.pair .t_string (.opt .t_expr)) v4 v5).val] i3)) z3.1
    have z5 : Free (@F.stat_var_decl_item_1 v4).val := assembled (k:="stat_var_decl_item") (xs:=[v4.val]) r970 ⟨z4.1, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_var_decl_item_1 v4) v3) := ⟨⟨i1, i2, (@total_stat_var_decl_item_1 v4 (first (inputs "::" [v4.val,v5.val] (first (inputs "stat_var_decl" [(@F.sym47 (.pair .t_string (.opt .t_expr)) v4 v5).val] i3))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z8 : Free v3.val := (firstChild prior h1).2
    have z9 : Free (@F.stat_var_decl_1_2 v3 v5).val := assembled (k:="stat_var_decl_1") (xs:=[v3.val,v5.val]) r969 ⟨z8, z4.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_var_decl_1_2 v3 v5) v2) := ⟨⟨i1, i2, (@total_stat_var_decl_1_2 v3 v5 d1 (first (rest (inputs "::" [v4.val,v5.val] (first (inputs "stat_var_decl" [(@F.sym47 (.pair .t_string (.opt .t_expr)) v4 v5).val] i3)))))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v2.val.ok = true := (later prior h2).1
    have z12 : Free v2.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_var_decl_1_2 (@F.out_ter_2 v0 (@F.res_normal_1 v5)) v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val] := projected (k:="stat_var_decl_1") (xs:=[(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val]) r969 i3 before.2.2
    have z4 : FreeList [v0.val,(@F.res_normal_1 v5).val] := @expose_out_ter_2 v0 (@F.res_normal_1 v5) (first (inputs "stat_var_decl_1" [(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val] i3)) z3.1
    have z6 : Free (@F.stat_var_decl_1 v3).val := assembled (k:="stat_var_decl") (xs:=[v3.val]) r968 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.stat v0 v2 (F.stat_var_decl_1 v3) v4) := ⟨⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 v5).val] (first (inputs "stat_var_decl_1" [(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val] i3)))), i2, (@total_stat_var_decl_1 v3 (first (rest (inputs "stat_var_decl_1" [(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val] i3)))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z9 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 _v1 v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_var_decl_item_1 (@F.sym42 .t_string (.opt .t_expr) v2 (@F.None_0 .t_expr))).val.ok = true := entry.2.2
    have z5 : Free (@F.prim_string_1 v2).val := bounded_prim (@F.prim_string_1 v2) (@total_prim_string_1 v2 (first (inputs "," [v2.val,(@F.None_0 .t_expr).val] (first (inputs "stat_var_decl_item" [(@F.sym42 .t_string (.opt .t_expr) v2 (@F.None_0 .t_expr)).val] i3))))).2
    have z6 : Free (@F.value_prim_1 (@F.prim_string_1 v2)).val := @make_value_prim_1 (@F.prim_string_1 v2) z5
    have z7 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v2))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v2)) z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v2)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v2))) z7
    have z9 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v2))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v2)))) before.1 z8
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v2)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v2))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v2)) (@total_value_prim_1 (@F.prim_string_1 v2) (@total_prim_string_1 v2 (first (inputs "," [v2.val,(@F.None_0 .t_expr).val] (first (inputs "stat_var_decl_item" [(@F.sym42 .t_string (.opt .t_expr) v2 (@F.None_0 .t_expr)).val] i3))))).2).2).2).2).2, z9⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_var_decl_item_1 (@F.sym42 .t_string (.opt .t_expr) v2 (@F.Some_1 .t_expr v3))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.sym42 .t_string (.opt .t_expr) v2 (@F.Some_1 .t_expr v3)).val] := projected (k:="stat_var_decl_item") (xs:=[(@F.sym42 .t_string (.opt .t_expr) v2 (@F.Some_1 .t_expr v3)).val]) r970 i3 before.2.2
    have z4 : FreeList [v2.val,(@F.Some_1 .t_expr v3).val] := projected (k:=",") (xs:=[v2.val,(@F.Some_1 .t_expr v3).val]) r42 (first (inputs "stat_var_decl_item" [(@F.sym42 .t_string (.opt .t_expr) v2 (@F.Some_1 .t_expr v3)).val] i3)) z3.1
    have z5 : FreeList [v3.val] := projected (k:="Some") (xs:=[v3.val]) r70 (first (rest (inputs "," [v2.val,(@F.Some_1 .t_expr v3).val] (first (inputs "stat_var_decl_item" [(@F.sym42 .t_string (.opt .t_expr) v2 (@F.Some_1 .t_expr v3)).val] i3))))) z4.2.1
    have z6 : Free (@F.spec_identifier_resolution_2 v1 v2).val := @make_spec_identifier_resolution_2 v1 v2 before.2.1 z4.1
    have h1 : Ready (.spec v0 v1 (F.spec_identifier_resolution_2 v1 v2) v4) := ⟨⟨i1, i2, (by exact (@total_spec_identifier_resolution_2 v1 v2 i2 (first (inputs "," [v2.val,(@F.Some_1 .t_expr v3).val] (first (inputs "stat_var_decl_item" [(@F.sym42 .t_string (.opt .t_expr) v2 (@F.Some_1 .t_expr v3)).val] i3)))) (by rw [widthContext v1 (Stored.contextFits v1 i2)]; decide)).2)⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z9 : Free v4.val := (firstChild prior h1).2
    have z10 : Free (@F.stat_var_decl_item_1_3 v2 v4 v3).val := assembled (k:="stat_var_decl_item_1") (xs:=[v2.val,v4.val,v3.val]) r971 ⟨z4.1, z9, z5.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_var_decl_item_1_3 v2 v4 v3) v5) := ⟨⟨i1, i2, (@total_stat_var_decl_item_1_3 v2 v4 v3 (first (inputs "," [v2.val,(@F.Some_1 .t_expr v3).val] (first (inputs "stat_var_decl_item" [(@F.sym42 .t_string (.opt .t_expr) v2 (@F.Some_1 .t_expr v3)).val] i3)))) d1 (first (inputs "Some" [v3.val] (first (rest (inputs "," [v2.val,(@F.Some_1 .t_expr v3).val] (first (inputs "stat_var_decl_item" [(@F.sym42 .t_string (.opt .t_expr) v2 (@F.Some_1 .t_expr v3)).val] i3)))))))).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z13 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_var_decl_item_1_3 v3 (@F.ret_2 .t_ref v0 v5) v4).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val] := projected (k:="stat_var_decl_item_1") (xs:=[v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val]) r971 i3 before.2.2
    have z4 : FreeList [v0.val,v5.val] := @expose_ret_2 .t_ref v0 v5 (first (rest (inputs "stat_var_decl_item_1" [v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val] i3))) z3.2.1
    have z5 : Free (@F.spec_expr_get_value_1 v4).val := assembled (k:="spec_expr_get_value") (xs:=[v4.val]) r724 ⟨z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v0 v2 (F.spec_expr_get_value_1 v4) v6) := ⟨⟨(first (inputs "ret" [v0.val,v5.val] (first (rest (inputs "stat_var_decl_item_1" [v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val] i3))))), i2, (@total_spec_expr_get_value_1 v4 (first (rest (rest (inputs "stat_var_decl_item_1" [v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val] i3))))).2⟩, ⟨z4.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    have z9 : Free (@F.stat_var_decl_item_2_3 v3 v5 v6).val := assembled (k:="stat_var_decl_item_2") (xs:=[v3.val,v5.val,v6.val]) r972 ⟨z3.1, z4.2.1, z8, trivial⟩
    have h2 : Ready (.stat v0 v2 (F.stat_var_decl_item_2_3 v3 v5 v6) v7) := ⟨⟨(first (inputs "ret" [v0.val,v5.val] (first (rest (inputs "stat_var_decl_item_1" [v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val] i3))))), i2, (@total_stat_var_decl_item_2_3 v3 v5 v6 (first (inputs "stat_var_decl_item_1" [v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val] i3)) (first (rest (inputs "ret" [v0.val,v5.val] (first (rest (inputs "stat_var_decl_item_1" [v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val] i3)))))) d1).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z12 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_var_decl_item_2_3 v7 v3 (@F.ret_2 .t_value v0 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val] := projected (k:="stat_var_decl_item_2") (xs:=[v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val]) r972 i3 before.2.2
    have z4 : FreeList [v0.val,v4.val] := @expose_ret_2 .t_value v0 v4 (first (rest (rest (inputs "stat_var_decl_item_2" [v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val] i3)))) z3.2.2.1
    have z5 : Free (@F.resvalue_ref_1 v3).val := @make_resvalue_ref_1 v3 z3.2.1
    have z6 : Free (@F.spec_put_value_2 (@F.resvalue_ref_1 v3) v4).val := assembled (k:="spec_put_value") (xs:=[(@F.resvalue_ref_1 v3).val,v4.val]) r855 ⟨z5, z4.2.1, trivial⟩
    have h1 : Ready (.expr v0 v2 (F.spec_put_value_2 v3 v4) v6) := ⟨⟨(first (inputs "ret" [v0.val,v4.val] (first (rest (rest (inputs "stat_var_decl_item_2" [v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val] i3)))))), i2, (@total_spec_put_value_2 (@F.resvalue_ref_1 v3) v4 (@total_resvalue_ref_1 v3 (first (rest (inputs "stat_var_decl_item_2" [v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val] i3)))).2 (first (rest (inputs "ret" [v0.val,v4.val] (first (rest (rest (inputs "stat_var_decl_item_2" [v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val] i3)))))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z9 : Free v6.val := (firstChild prior h1).2
    have z10 : Free (@F.stat_var_decl_item_3_2 v7 v6).val := assembled (k:="stat_var_decl_item_3") (xs:=[v7.val,v6.val]) r973 ⟨z3.1, z9, trivial⟩
    have h2 : Ready (.stat v0 v2 (F.stat_var_decl_item_3_2 v7 v6) v5) := ⟨⟨(first (inputs "ret" [v0.val,v4.val] (first (rest (rest (inputs "stat_var_decl_item_2" [v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val] i3)))))), i2, (@total_stat_var_decl_item_3_2 v7 v6 (first (inputs "stat_var_decl_item_2" [v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val] i3)) d1).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z13 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun v0 _v1 _v2 v3 entry before _prior => by
    have i3 : (@F.stat_var_decl_item_3_2 v3 (@F.out_void_1 v0)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_void_1 v0).val] := projected (k:="stat_var_decl_item_3") (xs:=[v3.val,(@F.out_void_1 v0).val]) r973 i3 before.2.2
    have z4 : FreeList [v0.val] := @expose_out_void_1 v0 (first (rest (inputs "stat_var_decl_item_3" [v3.val,(@F.out_void_1 v0).val] i3))) z3.2.1
    have z5 : Free (@F.prim_string_1 v3).val := bounded_prim (@F.prim_string_1 v3) (@total_prim_string_1 v3 (first (inputs "stat_var_decl_item_3" [v3.val,(@F.out_void_1 v0).val] i3))).2
    have z6 : Free (@F.value_prim_1 (@F.prim_string_1 v3)).val := @make_value_prim_1 (@F.prim_string_1 v3) z5
    have z7 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)) z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))) z7
    have z9 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))) z4.1 z8
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))) (first (inputs "out_void" [v0.val] (first (rest (inputs "stat_var_decl_item_3" [v3.val,(@F.out_void_1 v0).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)) (@total_value_prim_1 (@F.prim_string_1 v3) (@total_prim_string_1 v3 (first (inputs "stat_var_decl_item_3" [v3.val,(@F.out_void_1 v0).val] i3))).2).2).2).2).2, z9⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_expr_1 v2)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val] := projected (k:="stat_expr") (xs:=[v2.val]) r918 i3 before.2.2
    have z4 : Free (@F.spec_expr_get_value_1 v2).val := assembled (k:="spec_expr_get_value") (xs:=[v2.val]) r724 ⟨z3.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (inputs "stat_expr" [v2.val] i3))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    have z8 : Free (@F.stat_expr_1_1 v4).val := assembled (k:="stat_expr_1") (xs:=[v4.val]) r919 ⟨z7, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_expr_1_1 v4) v3) := ⟨⟨i1, i2, (@total_stat_expr_1_1 v4 d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v3.val.ok = true := (later prior h2).1
    have z11 : Free v3.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.stat_expr_1_1 (@F.ret_2 .t_value v1 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.ret_2 .t_value v1 v3).val] := projected (k:="stat_expr_1") (xs:=[(@F.ret_2 .t_value v1 v3).val]) r919 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_ret_2 .t_value v1 v3 (first (inputs "stat_expr_1" [(@F.ret_2 .t_value v1 v3).val] i3)) z3.1
    have z5 : Free (@F.resvalue_value_1 v3).val := @make_resvalue_value_1 v3 z4.2.1
    have z6 : Free (@F.res_normal_1 (@F.resvalue_value_1 v3)).val := @make_res_normal_1 (@F.resvalue_value_1 v3) z5
    have z7 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) z4.1 z6
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "ret" [v1.val,v3.val] (first (inputs "stat_expr_1" [(@F.ret_2 .t_value v1 v3).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "stat_expr_1" [(@F.ret_2 .t_value v1 v3).val] i3)))))).2).2).2, z7⟩, noMore⟩)
  step

theorem transferFamily01 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family01 cfg g xs) : Transfer g xs :=
  Execution.Family01.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_if_3 v2 v3 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val] := projected (k:="stat_if") (xs:=[v2.val,v3.val,v4.val]) r932 i3 before.2.2
    have z4 : Free (@F.spec_to_boolean_0).val := assembled (k:="spec_to_boolean") (xs:=[]) r863 trivial
    have z5 : Free (@F.spec_expr_get_value_conv_2 (@F.spec_to_boolean_0) v2).val := assembled (k:="spec_expr_get_value_conv") (xs:=[(@F.spec_to_boolean_0).val,v2.val]) r726 ⟨z4, z3.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v2) v5) := ⟨⟨i1, i2, (@total_spec_expr_get_value_conv_2 (@F.spec_to_boolean_0) v2 (@total_spec_to_boolean_0).2 (first (inputs "stat_if" [v2.val,v3.val,v4.val] i3))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    have z9 : Free (@F.stat_if_1_3 v5 v3 v4).val := assembled (k:="stat_if_1") (xs:=[v5.val,v3.val,v4.val]) r933 ⟨z8, z3.2.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_if_1_3 v5 v3 v4) v6) := ⟨⟨i1, i2, (@total_stat_if_1_3 v5 v3 v4 d1 (first (rest (inputs "stat_if" [v2.val,v3.val,v4.val] i3))) (first (rest (rest (inputs "stat_if" [v2.val,v3.val,v4.val] i3))))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z12 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_if_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val,v3.val,v4.val] := projected (k:="stat_if_1") (xs:=[(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val,v3.val,v4.val]) r933 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val] := @expose_vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (first (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val,v3.val,v4.val] i3)) z3.1
    have h1 : Ready (.stat v1 v2 v3 v5) := ⟨⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val] (first (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val,v3.val,v4.val] i3)))), i2, (first (rest (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val,v3.val,v4.val] i3)))⟩, ⟨z4.1, before.2.1, z3.2.1⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_if_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) v3 (@F.Some_1 .t_stat v4)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.Some_1 .t_stat v4).val] := projected (k:="stat_if_1") (xs:=[(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.Some_1 .t_stat v4).val]) r933 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] := @expose_vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (first (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.Some_1 .t_stat v4).val] i3)) z3.1
    have z6 : FreeList [v4.val] := projected (k:="Some") (xs:=[v4.val]) r70 (first (rest (rest (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.Some_1 .t_stat v4).val] i3)))) z3.2.2.1
    have h1 : Ready (.stat v1 v2 v4 v5) := ⟨⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] (first (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.Some_1 .t_stat v4).val] i3)))), i2, (first (inputs "Some" [v4.val] (first (rest (rest (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.Some_1 .t_stat v4).val] i3))))))⟩, ⟨z4.1, before.2.1, z6.1⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z9 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.stat_if_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) v3 (@F.None_0 .t_stat)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.None_0 .t_stat).val] := projected (k:="stat_if_1") (xs:=[(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.None_0 .t_stat).val]) r933 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] := @expose_vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (first (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.None_0 .t_stat).val] i3)) z3.1
    have z6 : Free (@F.resvalue_empty_0).val := assembled (k:="resvalue_empty") (xs:=[]) r482 trivial
    have z7 : Free (@F.res_normal_1 (@F.resvalue_empty_0)).val := @make_res_normal_1 (@F.resvalue_empty_0) z6
    have z8 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_empty_0))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_empty_0)) z4.1 z7
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_empty_0)) (first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] (first (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.None_0 .t_stat).val] i3)))) (@total_res_normal_1 (@F.resvalue_empty_0) (@total_resvalue_empty_0).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_do_while_3 v2 v3 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val] := projected (k:="stat_do_while") (xs:=[v2.val,v3.val,v4.val]) r910 i3 before.2.2
    have z4 : Free (@F.resvalue_empty_0).val := assembled (k:="resvalue_empty") (xs:=[]) r482 trivial
    have z5 : Free (@F.stat_do_while_1_4 v2 v3 v4 (@F.resvalue_empty_0)).val := assembled (k:="stat_do_while_1") (xs:=[v2.val,v3.val,v4.val,(@F.resvalue_empty_0).val]) r911 ⟨z3.1, z3.2.1, z3.2.2.1, z4, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_do_while_1_4 v2 v3 v4 (F.resvalue_empty_0)) v5) := ⟨⟨i1, i2, (@total_stat_do_while_1_4 v2 v3 v4 (@F.resvalue_empty_0) (first (inputs "stat_do_while" [v2.val,v3.val,v4.val] i3)) (first (rest (inputs "stat_do_while" [v2.val,v3.val,v4.val] i3))) (first (rest (rest (inputs "stat_do_while" [v2.val,v3.val,v4.val] i3)))) (@total_resvalue_empty_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_do_while_1_4 v2 v3 v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val] := projected (k:="stat_do_while_1") (xs:=[v2.val,v3.val,v4.val,v5.val]) r911 i3 before.2.2
    have h1 : Ready (.stat v0 v1 v3 v6) := ⟨⟨i1, i2, (first (rest (inputs "stat_do_while_1" [v2.val,v3.val,v4.val,v5.val] i3)))⟩, ⟨before.1, before.2.1, z3.2.1⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z6 : Free v6.val := (firstChild prior h1).2
    have z7 : Free (@F.stat_do_while_2_5 v2 v3 v4 v5 v6).val := assembled (k:="stat_do_while_2") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r912 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z6, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_do_while_2_5 v2 v3 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_stat_do_while_2_5 v2 v3 v4 v5 v6 (first (inputs "stat_do_while_1" [v2.val,v3.val,v4.val,v5.val] i3)) (first (rest (inputs "stat_do_while_1" [v2.val,v3.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "stat_do_while_1" [v2.val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "stat_do_while_1" [v2.val,v3.val,v4.val,v5.val] i3))))) d1).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z10 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z10⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 entry before prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.stat_do_while_2_5 v4 v5 v6 v7 (@F.out_ter_2 v2 v8)).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] := projected (k:="stat_do_while_2") (xs:=[v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val]) r912 i3 before.2.2
    have z4 : FreeList [v2.val,v8.val] := @expose_out_ter_2 v2 v8 (first (rest (rest (rest (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] i3)))))) z3.2.2.2.2.1
    have z5 : Free (@F.res_value_1 v8).val := @make_res_value_1 v8 z4.2.1
    have z6 : Free (choose ((F.res_value_1 v8) = (F.resvalue_empty_0)) v7 (F.res_value_1 v8)).val := eitherFree ((F.res_value_1 v8) = (F.resvalue_empty_0)) v7 (@F.res_value_1 v8) z3.2.2.2.1 z5
    have z7 : Free v0.val := moved g1 z6
    have z8 : Free (@F.stat_do_while_3_5 v4 v5 v6 v0 v8).val := assembled (k:="stat_do_while_3") (xs:=[v4.val,v5.val,v6.val,v0.val,v8.val]) r913 ⟨z3.1, z3.2.1, z3.2.2.1, z7, z4.2.1, trivial⟩
    have h2 : Ready (.stat v2 v3 (F.stat_do_while_3_5 v4 v5 v6 v0 v8) v9) := ⟨⟨(first (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] i3)))))))), i2, (@total_stat_do_while_3_5 v4 v5 v6 v0 v8 (first (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] i3)) (first (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] i3))) (first (rest (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] i3)))) (transfer g1 (alternatives ((F.res_value_1 v8) = (F.resvalue_empty_0)) v7 (@F.res_value_1 v8) (first (rest (rest (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] i3))))) (by exact (@total_res_value_1 v8 (first (rest (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] i3))))))))) (by rw [widthRes v8 (Stored.resFits v8 (first (rest (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] i3))))))))))]; decide)).2))) (first (rest (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] i3)))))))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d2 : v9.val.ok = true := (firstChild prior h2).1
    have z11 : Free v9.val := (firstChild prior h2).2
    exact ⟨⟨d2, z11⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_do_while_3_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="stat_do_while_3") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r913 i3 before.2.2
    have z6 : Free (@F.stat_do_while_6_4 v2 v3 v4 v5).val := assembled (k:="stat_do_while_6") (xs:=[v2.val,v3.val,v4.val,v5.val]) r916 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_do_while_6_4 v2 v3 v4 v5) v7) := ⟨⟨i1, i2, (@total_stat_do_while_6_4 v2 v3 v4 v5 (first (rest (inputs "res_label_in" [v6.val,v2.val] (positive g1.2)))) (first (rest (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z9 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_do_while_3_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="stat_do_while_3") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r913 i3 before.2.2
    have z4 : Free (@F.stat_do_while_4_5 v2 v3 v4 v5 v6).val := assembled (k:="stat_do_while_4") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r914 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_do_while_4_5 v2 v3 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_stat_do_while_4_5 v2 v3 v4 v5 v6 (first (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)) (first (rest (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z7 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z7⟩, oneMore h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 _g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_do_while_4_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="stat_do_while_4") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r914 i3 before.2.2
    have z6 : Free (@F.res_normal_1 v5).val := @make_res_normal_1 v5 z3.2.2.2.1
    have z7 : Free (@F.out_ter_2 v0 (@F.res_normal_1 v5)).val := @make_out_ter_2 v0 (@F.res_normal_1 v5) before.1 z6
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 v5) i1 (@total_res_normal_1 v5 (first (rest (rest (rest (inputs "stat_do_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))).2).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_do_while_4_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="stat_do_while_4") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r914 i3 before.2.2
    have z4 : Free (@F.stat_do_while_5_5 v2 v3 v4 v5 v6).val := assembled (k:="stat_do_while_5") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r915 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_do_while_5_5 v2 v3 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_stat_do_while_5_5 v2 v3 v4 v5 v6 (first (inputs "stat_do_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)) (first (rest (inputs "stat_do_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "stat_do_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_do_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_do_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z7 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z7⟩, oneMore h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 _g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_do_while_5_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="stat_do_while_5") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r915 i3 before.2.2
    have z4 : Free (@F.out_ter_2 v0 v6).val := @make_out_ter_2 v0 v6 before.1 z3.2.2.2.2.1
    exact ⟨⟨(@total_out_ter_2 v0 v6 i1 (first (rest (rest (rest (rest (inputs "stat_do_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2, z4⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_do_while_5_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="stat_do_while_5") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r915 i3 before.2.2
    have z6 : Free (@F.stat_do_while_6_4 v2 v3 v4 v5).val := assembled (k:="stat_do_while_6") (xs:=[v2.val,v3.val,v4.val,v5.val]) r916 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_do_while_6_4 v2 v3 v4 v5) v7) := ⟨⟨i1, i2, (@total_stat_do_while_6_4 v2 v3 v4 v5 (first (inputs "stat_do_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)) (first (rest (inputs "stat_do_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "stat_do_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_do_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z9 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_do_while_6_4 v2 v3 v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val] := projected (k:="stat_do_while_6") (xs:=[v2.val,v3.val,v4.val,v5.val]) r916 i3 before.2.2
    have z4 : Free (@F.spec_to_boolean_0).val := assembled (k:="spec_to_boolean") (xs:=[]) r863 trivial
    have z5 : Free (@F.spec_expr_get_value_conv_2 (@F.spec_to_boolean_0) v4).val := assembled (k:="spec_expr_get_value_conv") (xs:=[(@F.spec_to_boolean_0).val,v4.val]) r726 ⟨z4, z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v4) v6) := ⟨⟨i1, i2, (@total_spec_expr_get_value_conv_2 (@F.spec_to_boolean_0) v4 (@total_spec_to_boolean_0).2 (first (rest (rest (inputs "stat_do_while_6" [v2.val,v3.val,v4.val,v5.val] i3))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    have z9 : Free (@F.stat_do_while_7_5 v2 v3 v4 v5 v6).val := assembled (k:="stat_do_while_7") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r917 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z8, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_do_while_7_5 v2 v3 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_stat_do_while_7_5 v2 v3 v4 v5 v6 (first (inputs "stat_do_while_6" [v2.val,v3.val,v4.val,v5.val] i3)) (first (rest (inputs "stat_do_while_6" [v2.val,v3.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "stat_do_while_6" [v2.val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "stat_do_while_6" [v2.val,v3.val,v4.val,v5.val] i3))))) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z12 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 entry before _prior => by
    have i3 : (@F.stat_do_while_7_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] := projected (k:="stat_do_while_7") (xs:=[v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val]) r917 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] := @expose_vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (first (rest (rest (rest (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] i3)))))) z3.2.2.2.2.1
    have z6 : Free (@F.res_normal_1 v6).val := @make_res_normal_1 v6 z3.2.2.2.1
    have z7 : Free (@F.out_ter_2 v1 (@F.res_normal_1 v6)).val := @make_out_ter_2 v1 (@F.res_normal_1 v6) z4.1 z6
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 v6) (first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] (first (rest (rest (rest (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] i3)))))))) (@total_res_normal_1 v6 (first (rest (rest (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] i3)))))).2).2, z7⟩, noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_do_while_7_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] := projected (k:="stat_do_while_7") (xs:=[v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val]) r917 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val] := @expose_vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (first (rest (rest (rest (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)))))) z3.2.2.2.2.1
    have z6 : Free (@F.stat_do_while_1_4 v3 v4 v5 v6).val := assembled (k:="stat_do_while_1") (xs:=[v3.val,v4.val,v5.val,v6.val]) r911 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, trivial⟩
    have h1 : Ready (.stat v1 v2 (F.stat_do_while_1_4 v3 v4 v5 v6) v7) := ⟨⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val] (first (rest (rest (rest (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)))))))), i2, (@total_stat_do_while_1_4 v3 v4 v5 v6 (first (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)) (first (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3))) (first (rest (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)))) (first (rest (rest (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z9 : Free v7.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_while_3 v2 v3 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val] := projected (k:="stat_while") (xs:=[v2.val,v3.val,v4.val]) r974 i3 before.2.2
    have z4 : Free (@F.resvalue_empty_0).val := assembled (k:="resvalue_empty") (xs:=[]) r482 trivial
    have z5 : Free (@F.stat_while_1_4 v2 v3 v4 (@F.resvalue_empty_0)).val := assembled (k:="stat_while_1") (xs:=[v2.val,v3.val,v4.val,(@F.resvalue_empty_0).val]) r975 ⟨z3.1, z3.2.1, z3.2.2.1, z4, trivial⟩
    have h1 : Ready (.stat v0 v1 (F.stat_while_1_4 v2 v3 v4 (F.resvalue_empty_0)) v5) := ⟨⟨i1, i2, (@total_stat_while_1_4 v2 v3 v4 (@F.resvalue_empty_0) (first (inputs "stat_while" [v2.val,v3.val,v4.val] i3)) (first (rest (inputs "stat_while" [v2.val,v3.val,v4.val] i3))) (first (rest (rest (inputs "stat_while" [v2.val,v3.val,v4.val] i3)))) (@total_resvalue_empty_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_while_1_4 v2 v3 v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val] := projected (k:="stat_while_1") (xs:=[v2.val,v3.val,v4.val,v5.val]) r975 i3 before.2.2
    have z4 : Free (@F.spec_to_boolean_0).val := assembled (k:="spec_to_boolean") (xs:=[]) r863 trivial
    have z5 : Free (@F.spec_expr_get_value_conv_2 (@F.spec_to_boolean_0) v3).val := assembled (k:="spec_expr_get_value_conv") (xs:=[(@F.spec_to_boolean_0).val,v3.val]) r726 ⟨z4, z3.2.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v3) v6) := ⟨⟨i1, i2, (@total_spec_expr_get_value_conv_2 (@F.spec_to_boolean_0) v3 (@total_spec_to_boolean_0).2 (first (rest (inputs "stat_while_1" [v2.val,v3.val,v4.val,v5.val] i3)))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    have z9 : Free (@F.stat_while_2_5 v2 v3 v4 v5 v6).val := assembled (k:="stat_while_2") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r976 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z8, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_while_2_5 v2 v3 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_stat_while_2_5 v2 v3 v4 v5 v6 (first (inputs "stat_while_1" [v2.val,v3.val,v4.val,v5.val] i3)) (first (rest (inputs "stat_while_1" [v2.val,v3.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "stat_while_1" [v2.val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "stat_while_1" [v2.val,v3.val,v4.val,v5.val] i3))))) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z12 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 entry before _prior => by
    have i3 : (@F.stat_while_2_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] := projected (k:="stat_while_2") (xs:=[v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val]) r976 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] := @expose_vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (first (rest (rest (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] i3)))))) z3.2.2.2.2.1
    have z6 : Free (@F.res_normal_1 v6).val := @make_res_normal_1 v6 z3.2.2.2.1
    have z7 : Free (@F.out_ter_2 v1 (@F.res_normal_1 v6)).val := @make_out_ter_2 v1 (@F.res_normal_1 v6) z4.1 z6
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 v6) (first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] (first (rest (rest (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] i3)))))))) (@total_res_normal_1 v6 (first (rest (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] i3)))))).2).2, z7⟩, noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_while_2_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] := projected (k:="stat_while_2") (xs:=[v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val]) r976 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val] := @expose_vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (first (rest (rest (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)))))) z3.2.2.2.2.1
    have h1 : Ready (.stat v1 v2 v5 v7) := ⟨⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val] (first (rest (rest (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)))))))), i2, (first (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3))))⟩, ⟨z4.1, before.2.1, z3.2.2.1⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z8 : Free v7.val := (firstChild prior h1).2
    have z9 : Free (@F.stat_while_3_5 v3 v4 v5 v6 v7).val := assembled (k:="stat_while_3") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val]) r977 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z8, trivial⟩
    have h2 : Ready (.stat v1 v2 (F.stat_while_3_5 v3 v4 v5 v6 v7) v8) := ⟨⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val] (first (rest (rest (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)))))))), i2, (@total_stat_while_3_5 v3 v4 v5 v6 v7 (first (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)) (first (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3))) (first (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)))) (first (rest (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3))))) d1).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d2 : v8.val.ok = true := (later prior h2).1
    have z12 : Free v8.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 entry before prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.stat_while_3_5 v4 v5 v6 v0 (@F.out_ter_2 v2 v8)).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] := projected (k:="stat_while_3") (xs:=[v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val]) r977 i3 before.2.2
    have z4 : FreeList [v2.val,v8.val] := @expose_out_ter_2 v2 v8 (first (rest (rest (rest (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] i3)))))) z3.2.2.2.2.1
    have z5 : Free (@F.res_value_1 v8).val := @make_res_value_1 v8 z4.2.1
    have z6 : Free (choose ((F.res_value_1 v8) ≠ (F.resvalue_empty_0)) (F.res_value_1 v8) v0).val := eitherFree ((F.res_value_1 v8) ≠ (F.resvalue_empty_0)) (@F.res_value_1 v8) v0 z5 z3.2.2.2.1
    have z7 : Free v7.val := moved g1 z6
    have z8 : Free (@F.stat_while_4_5 v4 v5 v6 v7 v8).val := assembled (k:="stat_while_4") (xs:=[v4.val,v5.val,v6.val,v7.val,v8.val]) r978 ⟨z3.1, z3.2.1, z3.2.2.1, z7, z4.2.1, trivial⟩
    have h2 : Ready (.stat v2 v3 (F.stat_while_4_5 v4 v5 v6 v7 v8) v9) := ⟨⟨(first (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] i3)))))))), i2, (@total_stat_while_4_5 v4 v5 v6 v7 v8 (first (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] i3)) (first (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] i3))) (first (rest (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] i3)))) (transfer g1 (alternatives ((F.res_value_1 v8) ≠ (F.resvalue_empty_0)) (@F.res_value_1 v8) v0 (by exact (@total_res_value_1 v8 (first (rest (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] i3))))))))) (by rw [widthRes v8 (Stored.resFits v8 (first (rest (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] i3))))))))))]; decide)).2) (first (rest (rest (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] i3))))))) (first (rest (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] i3)))))))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d2 : v9.val.ok = true := (firstChild prior h2).1
    have z11 : Free v9.val := (firstChild prior h2).2
    exact ⟨⟨d2, z11⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_while_4_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="stat_while_4") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r978 i3 before.2.2
    have z6 : Free (@F.stat_while_1_4 v2 v3 v4 v5).val := assembled (k:="stat_while_1") (xs:=[v2.val,v3.val,v4.val,v5.val]) r975 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_while_1_4 v2 v3 v4 v5) v7) := ⟨⟨i1, i2, (@total_stat_while_1_4 v2 v3 v4 v5 (first (rest (inputs "res_label_in" [v6.val,v2.val] (positive g1.2)))) (first (rest (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z9 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_while_4_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="stat_while_4") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r978 i3 before.2.2
    have z4 : Free (@F.stat_while_5_5 v2 v3 v4 v5 v6).val := assembled (k:="stat_while_5") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r979 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.stat v0 v1 (F.stat_while_5_5 v2 v3 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_stat_while_5_5 v2 v3 v4 v5 v6 (first (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)) (first (rest (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z7 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z7⟩, oneMore h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 _g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_while_5_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="stat_while_5") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r979 i3 before.2.2
    have z6 : Free (@F.res_normal_1 v5).val := @make_res_normal_1 v5 z3.2.2.2.1
    have z7 : Free (@F.out_ter_2 v0 (@F.res_normal_1 v5)).val := @make_out_ter_2 v0 (@F.res_normal_1 v5) before.1 z6
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 v5) i1 (@total_res_normal_1 v5 (first (rest (rest (rest (inputs "stat_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))).2).2, z7⟩, noMore⟩)
  step

end JsProof.JSCert.Typed.NoSymbols
