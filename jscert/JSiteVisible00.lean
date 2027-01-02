import JSiteVisible

namespace JsProof.JSCert.Typed.Total.Site.Visible
open Concrete Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily00 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family00 cfg g xs) : Transfer g xs :=
  Execution.Family00.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 g1 g2 g3 _scope entry prior => by
    have i1 : v2.val.ok = true := entry
    have h4 : Inputs (.expr v0 v1 (F.spec_binding_inst_4 (F.codetype_global_0) (F.None_0) v3 (F.nil_0)) v5) := ⟨(transfer g1 (@total_state_initial_0).2), (transfer g3 (@total_execution_ctx_initial_1 (@F.prog_intro_strictness_1 v3) (Stored.readStrict v3 (transfer g2 (@total_add_infos_prog_2 (@F.strictness_false_0) v2 (@total_strictness_false_0).2 i1).2)).2).2), (@total_spec_binding_inst_4 (@F.codetype_global_0) (@F.None_0 .t_object_loc) v3 (@F.nil_0 .t_value) (@total_codetype_global_0).2 (@total_None_0 .t_object_loc).2 (transfer g2 (@total_add_infos_prog_2 (@F.strictness_false_0) v2 (@total_strictness_false_0).2 i1).2) (@total_nil_0 .t_value).2).2⟩
    have d4 : v5.val.ok = true := head prior h4
    have h5 : Inputs (.prog v0 v1 (F.javascript_1_2 v5 v3) v4) := ⟨(transfer g1 (@total_state_initial_0).2), (transfer g3 (@total_execution_ctx_initial_1 (@F.prog_intro_strictness_1 v3) (Stored.readStrict v3 (transfer g2 (@total_add_infos_prog_2 (@F.strictness_false_0) v2 (@total_strictness_false_0).2 i1).2)).2).2), (@total_javascript_1_2 v5 v3 d4 (transfer g2 (@total_add_infos_prog_2 (@F.strictness_false_0) v2 (@total_strictness_false_0).2 i1).2)).2⟩
    have d5 : v4.val.ok = true := second prior h5
    exact ⟨d5, twoReady h4 h5⟩)
  (fun _v0 _v1 _v2 v3 _g1 g2 _g3 _scope _entry _prior => by
    exact ⟨(first (inputs "abort" [v3.val] (positive g2))), noneReady⟩)
  (fun _v0 v1 v2 v3 v4 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.javascript_1_2 (@F.out_void_1 v1) v3).val.ok = true := entry.2.2
    have h1 : Inputs (.prog v1 v2 v3 v4) := ⟨(first (inputs "out_void" [v1.val] (first (inputs "javascript_1" [(@F.out_void_1 v1).val,v3.val] i3)))), i2, (first (rest (inputs "javascript_1" [(@F.out_void_1 v1).val,v3.val] i3)))⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 _v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_empty_0)) i1 (@total_res_normal_1 (@F.resvalue_empty_0) (@total_resvalue_empty_0).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_prog from (@F.prog_intro_2 v2 (@F.sym38 .t_element v4 v3))).val.ok = true := entry.2.2
    have h1 : Inputs (.prog v0 v1 (F.prog_intro_2 v2 v4) v5) := ⟨i1, i2, (@total_prog_intro_2 v2 v4 (first (inputs "prog_intro" [v2.val,(@F.sym38 .t_element v4 v3).val] i3)) (first (inputs "&" [v4.val,v3.val] (first (rest (inputs "prog_intro" [v2.val,(@F.sym38 .t_element v4 v3).val] i3)))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.prog v0 v1 (F.prog_1_2 v5 v3) v6) := ⟨i1, i2, (@total_prog_1_2 v5 v3 d1 (first (rest (inputs "&" [v4.val,v3.val] (first (rest (inputs "prog_intro" [v2.val,(@F.sym38 .t_element v4 v3).val] i3))))))).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 _scope entry _prior => by
    have i3 : (@F.prog_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@F.element_func_decl_3 v4 v5 v6)).val.ok = true := entry.2.2
    exact ⟨(first (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.element_func_decl_3 v4 v5 v6).val] i3)), noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.prog_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 v4)) (@F.element_stat_1 v3)).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v1 v2 v3 v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,(@F.element_stat_1 v3).val] i3)))), i2, (first (inputs "element_stat" [v3.val] (first (rest (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,(@F.element_stat_1 v3).val] i3)))))⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.prog v1 v2 (F.prog_2_2 v4 v5) v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,(@F.element_stat_1 v3).val] i3)))), i2, (@total_prog_2_2 v4 v5 (first (inputs "res_normal" [v4.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,(@F.element_stat_1 v3).val] i3))))))) d1).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 g1 _scope entry _prior => by
    have i3 : (@F.prog_2_2 v5 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 v4 (first (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "prog_2" [v5.val,(@F.out_ter_2 v1 v3).val] i3))))) (transfer g1 (@total_res_overwrite_value_if_empty_2 v5 v3 (first (inputs "prog_2" [v5.val,(@F.out_ter_2 v1 v3).val] i3)) (first (rest (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "prog_2" [v5.val,(@F.out_ter_2 v1 v3).val] i3))))))).2)).2, noneReady⟩)
  (fun _v0 _v1 _v2 v3 _g1 g2 _g3 _gextra1 _scope _entry _prior => by
    exact ⟨(first (inputs "abort" [v3.val] (positive g2))), noneReady⟩)
  (fun v0 _v1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_empty_0)) i1 (@total_res_normal_1 (@F.resvalue_empty_0) (@total_resvalue_empty_0).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_block_1 (@F.sym41 .t_stat v3 (@F.sym47 .t_stat v2 (@F.nil_0 .t_stat))))).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_block_1 v3) v4) := ⟨i1, i2, (@total_stat_block_1 v3 (first (inputs "++" [v3.val,(@F.sym47 .t_stat v2 (@F.nil_0 .t_stat)).val] (first (inputs "stat_block" [(@F.sym41 .t_stat v3 (@F.sym47 .t_stat v2 (@F.nil_0 .t_stat))).val] i3))))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_block_1_2 v4 v2) v5) := ⟨i1, i2, (@total_stat_block_1_2 v4 v2 d1 (first (inputs "::" [v2.val,(@F.nil_0 .t_stat).val] (first (rest (inputs "++" [v3.val,(@F.sym47 .t_stat v2 (@F.nil_0 .t_stat)).val] (first (inputs "stat_block" [(@F.sym41 .t_stat v3 (@F.sym47 .t_stat v2 (@F.nil_0 .t_stat))).val] i3)))))))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_block_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 v4)) v3).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v1 v2 v3 v6) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (inputs "stat_block_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,v3.val] i3)))), i2, (first (rest (inputs "stat_block_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,v3.val] i3)))⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.stat v1 v2 (F.stat_block_2_2 v4 v6) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (inputs "stat_block_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,v3.val] i3)))), i2, (@total_stat_block_2_2 v4 v6 (first (inputs "res_normal" [v4.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (inputs "stat_block_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,v3.val] i3))))))) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _g1 _scope entry _prior => by
    have i3 : (@F.stat_block_2_2 v4 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    exact ⟨(first (rest (inputs "stat_block_2" [v4.val,(@F.out_ter_2 v1 v3).val] i3))), noneReady⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 g2 _scope entry _prior => by
    have i3 : (@F.stat_block_2_2 v5 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 v4 (first (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_block_2" [v5.val,(@F.out_ter_2 v1 v3).val] i3))))) (transfer g2 (@total_res_overwrite_value_if_empty_2 v5 v3 (first (inputs "stat_block_2" [v5.val,(@F.out_ter_2 v1 v3).val] i3)) (first (rest (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_block_2" [v5.val,(@F.out_ter_2 v1 v3).val] i3))))))).2)).2, noneReady⟩)
  (fun v0 _v1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_empty_0) i1 (@total_res_empty_0).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_var_decl_1 (@F.sym47 (.pair .t_string (.opt .t_expr)) v4 v5))).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_var_decl_item_1 v4) v3) := ⟨i1, i2, (@total_stat_var_decl_item_1 v4 (first (inputs "::" [v4.val,v5.val] (first (inputs "stat_var_decl" [(@F.sym47 (.pair .t_string (.opt .t_expr)) v4 v5).val] i3))))).2⟩
    have d1 : v3.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_var_decl_1_2 v3 v5) v2) := ⟨i1, i2, (@total_stat_var_decl_1_2 v3 v5 d1 (first (rest (inputs "::" [v4.val,v5.val] (first (inputs "stat_var_decl" [(@F.sym47 (.pair .t_string (.opt .t_expr)) v4 v5).val] i3)))))).2⟩
    have d2 : v2.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_var_decl_1_2 (@F.out_ter_2 v0 (@F.res_normal_1 v5)) v3).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v2 (F.stat_var_decl_1 v3) v4) := ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 v5).val] (first (inputs "stat_var_decl_1" [(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val] i3)))), i2, (@total_stat_var_decl_1 v3 (first (rest (inputs "stat_var_decl_1" [(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val] i3)))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_var_decl_item_1 (@F.sym42 .t_string (.opt .t_expr) v2 (@F.None_0 .t_expr))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v2)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v2))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v2)) (@total_value_prim_1 (@F.prim_string_1 v2) (@total_prim_string_1 v2 (first (inputs "," [v2.val,(@F.None_0 .t_expr).val] (first (inputs "stat_var_decl_item" [(@F.sym42 .t_string (.opt .t_expr) v2 (@F.None_0 .t_expr)).val] i3))))).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_var_decl_item_1 (@F.sym42 .t_string (.opt .t_expr) v2 (@F.Some_1 .t_expr v3))).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_identifier_resolution_2 v1 v2) v4) := ⟨i1, i2, (by exact (@total_spec_identifier_resolution_2 v1 v2 i2 (first (inputs "," [v2.val,(@F.Some_1 .t_expr v3).val] (first (inputs "stat_var_decl_item" [(@F.sym42 .t_string (.opt .t_expr) v2 (@F.Some_1 .t_expr v3)).val] i3)))) (by rw [widthContext v1 (Stored.contextFits v1 i2)]; decide)).2)⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_var_decl_item_1_3 v2 v4 v3) v5) := ⟨i1, i2, (@total_stat_var_decl_item_1_3 v2 v4 v3 (first (inputs "," [v2.val,(@F.Some_1 .t_expr v3).val] (first (inputs "stat_var_decl_item" [(@F.sym42 .t_string (.opt .t_expr) v2 (@F.Some_1 .t_expr v3)).val] i3)))) d1 (first (inputs "Some" [v3.val] (first (rest (inputs "," [v2.val,(@F.Some_1 .t_expr v3).val] (first (inputs "stat_var_decl_item" [(@F.sym42 .t_string (.opt .t_expr) v2 (@F.Some_1 .t_expr v3)).val] i3)))))))).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_var_decl_item_1_3 v3 (@F.ret_2 .t_ref v0 v5) v4).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v2 (F.spec_expr_get_value_1 v4) v6) := ⟨(first (inputs "ret" [v0.val,v5.val] (first (rest (inputs "stat_var_decl_item_1" [v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val] i3))))), i2, (@total_spec_expr_get_value_1 v4 (first (rest (rest (inputs "stat_var_decl_item_1" [v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val] i3))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v2 (F.stat_var_decl_item_2_3 v3 v5 v6) v7) := ⟨(first (inputs "ret" [v0.val,v5.val] (first (rest (inputs "stat_var_decl_item_1" [v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val] i3))))), i2, (@total_stat_var_decl_item_2_3 v3 v5 v6 (first (inputs "stat_var_decl_item_1" [v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val] i3)) (first (rest (inputs "ret" [v0.val,v5.val] (first (rest (inputs "stat_var_decl_item_1" [v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val] i3)))))) d1).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_var_decl_item_2_3 v7 v3 (@F.ret_2 .t_value v0 v4)).val.ok = true := entry.2.2
    have h1 : Inputs (.expr v0 v2 (F.spec_put_value_2 v3 v4) v6) := ⟨(first (inputs "ret" [v0.val,v4.val] (first (rest (rest (inputs "stat_var_decl_item_2" [v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val] i3)))))), i2, (@total_spec_put_value_2 (@F.resvalue_ref_1 v3) v4 (@total_resvalue_ref_1 v3 (first (rest (inputs "stat_var_decl_item_2" [v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val] i3)))).2 (first (rest (inputs "ret" [v0.val,v4.val] (first (rest (rest (inputs "stat_var_decl_item_2" [v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val] i3)))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v2 (F.stat_var_decl_item_3_2 v7 v6) v5) := ⟨(first (inputs "ret" [v0.val,v4.val] (first (rest (rest (inputs "stat_var_decl_item_2" [v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val] i3)))))), i2, (@total_stat_var_decl_item_3_2 v7 v6 (first (inputs "stat_var_decl_item_2" [v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val] i3)) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.stat_var_decl_item_3_2 v3 (@F.out_void_1 v0)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))) (first (inputs "out_void" [v0.val] (first (rest (inputs "stat_var_decl_item_3" [v3.val,(@F.out_void_1 v0).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)) (@total_value_prim_1 (@F.prim_string_1 v3) (@total_prim_string_1 v3 (first (inputs "stat_var_decl_item_3" [v3.val,(@F.out_void_1 v0).val] i3))).2).2).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_expr_1 v2)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := ⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (inputs "stat_expr" [v2.val] i3))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_expr_1_1 v4) v3) := ⟨i1, i2, (@total_stat_expr_1_1 v4 d1).2⟩
    have d2 : v3.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.stat_expr_1_1 (@F.ret_2 .t_value v1 v3)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "ret" [v1.val,v3.val] (first (inputs "stat_expr_1" [(@F.ret_2 .t_value v1 v3).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "stat_expr_1" [(@F.ret_2 .t_value v1 v3).val] i3)))))).2).2).2, noneReady⟩)
  step

theorem transferFamily01 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family01 cfg g xs) : Transfer g xs :=
  Execution.Family01.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_if_3 v2 v3 v4)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v2) v5) := ⟨i1, i2, (@total_spec_expr_get_value_conv_2 (@F.spec_to_boolean_0) v2 (@total_spec_to_boolean_0).2 (first (inputs "stat_if" [v2.val,v3.val,v4.val] i3))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_if_1_3 v5 v3 v4) v6) := ⟨i1, i2, (@total_stat_if_1_3 v5 v3 v4 d1 (first (rest (inputs "stat_if" [v2.val,v3.val,v4.val] i3))) (first (rest (rest (inputs "stat_if" [v2.val,v3.val,v4.val] i3))))).2⟩
    have d2 : v6.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_if_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) v3 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v1 v2 v3 v5) := ⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val] (first (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val,v3.val,v4.val] i3)))), i2, (first (rest (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val,v3.val,v4.val] i3)))⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_if_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) v3 (@F.Some_1 .t_stat v4)).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v1 v2 v4 v5) := ⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] (first (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.Some_1 .t_stat v4).val] i3)))), i2, (first (inputs "Some" [v4.val] (first (rest (rest (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.Some_1 .t_stat v4).val] i3))))))⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.stat_if_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) v3 (@F.None_0 .t_stat)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_empty_0)) (first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] (first (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.None_0 .t_stat).val] i3)))) (@total_res_normal_1 (@F.resvalue_empty_0) (@total_resvalue_empty_0).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_do_while_3 v2 v3 v4)).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_do_while_1_4 v2 v3 v4 (F.resvalue_empty_0)) v5) := ⟨i1, i2, (@total_stat_do_while_1_4 v2 v3 v4 (@F.resvalue_empty_0) (first (inputs "stat_do_while" [v2.val,v3.val,v4.val] i3)) (first (rest (inputs "stat_do_while" [v2.val,v3.val,v4.val] i3))) (first (rest (rest (inputs "stat_do_while" [v2.val,v3.val,v4.val] i3)))) (@total_resvalue_empty_0).2).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_do_while_1_4 v2 v3 v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 v3 v6) := ⟨i1, i2, (first (rest (inputs "stat_do_while_1" [v2.val,v3.val,v4.val,v5.val] i3)))⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_do_while_2_5 v2 v3 v4 v5 v6) v7) := ⟨i1, i2, (@total_stat_do_while_2_5 v2 v3 v4 v5 v6 (first (inputs "stat_do_while_1" [v2.val,v3.val,v4.val,v5.val] i3)) (first (rest (inputs "stat_do_while_1" [v2.val,v3.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "stat_do_while_1" [v2.val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "stat_do_while_1" [v2.val,v3.val,v4.val,v5.val] i3))))) d1).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 _scope entry prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.stat_do_while_2_5 v4 v5 v6 v7 (@F.out_ter_2 v2 v8)).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v2 v3 (F.stat_do_while_3_5 v4 v5 v6 v0 v8) v9) := ⟨(first (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] i3)))))))), i2, (@total_stat_do_while_3_5 v4 v5 v6 v0 v8 (first (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] i3)) (first (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] i3))) (first (rest (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] i3)))) (transfer g1 (alternatives ((F.res_value_1 v8) = (F.resvalue_empty_0)) v7 (@F.res_value_1 v8) (first (rest (rest (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] i3))))) (by exact (@total_res_value_1 v8 (first (rest (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] i3))))))))) (by rw [widthRes v8 (Stored.resFits v8 (first (rest (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] i3))))))))))]; decide)).2))) (first (rest (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] i3)))))))))).2⟩
    have d2 : v9.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_do_while_3_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v0 v1 (F.stat_do_while_6_4 v2 v3 v4 v5) v7) := ⟨i1, i2, (@total_stat_do_while_6_4 v2 v3 v4 v5 (first (rest (inputs "res_label_in" [v6.val,v2.val] (positive g1.2)))) (first (rest (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_do_while_3_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v0 v1 (F.stat_do_while_4_5 v2 v3 v4 v5 v6) v7) := ⟨i1, i2, (@total_stat_do_while_4_5 v2 v3 v4 v5 v6 (first (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)) (first (rest (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_do_while_4_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 v5) i1 (@total_res_normal_1 v5 (first (rest (rest (rest (inputs "stat_do_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_do_while_4_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v0 v1 (F.stat_do_while_5_5 v2 v3 v4 v5 v6) v7) := ⟨i1, i2, (@total_stat_do_while_5_5 v2 v3 v4 v5 v6 (first (inputs "stat_do_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)) (first (rest (inputs "stat_do_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "stat_do_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_do_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_do_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_do_while_5_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 v6 i1 (first (rest (rest (rest (rest (inputs "stat_do_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_do_while_5_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v0 v1 (F.stat_do_while_6_4 v2 v3 v4 v5) v7) := ⟨i1, i2, (@total_stat_do_while_6_4 v2 v3 v4 v5 (first (inputs "stat_do_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)) (first (rest (inputs "stat_do_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "stat_do_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_do_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_do_while_6_4 v2 v3 v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v4) v6) := ⟨i1, i2, (@total_spec_expr_get_value_conv_2 (@F.spec_to_boolean_0) v4 (@total_spec_to_boolean_0).2 (first (rest (rest (inputs "stat_do_while_6" [v2.val,v3.val,v4.val,v5.val] i3))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_do_while_7_5 v2 v3 v4 v5 v6) v7) := ⟨i1, i2, (@total_stat_do_while_7_5 v2 v3 v4 v5 v6 (first (inputs "stat_do_while_6" [v2.val,v3.val,v4.val,v5.val] i3)) (first (rest (inputs "stat_do_while_6" [v2.val,v3.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "stat_do_while_6" [v2.val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "stat_do_while_6" [v2.val,v3.val,v4.val,v5.val] i3))))) d1).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 _scope entry _prior => by
    have i3 : (@F.stat_do_while_7_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 v6) (first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] (first (rest (rest (rest (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] i3)))))))) (@total_res_normal_1 v6 (first (rest (rest (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] i3)))))).2).2, noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_do_while_7_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v1 v2 (F.stat_do_while_1_4 v3 v4 v5 v6) v7) := ⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val] (first (rest (rest (rest (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)))))))), i2, (@total_stat_do_while_1_4 v3 v4 v5 v6 (first (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)) (first (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3))) (first (rest (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)))) (first (rest (rest (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)))))).2⟩
    have d1 : v7.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_while_3 v2 v3 v4)).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_while_1_4 v2 v3 v4 (F.resvalue_empty_0)) v5) := ⟨i1, i2, (@total_stat_while_1_4 v2 v3 v4 (@F.resvalue_empty_0) (first (inputs "stat_while" [v2.val,v3.val,v4.val] i3)) (first (rest (inputs "stat_while" [v2.val,v3.val,v4.val] i3))) (first (rest (rest (inputs "stat_while" [v2.val,v3.val,v4.val] i3)))) (@total_resvalue_empty_0).2).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_while_1_4 v2 v3 v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v3) v6) := ⟨i1, i2, (@total_spec_expr_get_value_conv_2 (@F.spec_to_boolean_0) v3 (@total_spec_to_boolean_0).2 (first (rest (inputs "stat_while_1" [v2.val,v3.val,v4.val,v5.val] i3)))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_while_2_5 v2 v3 v4 v5 v6) v7) := ⟨i1, i2, (@total_stat_while_2_5 v2 v3 v4 v5 v6 (first (inputs "stat_while_1" [v2.val,v3.val,v4.val,v5.val] i3)) (first (rest (inputs "stat_while_1" [v2.val,v3.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "stat_while_1" [v2.val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "stat_while_1" [v2.val,v3.val,v4.val,v5.val] i3))))) d1).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 _scope entry _prior => by
    have i3 : (@F.stat_while_2_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 v6) (first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] (first (rest (rest (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] i3)))))))) (@total_res_normal_1 v6 (first (rest (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] i3)))))).2).2, noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_while_2_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v1 v2 v5 v7) := ⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val] (first (rest (rest (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)))))))), i2, (first (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3))))⟩
    have d1 : v7.val.ok = true := head prior h1
    have h2 : Inputs (.stat v1 v2 (F.stat_while_3_5 v3 v4 v5 v6 v7) v8) := ⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val] (first (rest (rest (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)))))))), i2, (@total_stat_while_3_5 v3 v4 v5 v6 v7 (first (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)) (first (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3))) (first (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3)))) (first (rest (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] i3))))) d1).2⟩
    have d2 : v8.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 _scope entry prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.stat_while_3_5 v4 v5 v6 v0 (@F.out_ter_2 v2 v8)).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v2 v3 (F.stat_while_4_5 v4 v5 v6 v7 v8) v9) := ⟨(first (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] i3)))))))), i2, (@total_stat_while_4_5 v4 v5 v6 v7 v8 (first (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] i3)) (first (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] i3))) (first (rest (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] i3)))) (transfer g1 (alternatives ((F.res_value_1 v8) ≠ (F.resvalue_empty_0)) (@F.res_value_1 v8) v0 (by exact (@total_res_value_1 v8 (first (rest (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] i3))))))))) (by rw [widthRes v8 (Stored.resFits v8 (first (rest (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] i3))))))))))]; decide)).2) (first (rest (rest (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] i3))))))) (first (rest (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] i3)))))))))).2⟩
    have d2 : v9.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_while_4_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v0 v1 (F.stat_while_1_4 v2 v3 v4 v5) v7) := ⟨i1, i2, (@total_stat_while_1_4 v2 v3 v4 v5 (first (rest (inputs "res_label_in" [v6.val,v2.val] (positive g1.2)))) (first (rest (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_while_4_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v0 v1 (F.stat_while_5_5 v2 v3 v4 v5 v6) v7) := ⟨i1, i2, (@total_stat_while_5_5 v2 v3 v4 v5 v6 (first (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)) (first (rest (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_while_5_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 v5) i1 (@total_res_normal_1 v5 (first (rest (rest (rest (inputs "stat_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))).2).2, noneReady⟩)
  step

theorem transferFamily02 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family02 cfg g xs) : Transfer g xs :=
  Execution.Family02.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_while_5_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v0 v1 (F.stat_while_6_5 v2 v3 v4 v5 v6) v7) := ⟨i1, i2, (@total_stat_while_6_5 v2 v3 v4 v5 v6 (first (inputs "stat_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)) (first (rest (inputs "stat_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "stat_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_while_6_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 v6 i1 (first (rest (rest (rest (rest (inputs "stat_while_6" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_while_6_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v0 v1 (F.stat_while_1_4 v2 v3 v4 v5) v7) := ⟨i1, i2, (@total_stat_while_1_4 v2 v3 v4 v5 (first (inputs "stat_while_6" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)) (first (rest (inputs "stat_while_6" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "stat_while_6" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_while_6" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_for_5 v2 (@F.None_0 .t_expr) v3 v4 v5)).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_for_2_5 v2 (F.resvalue_empty_0) v3 v4 v5) v6) := ⟨i1, i2, (@total_stat_for_2_5 v2 (@F.resvalue_empty_0) v3 v4 v5 (first (inputs "stat_for" [v2.val,(@F.None_0 .t_expr).val,v3.val,v4.val,v5.val] i3)) (@total_resvalue_empty_0).2 (first (rest (rest (inputs "stat_for" [v2.val,(@F.None_0 .t_expr).val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "stat_for" [v2.val,(@F.None_0 .t_expr).val,v3.val,v4.val,v5.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for" [v2.val,(@F.None_0 .t_expr).val,v3.val,v4.val,v5.val] i3))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_for_5 v2 (@F.Some_1 .t_expr v3) v4 v5 v6)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_1 v3) v8) := ⟨i1, i2, (@total_spec_expr_get_value_1 v3 (first (inputs "Some" [v3.val] (first (rest (inputs "stat_for" [v2.val,(@F.Some_1 .t_expr v3).val,v4.val,v5.val,v6.val] i3)))))).2⟩
    have d1 : v8.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_for_1_5 v2 v8 v4 v5 v6) v7) := ⟨i1, i2, (@total_stat_for_1_5 v2 v8 v4 v5 v6 (first (inputs "stat_for" [v2.val,(@F.Some_1 .t_expr v3).val,v4.val,v5.val,v6.val] i3)) d1 (first (rest (rest (inputs "stat_for" [v2.val,(@F.Some_1 .t_expr v3).val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_for" [v2.val,(@F.Some_1 .t_expr v3).val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for" [v2.val,(@F.Some_1 .t_expr v3).val,v4.val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_1_5 v3 (@F.ret_2 .t_value v1 v4) v5 v6 v7).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v1 v2 (F.stat_for_2_5 v3 (F.resvalue_empty_0) v5 v6 v7) v8) := ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "stat_for_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] i3))))), i2, (@total_stat_for_2_5 v3 (@F.resvalue_empty_0) v5 v6 v7 (first (inputs "stat_for_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] i3)) (@total_resvalue_empty_0).2 (first (rest (rest (inputs "stat_for_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] i3)))) (first (rest (rest (rest (inputs "stat_for_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] i3))))))).2⟩
    have d1 : v8.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_2_5 v2 v3 (@F.None_0 .t_expr) v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_for_4_5 v2 v3 (F.None_0) v4 v5) v6) := ⟨i1, i2, (@total_stat_for_4_5 v2 v3 (@F.None_0 .t_expr) v4 v5 (first (inputs "stat_for_2" [v2.val,v3.val,(@F.None_0 .t_expr).val,v4.val,v5.val] i3)) (first (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.None_0 .t_expr).val,v4.val,v5.val] i3))) (@total_None_0 .t_expr).2 (first (rest (rest (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.None_0 .t_expr).val,v4.val,v5.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.None_0 .t_expr).val,v4.val,v5.val] i3))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_2_5 v2 v3 (@F.Some_1 .t_expr v4) v5 v6).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v4) v8) := ⟨i1, i2, (@total_spec_expr_get_value_conv_2 (@F.spec_to_boolean_0) v4 (@total_spec_to_boolean_0).2 (first (inputs "Some" [v4.val] (first (rest (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val] i3))))))).2⟩
    have d1 : v8.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_for_3_6 v2 v3 v4 v8 v5 v6) v7) := ⟨i1, i2, (@total_stat_for_3_6 v2 v3 v4 v8 v5 v6 (first (inputs "stat_for_2" [v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val] i3)) (first (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val] i3))) (first (inputs "Some" [v4.val] (first (rest (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val] i3)))))) d1 (first (rest (rest (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 v7 _scope entry _prior => by
    have i3 : (@F.stat_for_3_6 v3 v4 v5 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) v6 v7).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_normal_1 v4) (first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] (first (rest (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v6.val,v7.val] i3))))))) (@total_res_normal_1 v4 (first (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v6.val,v7.val] i3)))).2).2, noneReady⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_3_6 v3 v4 v5 (@F.vret_2 v1 v6) v7 v8).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v1 v2 (F.stat_for_4_5 v3 v4 (F.Some_1 v5) v7 v8) v9) := ⟨(first (inputs "vret" [v1.val,v6.val] (first (rest (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] i3))))))), i2, (@total_stat_for_4_5 v3 v4 (@F.Some_1 .t_expr v5) v7 v8 (first (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] i3)) (first (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] i3))) (@total_Some_1 .t_expr v5 (first (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] i3))))).2 (first (rest (rest (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] i3)))))))).2⟩
    have d2 : v9.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_4_5 v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 v6 v8) := ⟨i1, i2, (first (rest (rest (rest (rest (inputs "stat_for_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))⟩
    have d1 : v8.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_for_5_6 v2 v3 v4 v8 v5 v6) v7) := ⟨i1, i2, (@total_stat_for_5_6 v2 v3 v4 v8 v5 v6 (first (inputs "stat_for_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)) (first (rest (inputs "stat_for_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (first (rest (rest (inputs "stat_for_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) d1 (first (rest (rest (rest (inputs "stat_for_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for_4" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_5_6 v3 v4 v7 (@F.out_ter_2 v1 v6) v8 v9).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v1 v2 (F.stat_for_6_6 v3 v5 v7 v8 v9 v6) v10) := ⟨(first (inputs "out_ter" [v1.val,v6.val] (first (rest (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3))))))), i2, (@total_stat_for_6_6 v3 v5 v7 v8 v9 v6 (first (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3)) (transfer g1 (alternatives ((F.res_value_1 v6) ≠ (F.resvalue_empty_0)) (@F.res_value_1 v6) v4 (by exact (@total_res_value_1 v6 (first (rest (inputs "out_ter" [v1.val,v6.val] (first (rest (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3)))))))) (by rw [widthRes v6 (Stored.resFits v6 (first (rest (inputs "out_ter" [v1.val,v6.val] (first (rest (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3)))))))))]; decide)).2) (first (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3))))) (first (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3)))) (first (rest (rest (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3))))))) (first (rest (inputs "out_ter" [v1.val,v6.val] (first (rest (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] i3))))))))).2⟩
    have d2 : v10.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 _g1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_for_6_6 v2 v3 v5 v6 v7 v4).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 v3) i1 (@total_res_normal_1 v3 (first (rest (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3)))).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_6_6 v2 v3 v5 v6 v7 v4).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v0 v1 (F.stat_for_7_6 v2 v3 v5 v6 v7 v4) v8) := ⟨i1, i2, (@total_stat_for_7_6 v2 v3 v5 v6 v7 v4 (first (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3)) (first (rest (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3))) (first (rest (rest (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3)))) (first (rest (rest (rest (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3)))))))).2⟩
    have d2 : v8.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 _g1 _g2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_for_7_6 v2 v3 v5 v6 v7 v4).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 v4 i1 (first (rest (rest (rest (rest (rest (inputs "stat_for_7" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3)))))))).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_7_6 v2 v3 v5 v6 v7 v4).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v0 v1 (F.stat_for_8_5 v2 v3 v5 v6 v7) v8) := ⟨i1, i2, (@total_stat_for_8_5 v2 v3 v5 v6 v7 (first (inputs "stat_for_7" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3)) (first (rest (inputs "stat_for_7" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3))) (first (rest (rest (inputs "stat_for_7" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3)))) (first (rest (rest (rest (inputs "stat_for_7" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for_7" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] i3))))))).2⟩
    have d2 : v8.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_8_5 v2 v3 v4 (@F.None_0 .t_expr) v5).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_for_2_5 v2 v3 v4 (F.None_0) v5) v6) := ⟨i1, i2, (@total_stat_for_2_5 v2 v3 v4 (@F.None_0 .t_expr) v5 (first (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.None_0 .t_expr).val,v5.val] i3)) (first (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.None_0 .t_expr).val,v5.val] i3))) (first (rest (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.None_0 .t_expr).val,v5.val] i3)))) (@total_None_0 .t_expr).2 (first (rest (rest (rest (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.None_0 .t_expr).val,v5.val] i3))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_8_5 v2 v3 v4 (@F.Some_1 .t_expr v5) v6).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_1 v5) v8) := ⟨i1, i2, (@total_spec_expr_get_value_1 v5 (first (inputs "Some" [v5.val] (first (rest (rest (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val] i3)))))))).2⟩
    have d1 : v8.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_for_9_6 v2 v3 v4 v5 v8 v6) v7) := ⟨i1, i2, (@total_stat_for_9_6 v2 v3 v4 v5 v8 v6 (first (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val] i3)) (first (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val] i3))) (first (rest (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val] i3)))) (first (inputs "Some" [v5.val] (first (rest (rest (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val] i3))))))) d1 (first (rest (rest (rest (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_9_6 v3 v4 v6 v7 (@F.vret_2 v1 v5) v8).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v1 v2 (F.stat_for_2_5 v3 v4 v6 (F.Some_1 v7) v8) v9) := ⟨(first (inputs "vret" [v1.val,v5.val] (first (rest (rest (rest (rest (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] i3)))))))), i2, (@total_stat_for_2_5 v3 v4 v6 (@F.Some_1 .t_expr v7) v8 (first (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] i3)) (first (rest (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] i3))) (first (rest (rest (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] i3)))) (@total_Some_1 .t_expr v7 (first (rest (rest (rest (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] i3)))))).2 (first (rest (rest (rest (rest (rest (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] i3)))))))).2⟩
    have d1 : v9.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_for_var_5 v2 v3 v4 v5 v6)).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_var_decl_1 v3) v8) := ⟨i1, i2, (@total_stat_var_decl_1 v3 (first (rest (inputs "stat_for_var" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))).2⟩
    have d1 : v8.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_for_var_1_5 v8 v2 v4 v5 v6) v7) := ⟨i1, i2, (@total_stat_for_var_1_5 v8 v2 v4 v5 v6 d1 (first (inputs "stat_for_var" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)) (first (rest (rest (inputs "stat_for_var" [v2.val,v3.val,v4.val,v5.val,v6.val] i3)))) (first (rest (rest (rest (inputs "stat_for_var" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for_var" [v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _gextra1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_for_var_1_5 (@F.out_ter_2 v1 v3) v4 v5 v6 v7).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v1 v2 (F.stat_for_2_5 v4 (F.resvalue_empty_0) v5 v6 v7) v8) := ⟨(first (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_for_var_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] i3)))), i2, (@total_stat_for_2_5 v4 (@F.resvalue_empty_0) v5 v6 v7 (first (rest (inputs "stat_for_var_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] i3))) (@total_resvalue_empty_0).2 (first (rest (rest (inputs "stat_for_var_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] i3)))) (first (rest (rest (rest (inputs "stat_for_var_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_for_var_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] i3))))))).2⟩
    have d1 : v8.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (show E .t_ext_stat from (@F.stat_continue_1 v2)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_continue_1 v2) i1 (@total_res_continue_1 v2 (first (inputs "stat_continue" [v2.val] i3))).2).2, noneReady⟩)
  (fun v0 _v1 v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (show E .t_ext_stat from (@F.stat_break_1 v2)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_break_1 v2) i1 (@total_res_break_1 v2 (first (inputs "stat_break" [v2.val] i3))).2).2, noneReady⟩)
  (fun v0 _v1 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    exact ⟨(@total_out_ter_2 v0 (@F.res_return_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) i1 (@total_res_return_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2).2, noneReady⟩)
  step

theorem transferFamily03 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : ParserOK cfg) (step : Execution.Family03 cfg g xs) : Transfer g xs :=
  Execution.Family03.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_return_1 (@F.Some_1 .t_expr v2))).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := ⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (inputs "Some" [v2.val] (first (inputs "stat_return" [(@F.Some_1 .t_expr v2).val] i3))))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_return_1_1 v4) v3) := ⟨i1, i2, (@total_stat_return_1_1 v4 d1).2⟩
    have d2 : v3.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 _v2 v3 _scope entry _prior => by
    have i3 : (@F.stat_return_1_1 (@F.ret_2 .t_value v1 v3)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v1 (@F.res_return_1 (@F.resvalue_value_1 v3)) (first (inputs "ret" [v1.val,v3.val] (first (inputs "stat_return_1" [(@F.ret_2 .t_value v1 v3).val] i3)))) (@total_res_return_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "stat_return_1" [(@F.ret_2 .t_value v1 v3).val] i3)))))).2).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_with_2 v2 v3)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_object_0) v2) v4) := ⟨i1, i2, (@total_spec_expr_get_value_conv_2 (@F.spec_to_object_0) v2 (@total_spec_to_object_0).2 (first (inputs "stat_with" [v2.val,v3.val] i3))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_with_1_2 v3 v4) v5) := ⟨i1, i2, (@total_stat_with_1_2 v3 v4 (first (rest (inputs "stat_with" [v2.val,v3.val] i3))) d1).2⟩
    have d2 : v5.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 g2 g3 _scope entry prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.stat_with_1_2 v4 (@F.vret_2 v1 (@F.value_object_1 v5))).val.ok = true := entry.2.2
    have h4 : Inputs (.stat v2 v9 v4 v6) := ⟨(first (rest (inputs "," [v8.val,v2.val] (transfer g2 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v1 (Stored.stateFits v1 (first (inputs "vret" [v1.val,(@F.value_object_1 v5).val] (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3)))))); exact (@total_lexical_env_alloc_object_4 v1 v7 v5 (@F.provide_this_true_0) (first (inputs "vret" [v1.val,(@F.value_object_1 v5).val] (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3))))) (transfer g1 (by exact (@total_execution_ctx_lexical_env_1 v3 i2 (by rw [widthContext v3 (Stored.contextFits v3 i2)]; decide)).2)) (Witness.total v5 rfl) (@total_provide_this_true_0).2 (by rw [widthState v1 (Stored.stateFits v1 (first (inputs "vret" [v1.val,(@F.value_object_1 v5).val] (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3))))))]; decide) w_0_0 w_0_1).2))))), (transfer g3 (@total_execution_ctx_with_lex_2 v3 v8 i2 (first (inputs "," [v8.val,v2.val] (transfer g2 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v1 (Stored.stateFits v1 (first (inputs "vret" [v1.val,(@F.value_object_1 v5).val] (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3)))))); exact (@total_lexical_env_alloc_object_4 v1 v7 v5 (@F.provide_this_true_0) (first (inputs "vret" [v1.val,(@F.value_object_1 v5).val] (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3))))) (transfer g1 (by exact (@total_execution_ctx_lexical_env_1 v3 i2 (by rw [widthContext v3 (Stored.contextFits v3 i2)]; decide)).2)) (Witness.total v5 rfl) (@total_provide_this_true_0).2 (by rw [widthState v1 (Stored.stateFits v1 (first (inputs "vret" [v1.val,(@F.value_object_1 v5).val] (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3))))))]; decide) w_0_0 w_0_1).2))))).2), (first (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] i3))⟩
    have d4 : v6.val.ok = true := head prior h4
    exact ⟨d4, oneReady h4⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_stat from (@F.stat_switch_3 v5 v2 v4)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_1 v2) v6) := ⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (rest (inputs "stat_switch" [v5.val,v2.val,v4.val] i3)))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_switch_1_3 v6 v5 v4) v3) := ⟨i1, i2, (@total_stat_switch_1_3 v6 v5 v4 d1 (first (inputs "stat_switch" [v5.val,v2.val,v4.val] i3)) (first (rest (rest (inputs "stat_switch" [v5.val,v2.val,v4.val] i3))))).2⟩
    have d2 : v3.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_1_3 (@F.ret_2 .t_value v0 v3) v7 (@F.switchbody_nodefault_1 v6)).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v2 (F.stat_switch_nodefault_1_3 v3 (F.resvalue_empty_0) v6) v5) := ⟨(first (inputs "ret" [v0.val,v3.val] (first (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val] i3)))), i2, (@total_stat_switch_nodefault_1_3 v3 (@F.resvalue_empty_0) v6 (first (rest (inputs "ret" [v0.val,v3.val] (first (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val] i3))))) (@total_resvalue_empty_0).2 (first (inputs "switchbody_nodefault" [v6.val] (first (rest (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val] i3))))))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v2 (F.stat_switch_2_2 v5 v7) v4) := ⟨(first (inputs "ret" [v0.val,v3.val] (first (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val] i3)))), i2, (@total_stat_switch_2_2 v5 v7 d1 (first (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val] i3)))).2⟩
    have d2 : v4.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_1_3 (@F.ret_2 .t_value v0 v5) v9 (@F.switchbody_withdefault_3 v6 v8 v7)).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v2 (F.stat_switch_default_A_1_6 (F.false_0) v5 (F.resvalue_empty_0) v6 v8 v7) v4) := ⟨(first (inputs "ret" [v0.val,v5.val] (first (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] i3)))), i2, (@total_stat_switch_default_A_1_6 (@F.false_0) v5 (@F.resvalue_empty_0) v6 v8 v7 (@total_false_0).2 (first (rest (inputs "ret" [v0.val,v5.val] (first (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] i3))))) (@total_resvalue_empty_0).2 (first (inputs "switchbody_withdefault" [v6.val,v8.val,v7.val] (first (rest (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] i3)))))) (first (rest (inputs "switchbody_withdefault" [v6.val,v8.val,v7.val] (first (rest (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] i3))))))) (first (rest (rest (inputs "switchbody_withdefault" [v6.val,v8.val,v7.val] (first (rest (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] i3))))))))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v2 (F.stat_switch_2_2 v4 v9) v3) := ⟨(first (inputs "ret" [v0.val,v5.val] (first (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] i3)))), i2, (@total_stat_switch_2_2 v4 v9 d1 (first (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] i3)))).2⟩
    have d2 : v3.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun v0 _v1 _v2 v3 v4 v5 v6 g1 _g2 _scope entry _prior => by
    have i3 : (@F.stat_switch_2_2 (@F.out_ter_2 v0 v3) v6).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 v4) (first (inputs "out_ter" [v0.val,v3.val] (first (inputs "stat_switch_2" [(@F.out_ter_2 v0 v3).val,v6.val] i3)))) (@total_res_normal_1 v4 (first (rest (inputs "res_intro" [(@F.restype_break_0).val,v4.val,v5.val] (transfer g1.symm (first (rest (inputs "out_ter" [v0.val,v3.val] (first (inputs "stat_switch_2" [(@F.out_ter_2 v0 v3).val,v6.val] i3)))))))))).2).2, noneReady⟩)
  (fun _v0 v1 _v2 v3 v4 _scope entry _prior => by
    have i3 : (@F.stat_switch_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) v4).val.ok = true := entry.2.2
    exact ⟨(first (inputs "stat_switch_2" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] i3)), noneReady⟩)
  (fun v0 v1 v2 v3 v4 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_nodefault_1_3 v2 v3 (@F.nil_0 .t_switchclause)).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_switch_nodefault_5_2 v3 (F.nil_0)) v4) := ⟨i1, i2, (@total_stat_switch_nodefault_5_2 v3 (@F.nil_0 .t_switchclause) (first (rest (inputs "stat_switch_nodefault_1" [v2.val,v3.val,(@F.nil_0 .t_switchclause).val] i3))) (@total_nil_0 .t_switchclause).2).2⟩
    have d1 : v4.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_nodefault_1_3 v3 v4 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6)).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_1 v2) v8) := ⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (inputs "switchclause_intro" [v2.val,v5.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v6.val] (first (rest (rest (inputs "stat_switch_nodefault_1" [v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6).val] i3))))))))).2⟩
    have d1 : v8.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_switch_nodefault_2_5 v8 v3 v4 v5 v6) v7) := ⟨i1, i2, (@total_stat_switch_nodefault_2_5 v8 v3 v4 v5 v6 d1 (first (inputs "stat_switch_nodefault_1" [v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6).val] i3)) (first (rest (inputs "stat_switch_nodefault_1" [v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6).val] i3))) (first (rest (inputs "switchclause_intro" [v2.val,v5.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v6.val] (first (rest (rest (inputs "stat_switch_nodefault_1" [v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6).val] i3))))))))) (first (rest (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v6.val] (first (rest (rest (inputs "stat_switch_nodefault_1" [v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6).val] i3)))))))).2⟩
    have d2 : v7.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_nodefault_2_5 (@F.ret_2 .t_value v1 v5) v4 v6 v7 v8).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v1 v2 (F.stat_switch_nodefault_3_5 v3 v4 v6 v7 v8) v9) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] i3)))), i2, (@total_stat_switch_nodefault_3_5 v3 v4 v6 v7 v8 (transfer g1 (@total_strict_equality_test_2 v5 v4 (first (rest (inputs "ret" [v1.val,v5.val] (first (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] i3))))) (first (rest (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] i3)))).2) (first (rest (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] i3))) (first (rest (rest (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] i3)))) (first (rest (rest (rest (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] i3))))))).2⟩
    have d2 : v9.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_nodefault_3_5 (@F.false_0) v2 v3 v5 v4).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_switch_nodefault_1_3 v2 v3 v4) v6) := ⟨i1, i2, (@total_stat_switch_nodefault_1_3 v2 v3 v4 (first (rest (inputs "stat_switch_nodefault_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val] i3))) (first (rest (rest (inputs "stat_switch_nodefault_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val] i3)))) (first (rest (rest (rest (rest (inputs "stat_switch_nodefault_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val] i3))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_nodefault_3_5 (@F.true_0) v6 v7 v2 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_block_1 v2) v4) := ⟨i1, i2, (@total_stat_block_1 v2 (first (rest (rest (rest (inputs "stat_switch_nodefault_3" [(@F.true_0).val,v6.val,v7.val,v2.val,v5.val] i3)))))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_switch_nodefault_4_2 v4 v5) v3) := ⟨i1, i2, (@total_stat_switch_nodefault_4_2 v4 v5 d1 (first (rest (rest (rest (rest (inputs "stat_switch_nodefault_3" [(@F.true_0).val,v6.val,v7.val,v2.val,v5.val] i3))))))).2⟩
    have d2 : v3.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_nodefault_4_2 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) v4).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v1 v2 (F.stat_switch_nodefault_5_2 v3 v4) v5) := ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "stat_switch_nodefault_4" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] i3)))), i2, (@total_stat_switch_nodefault_5_2 v3 v4 (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "stat_switch_nodefault_4" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] i3))))))) (first (rest (inputs "stat_switch_nodefault_4" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] i3)))).2⟩
    have d1 : v5.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 _v1 v2 _scope entry _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.stat_switch_nodefault_5_2 v2 (@F.nil_0 .t_switchclause)).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 (@F.res_normal_1 v2) i1 (@total_res_normal_1 v2 (first (inputs "stat_switch_nodefault_5" [v2.val,(@F.nil_0 .t_switchclause).val] i3))).2).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_nodefault_5_2 v6 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5)).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_block_1 v2) v4) := ⟨i1, i2, (@total_stat_block_1 v2 (first (rest (inputs "switchclause_intro" [v7.val,v2.val] (first (inputs "::" [(@F.switchclause_intro_2 v7 v2).val,v5.val] (first (rest (inputs "stat_switch_nodefault_5" [v6.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5).val] i3))))))))).2⟩
    have d1 : v4.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_switch_nodefault_6_3 v6 v4 v5) v3) := ⟨i1, i2, (@total_stat_switch_nodefault_6_3 v6 v4 v5 (first (inputs "stat_switch_nodefault_5" [v6.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5).val] i3)) d1 (first (rest (inputs "::" [(@F.switchclause_intro_2 v7 v2).val,v5.val] (first (rest (inputs "stat_switch_nodefault_5" [v6.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5).val] i3))))))).2⟩
    have d2 : v3.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _gextra1 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_nodefault_6_3 v4 (@F.out_ter_2 v1 v3) v6).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v1 v2 (F.stat_switch_nodefault_5_2 v5 v6) v7) := ⟨(first (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_switch_nodefault_6" [v4.val,(@F.out_ter_2 v1 v3).val,v6.val] i3))))), i2, (@total_stat_switch_nodefault_5_2 v5 v6 (transfer g1 (alternatives ((F.res_value_1 v3) ≠ (F.resvalue_empty_0)) (@F.res_value_1 v3) v4 (by exact (@total_res_value_1 v3 (first (rest (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_switch_nodefault_6" [v4.val,(@F.out_ter_2 v1 v3).val,v6.val] i3)))))) (by rw [widthRes v3 (Stored.resFits v3 (first (rest (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_switch_nodefault_6" [v4.val,(@F.out_ter_2 v1 v3).val,v6.val] i3)))))))]; decide)).2) (first (inputs "stat_switch_nodefault_6" [v4.val,(@F.out_ter_2 v1 v3).val,v6.val] i3)))) (first (rest (rest (inputs "stat_switch_nodefault_6" [v4.val,(@F.out_ter_2 v1 v3).val,v6.val] i3))))).2⟩
    have d2 : v7.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  (fun v0 _v1 _v2 v3 v4 v5 v6 g1 _g2 g3 _scope entry _prior => by
    have i3 : (@F.stat_switch_nodefault_6_3 v6 (@F.out_ter_2 v0 v3) v5).val.ok = true := entry.2.2
    exact ⟨(@total_out_ter_2 v0 v4 (first (inputs "out_ter" [v0.val,v3.val] (first (rest (inputs "stat_switch_nodefault_6" [v6.val,(@F.out_ter_2 v0 v3).val,v5.val] i3))))) (transfer g3 (@total_res_overwrite_value_if_empty_2 v6 v3 (first (inputs "stat_switch_nodefault_6" [v6.val,(@F.out_ter_2 v0 v3).val,v5.val] i3)) (first (inputs "abrupt_res" [v3.val] (positive g1)))).2)).2, noneReady⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_A_1_6 (@F.true_0) v2 v3 (@F.nil_0 .t_switchclause) v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_switch_default_5_4 v2 v3 v4 v5) v6) := ⟨i1, i2, (@total_stat_switch_default_5_4 v2 v3 v4 v5 (first (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] i3))) (first (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] i3)))) (first (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] i3)))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_A_1_6 (@F.false_0) v2 v3 (@F.nil_0 .t_switchclause) v4 v5).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_switch_default_B_1_4 v2 v3 v4 v5) v6) := ⟨i1, i2, (@total_stat_switch_default_B_1_4 v2 v3 v4 v5 (first (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] i3))) (first (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] i3)))) (first (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] i3)))))))).2⟩
    have d1 : v6.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_A_1_6 (@F.true_0) v4 v5 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8) v7 v9).val.ok = true := entry.2.2
    have h1 : Inputs (.stat v0 v1 (F.stat_switch_default_A_4_6 v5 v4 v6 v8 v7 v9) v3) := ⟨i1, i2, (@total_stat_switch_default_A_4_6 v5 v4 v6 v8 v7 v9 (first (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] i3)))) (first (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] i3))) (first (rest (inputs "switchclause_intro" [v2.val,v6.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v6).val,v8.val] (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] i3)))))))))) (first (rest (inputs "::" [(@F.switchclause_intro_2 v2 v6).val,v8.val] (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] i3)))))))) (first (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] i3)))))))).2⟩
    have d1 : v3.val.ok = true := head prior h1
    exact ⟨d1, oneReady h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 _scope entry prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_A_1_6 (@F.false_0) v3 v4 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7) v6 v8).val.ok = true := entry.2.2
    have h1 : Inputs (.spec v0 v1 (F.spec_expr_get_value_1 v2) v9) := ⟨i1, i2, (@total_spec_expr_get_value_1 v2 (first (inputs "switchclause_intro" [v2.val,v5.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v7.val] (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] i3)))))))))).2⟩
    have d1 : v9.val.ok = true := head prior h1
    have h2 : Inputs (.stat v0 v1 (F.stat_switch_default_A_2_7 v9 v3 v4 v5 v7 v6 v8) v10) := ⟨i1, i2, (@total_stat_switch_default_A_2_7 v9 v3 v4 v5 v7 v6 v8 d1 (first (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] i3))) (first (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] i3)))) (first (rest (inputs "switchclause_intro" [v2.val,v5.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v7.val] (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] i3)))))))))) (first (rest (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v7.val] (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] i3)))))))) (first (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] i3)))))))).2⟩
    have d2 : v10.val.ok = true := second prior h2
    exact ⟨d2, twoReady h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 g1 _scope entry prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.stat_switch_default_A_2_7 (@F.ret_2 .t_value v1 v5) v4 v6 v7 v8 v9 v10).val.ok = true := entry.2.2
    have h2 : Inputs (.stat v1 v2 (F.stat_switch_default_A_3_7 v3 v4 v6 v7 v8 v9 v10) v11) := ⟨(first (inputs "ret" [v1.val,v5.val] (first (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3)))), i2, (@total_stat_switch_default_A_3_7 v3 v4 v6 v7 v8 v9 v10 (transfer g1 (@total_strict_equality_test_2 v5 v4 (first (rest (inputs "ret" [v1.val,v5.val] (first (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3))))) (first (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3)))).2) (first (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3))) (first (rest (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3)))) (first (rest (rest (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3))))) (first (rest (rest (rest (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3))))))) (first (rest (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] i3))))))))).2⟩
    have d2 : v11.val.ok = true := head prior h2
    exact ⟨d2, oneReady h2⟩)
  step

end JsProof.JSCert.Typed.Total.Site.Visible
