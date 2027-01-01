import JSiteArgDomain

namespace JsProof.JSCert.Typed.Total.Site.Arguments
open Concrete Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem domain_0001 (v3 : E .t_out) : Safe (@F.Some_1 .t_out v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "Some" [v3.val] h.2))
  · rintro av3
    exact safe (@F.Some_1 .t_out v3) (@total_Some_1 .t_out v3 av3).2

theorem domain_0002 (v1 : E .t_state) (v3 : E .t_prog) : Safe (@F.javascript_1_2 (@F.out_void_1 v1) v3) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_void" [v1.val] (first (inputs "javascript_1" [(@F.out_void_1 v1).val,v3.val] h.2)))), (first (rest (inputs "javascript_1" [(@F.out_void_1 v1).val,v3.val] h.2)))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.javascript_1_2 (@F.out_void_1 v1) v3) (@total_javascript_1_2 (@F.out_void_1 v1) v3 (@total_out_void_1 v1 av1).2 av3).2

theorem domain_0003 (v2 : E .t_bool) : Safe (@F.prog_intro_2 v2 (@F.nil_0 .t_element)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prog_intro" [v2.val,(@F.nil_0 .t_element).val] h.2))
  · rintro av2
    exact safe (@F.prog_intro_2 v2 (@F.nil_0 .t_element)) (@total_prog_intro_2 v2 (@F.nil_0 .t_element) av2 (@total_nil_0 .t_element).2).2

theorem domain_0004 (v2 : E .t_bool) (v3 : E .t_element) (v4 : E (.seq .t_element)) : Safe (@F.prog_intro_2 v2 (@F.sym38 .t_element v4 v3)) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "prog_intro" [v2.val,(@F.sym38 .t_element v4 v3).val] h.2)), (first (rest (inputs "&" [v4.val,v3.val] (first (rest (inputs "prog_intro" [v2.val,(@F.sym38 .t_element v4 v3).val] h.2)))))), (first (inputs "&" [v4.val,v3.val] (first (rest (inputs "prog_intro" [v2.val,(@F.sym38 .t_element v4 v3).val] h.2)))))⟩
  · rintro ⟨av2, av3, av4⟩
    exact safe (@F.prog_intro_2 v2 (@F.sym38 .t_element v4 v3)) (@total_prog_intro_2 v2 (@F.sym38 .t_element v4 v3) av2 (@total_sym38 .t_element v4 v3 av4 av3).2).2

theorem domain_0005 (v1 : E .t_state) (v3 : E .t_resvalue) (v4 : E .t_string) (v5 : E (.seq .t_string)) (v6 : E .t_funcbody) : Safe (@F.prog_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@F.element_func_decl_3 v4 v5 v6)) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.element_func_decl_3 v4 v5 v6).val] h.2)))), (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.element_func_decl_3 v4 v5 v6).val] h.2))))))), (first (inputs "element_func_decl" [v4.val,v5.val,v6.val] (first (rest (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.element_func_decl_3 v4 v5 v6).val] h.2))))), (first (rest (inputs "element_func_decl" [v4.val,v5.val,v6.val] (first (rest (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.element_func_decl_3 v4 v5 v6).val] h.2)))))), (first (rest (rest (inputs "element_func_decl" [v4.val,v5.val,v6.val] (first (rest (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.element_func_decl_3 v4 v5 v6).val] h.2)))))))⟩
  · rintro ⟨av1, av3, av4, av5, av6⟩
    exact safe (@F.prog_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@F.element_func_decl_3 v4 v5 v6)) (@total_prog_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@F.element_func_decl_3 v4 v5 v6) (@total_out_ter_2 v1 (@F.res_normal_1 v3) av1 (@total_res_normal_1 v3 av3).2).2 (@total_element_func_decl_3 v4 v5 v6 av4 av5 av6).2).2

theorem domain_0006 (v1 : E .t_state) (v3 : E .t_stat) (v4 : E .t_resvalue) : Safe (@F.prog_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 v4)) (@F.element_stat_1 v3)) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,(@F.element_stat_1 v3).val] h.2)))), (first (inputs "element_stat" [v3.val] (first (rest (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,(@F.element_stat_1 v3).val] h.2))))), (first (inputs "res_normal" [v4.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (inputs "prog_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,(@F.element_stat_1 v3).val] h.2)))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.prog_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 v4)) (@F.element_stat_1 v3)) (@total_prog_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 v4)) (@F.element_stat_1 v3) (@total_out_ter_2 v1 (@F.res_normal_1 v4) av1 (@total_res_normal_1 v4 av4).2).2 (@total_element_stat_1 v3 av3).2).2

theorem domain_0007 (v1 : E .t_state) (v3 : E .t_res) (v5 : E .t_resvalue) : Safe (@F.prog_2_2 v5 (@F.out_ter_2 v1 v3)) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "prog_2" [v5.val,(@F.out_ter_2 v1 v3).val] h.2))))), (first (rest (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "prog_2" [v5.val,(@F.out_ter_2 v1 v3).val] h.2)))))), (first (inputs "prog_2" [v5.val,(@F.out_ter_2 v1 v3).val] h.2))⟩
  · rintro ⟨av1, av3, av5⟩
    exact safe (@F.prog_2_2 v5 (@F.out_ter_2 v1 v3)) (@total_prog_2_2 v5 (@F.out_ter_2 v1 v3) av5 (@total_out_ter_2 v1 v3 av1 av3).2).2

theorem domain_0008 (v2 : E .t_stat) (v3 : E (.seq .t_stat)) : Safe (@F.stat_block_1 (@F.sym41 .t_stat v3 (@F.sym47 .t_stat v2 (@F.nil_0 .t_stat)))) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "::" [v2.val,(@F.nil_0 .t_stat).val] (first (rest (inputs "++" [v3.val,(@F.sym47 .t_stat v2 (@F.nil_0 .t_stat)).val] (first (inputs "stat_block" [(@F.sym41 .t_stat v3 (@F.sym47 .t_stat v2 (@F.nil_0 .t_stat))).val] h.2))))))), (first (inputs "++" [v3.val,(@F.sym47 .t_stat v2 (@F.nil_0 .t_stat)).val] (first (inputs "stat_block" [(@F.sym41 .t_stat v3 (@F.sym47 .t_stat v2 (@F.nil_0 .t_stat))).val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.stat_block_1 (@F.sym41 .t_stat v3 (@F.sym47 .t_stat v2 (@F.nil_0 .t_stat)))) (@total_stat_block_1 (@F.sym41 .t_stat v3 (@F.sym47 .t_stat v2 (@F.nil_0 .t_stat))) (concat rfl v3 (@F.sym47 .t_stat v2 (@F.nil_0 .t_stat)) av3 (@total_sym47 .t_stat v2 (@F.nil_0 .t_stat) av2 (@total_nil_0 .t_stat).2).2).2).2

theorem domain_0009 (v1 : E .t_state) (v3 : E .t_stat) (v4 : E .t_resvalue) : Safe (@F.stat_block_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 v4)) v3) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (inputs "stat_block_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,v3.val] h.2)))), (first (rest (inputs "stat_block_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,v3.val] h.2))), (first (inputs "res_normal" [v4.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (inputs "stat_block_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val,v3.val] h.2)))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.stat_block_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 v4)) v3) (@total_stat_block_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 v4)) v3 (@total_out_ter_2 v1 (@F.res_normal_1 v4) av1 (@total_res_normal_1 v4 av4).2).2 av3).2

theorem domain_0010 (v1 : E .t_state) (v3 : E .t_res) (v4 : E .t_resvalue) : Safe (@F.stat_block_2_2 v4 (@F.out_ter_2 v1 v3)) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_block_2" [v4.val,(@F.out_ter_2 v1 v3).val] h.2))))), (first (rest (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_block_2" [v4.val,(@F.out_ter_2 v1 v3).val] h.2)))))), (first (inputs "stat_block_2" [v4.val,(@F.out_ter_2 v1 v3).val] h.2))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.stat_block_2_2 v4 (@F.out_ter_2 v1 v3)) (@total_stat_block_2_2 v4 (@F.out_ter_2 v1 v3) av4 (@total_out_ter_2 v1 v3 av1 av3).2).2

theorem domain_0011 (v1 : E .t_state) (v3 : E .t_res) (v5 : E .t_resvalue) : Safe (@F.stat_block_2_2 v5 (@F.out_ter_2 v1 v3)) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_block_2" [v5.val,(@F.out_ter_2 v1 v3).val] h.2))))), (first (rest (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_block_2" [v5.val,(@F.out_ter_2 v1 v3).val] h.2)))))), (first (inputs "stat_block_2" [v5.val,(@F.out_ter_2 v1 v3).val] h.2))⟩
  · rintro ⟨av1, av3, av5⟩
    exact safe (@F.stat_block_2_2 v5 (@F.out_ter_2 v1 v3)) (@total_stat_block_2_2 v5 (@F.out_ter_2 v1 v3) av5 (@total_out_ter_2 v1 v3 av1 av3).2).2

theorem domain_0012 (v4 : E (.pair .t_string (.opt .t_expr))) (v5 : E (.seq (.pair .t_string (.opt .t_expr)))) : Safe (@F.stat_var_decl_1 (@F.sym47 (.pair .t_string (.opt .t_expr)) v4 v5)) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "::" [v4.val,v5.val] (first (inputs "stat_var_decl" [(@F.sym47 (.pair .t_string (.opt .t_expr)) v4 v5).val] h.2)))), (first (rest (inputs "::" [v4.val,v5.val] (first (inputs "stat_var_decl" [(@F.sym47 (.pair .t_string (.opt .t_expr)) v4 v5).val] h.2)))))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.stat_var_decl_1 (@F.sym47 (.pair .t_string (.opt .t_expr)) v4 v5)) (@total_stat_var_decl_1 (@F.sym47 (.pair .t_string (.opt .t_expr)) v4 v5) (@total_sym47 (.pair .t_string (.opt .t_expr)) v4 v5 av4 av5).2).2

theorem domain_0013 (v0 : E .t_state) (v3 : E (.seq (.pair .t_string (.opt .t_expr)))) (v5 : E .t_resvalue) : Safe (@F.stat_var_decl_1_2 (@F.out_ter_2 v0 (@F.res_normal_1 v5)) v3) ↔ v0.val.ok = true ∧ v3.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 v5).val] (first (inputs "stat_var_decl_1" [(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val] h.2)))), (first (rest (inputs "stat_var_decl_1" [(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val] h.2))), (first (inputs "res_normal" [v5.val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 v5).val] (first (inputs "stat_var_decl_1" [(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val] h.2)))))))⟩
  · rintro ⟨av0, av3, av5⟩
    exact safe (@F.stat_var_decl_1_2 (@F.out_ter_2 v0 (@F.res_normal_1 v5)) v3) (@total_stat_var_decl_1_2 (@F.out_ter_2 v0 (@F.res_normal_1 v5)) v3 (@total_out_ter_2 v0 (@F.res_normal_1 v5) av0 (@total_res_normal_1 v5 av5).2).2 av3).2

theorem domain_0014 (v2 : E .t_string) : Safe (@F.stat_var_decl_item_1 (@F.sym42 .t_string (.opt .t_expr) v2 (@F.None_0 .t_expr))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "," [v2.val,(@F.None_0 .t_expr).val] (first (inputs "stat_var_decl_item" [(@F.sym42 .t_string (.opt .t_expr) v2 (@F.None_0 .t_expr)).val] h.2))))
  · rintro av2
    exact safe (@F.stat_var_decl_item_1 (@F.sym42 .t_string (.opt .t_expr) v2 (@F.None_0 .t_expr))) (@total_stat_var_decl_item_1 (@F.sym42 .t_string (.opt .t_expr) v2 (@F.None_0 .t_expr)) (@total_sym42 .t_string (.opt .t_expr) v2 (@F.None_0 .t_expr) av2 (@total_None_0 .t_expr).2).2).2

theorem domain_0015 (v2 : E .t_string) (v3 : E .t_expr) : Safe (@F.stat_var_decl_item_1 (@F.sym42 .t_string (.opt .t_expr) v2 (@F.Some_1 .t_expr v3))) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "," [v2.val,(@F.Some_1 .t_expr v3).val] (first (inputs "stat_var_decl_item" [(@F.sym42 .t_string (.opt .t_expr) v2 (@F.Some_1 .t_expr v3)).val] h.2)))), (first (inputs "Some" [v3.val] (first (rest (inputs "," [v2.val,(@F.Some_1 .t_expr v3).val] (first (inputs "stat_var_decl_item" [(@F.sym42 .t_string (.opt .t_expr) v2 (@F.Some_1 .t_expr v3)).val] h.2)))))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.stat_var_decl_item_1 (@F.sym42 .t_string (.opt .t_expr) v2 (@F.Some_1 .t_expr v3))) (@total_stat_var_decl_item_1 (@F.sym42 .t_string (.opt .t_expr) v2 (@F.Some_1 .t_expr v3)) (@total_sym42 .t_string (.opt .t_expr) v2 (@F.Some_1 .t_expr v3) av2 (@total_Some_1 .t_expr v3 av3).2).2).2

theorem domain_0016 (v0 : E .t_state) (v3 : E .t_string) (v4 : E .t_expr) (v5 : E .t_ref) : Safe (@F.stat_var_decl_item_1_3 v3 (@F.ret_2 .t_ref v0 v5) v4) ↔ v0.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v0.val,v5.val] (first (rest (inputs "stat_var_decl_item_1" [v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val] h.2))))), (first (inputs "stat_var_decl_item_1" [v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val] h.2)), (first (rest (rest (inputs "stat_var_decl_item_1" [v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val] h.2)))), (first (rest (inputs "ret" [v0.val,v5.val] (first (rest (inputs "stat_var_decl_item_1" [v3.val,(@F.ret_2 .t_ref v0 v5).val,v4.val] h.2))))))⟩
  · rintro ⟨av0, av3, av4, av5⟩
    exact safe (@F.stat_var_decl_item_1_3 v3 (@F.ret_2 .t_ref v0 v5) v4) (@total_stat_var_decl_item_1_3 v3 (@F.ret_2 .t_ref v0 v5) v4 av3 (@total_ret_2 .t_ref v0 v5 av0 av5).2 av4).2

theorem domain_0017 (v0 : E .t_state) (v3 : E .t_ref) (v4 : E .t_value) (v7 : E .t_string) : Safe (@F.stat_var_decl_item_2_3 v7 v3 (@F.ret_2 .t_value v0 v4)) ↔ v0.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v0.val,v4.val] (first (rest (rest (inputs "stat_var_decl_item_2" [v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val] h.2)))))), (first (rest (inputs "stat_var_decl_item_2" [v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val] h.2))), (first (rest (inputs "ret" [v0.val,v4.val] (first (rest (rest (inputs "stat_var_decl_item_2" [v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val] h.2))))))), (first (inputs "stat_var_decl_item_2" [v7.val,v3.val,(@F.ret_2 .t_value v0 v4).val] h.2))⟩
  · rintro ⟨av0, av3, av4, av7⟩
    exact safe (@F.stat_var_decl_item_2_3 v7 v3 (@F.ret_2 .t_value v0 v4)) (@total_stat_var_decl_item_2_3 v7 v3 (@F.ret_2 .t_value v0 v4) av7 av3 (@total_ret_2 .t_value v0 v4 av0 av4).2).2

theorem domain_0018 (v0 : E .t_state) (v3 : E .t_string) : Safe (@F.stat_var_decl_item_3_2 v3 (@F.out_void_1 v0)) ↔ v0.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_void" [v0.val] (first (rest (inputs "stat_var_decl_item_3" [v3.val,(@F.out_void_1 v0).val] h.2))))), (first (inputs "stat_var_decl_item_3" [v3.val,(@F.out_void_1 v0).val] h.2))⟩
  · rintro ⟨av0, av3⟩
    exact safe (@F.stat_var_decl_item_3_2 v3 (@F.out_void_1 v0)) (@total_stat_var_decl_item_3_2 v3 (@F.out_void_1 v0) av3 (@total_out_void_1 v0 av0).2).2

theorem domain_0019 (v2 : E .t_expr) : Safe (@F.stat_expr_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "stat_expr" [v2.val] h.2))
  · rintro av2
    exact safe (@F.stat_expr_1 v2) (@total_stat_expr_1 v2 av2).2

theorem domain_0020 (v1 : E .t_state) (v3 : E .t_value) : Safe (@F.stat_expr_1_1 (@F.ret_2 .t_value v1 v3)) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v3.val] (first (inputs "stat_expr_1" [(@F.ret_2 .t_value v1 v3).val] h.2)))), (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "stat_expr_1" [(@F.ret_2 .t_value v1 v3).val] h.2)))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.stat_expr_1_1 (@F.ret_2 .t_value v1 v3)) (@total_stat_expr_1_1 (@F.ret_2 .t_value v1 v3) (@total_ret_2 .t_value v1 v3 av1 av3).2).2

theorem domain_0021 (v2 : E .t_expr) (v3 : E .t_stat) (v4 : E (.opt .t_stat)) : Safe (@F.stat_if_3 v2 v3 v4) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_if" [v2.val,v3.val,v4.val] h.2)), (first (rest (inputs "stat_if" [v2.val,v3.val,v4.val] h.2))), (first (rest (rest (inputs "stat_if" [v2.val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av2, av3, av4⟩
    exact safe (@F.stat_if_3 v2 v3 v4) (@total_stat_if_3 v2 v3 v4 av2 av3 av4).2

theorem domain_0022 (v1 : E .t_state) (v3 : E .t_stat) (v4 : E (.opt .t_stat)) : Safe (@F.stat_if_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) v3 v4) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val] (first (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val,v3.val,v4.val] h.2)))), (first (rest (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val,v3.val,v4.val] h.2))), (first (rest (rest (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.stat_if_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) v3 v4) (@total_stat_if_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) v3 v4 (@total_vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) av1 (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2 av3 av4).2

theorem domain_0023 (v1 : E .t_state) (v3 : E .t_stat) (v4 : E .t_stat) : Safe (@F.stat_if_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) v3 (@F.Some_1 .t_stat v4)) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] (first (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.Some_1 .t_stat v4).val] h.2)))), (first (rest (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.Some_1 .t_stat v4).val] h.2))), (first (inputs "Some" [v4.val] (first (rest (rest (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.Some_1 .t_stat v4).val] h.2))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.stat_if_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) v3 (@F.Some_1 .t_stat v4)) (@total_stat_if_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) v3 (@F.Some_1 .t_stat v4) (@total_vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) av1 (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2 av3 (@total_Some_1 .t_stat v4 av4).2).2

theorem domain_0024 (v1 : E .t_state) (v3 : E .t_stat) : Safe (@F.stat_if_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) v3 (@F.None_0 .t_stat)) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] (first (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.None_0 .t_stat).val] h.2)))), (first (rest (inputs "stat_if_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v3.val,(@F.None_0 .t_stat).val] h.2)))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.stat_if_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) v3 (@F.None_0 .t_stat)) (@total_stat_if_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) v3 (@F.None_0 .t_stat) (@total_vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) av1 (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2 av3 (@total_None_0 .t_stat).2).2

theorem domain_0025 (v2 : E (.seq .t_label)) (v3 : E .t_stat) (v4 : E .t_expr) : Safe (@F.stat_do_while_3 v2 v3 v4) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_do_while" [v2.val,v3.val,v4.val] h.2)), (first (rest (inputs "stat_do_while" [v2.val,v3.val,v4.val] h.2))), (first (rest (rest (inputs "stat_do_while" [v2.val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av2, av3, av4⟩
    exact safe (@F.stat_do_while_3 v2 v3 v4) (@total_stat_do_while_3 v2 v3 v4 av2 av3 av4).2

theorem domain_0026 (v2 : E (.seq .t_label)) (v3 : E .t_stat) (v4 : E .t_expr) (v5 : E .t_resvalue) : Safe (@F.stat_do_while_1_4 v2 v3 v4 v5) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_do_while_1" [v2.val,v3.val,v4.val,v5.val] h.2)), (first (rest (inputs "stat_do_while_1" [v2.val,v3.val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "stat_do_while_1" [v2.val,v3.val,v4.val,v5.val] h.2)))), (first (rest (rest (rest (inputs "stat_do_while_1" [v2.val,v3.val,v4.val,v5.val] h.2)))))⟩
  · rintro ⟨av2, av3, av4, av5⟩
    exact safe (@F.stat_do_while_1_4 v2 v3 v4 v5) (@total_stat_do_while_1_4 v2 v3 v4 v5 av2 av3 av4 av5).2

theorem domain_0027 (v2 : E .t_state) (v4 : E (.seq .t_label)) (v5 : E .t_stat) (v6 : E .t_expr) (v7 : E .t_resvalue) (v8 : E .t_res) : Safe (@F.stat_do_while_2_5 v4 v5 v6 v7 (@F.out_ter_2 v2 v8)) ↔ v2.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] h.2)))))))), (first (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] h.2)), (first (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] h.2))), (first (rest (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] h.2)))), (first (rest (rest (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] h.2))))), (first (rest (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_do_while_2" [v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 v8).val] h.2)))))))))⟩
  · rintro ⟨av2, av4, av5, av6, av7, av8⟩
    exact safe (@F.stat_do_while_2_5 v4 v5 v6 v7 (@F.out_ter_2 v2 v8)) (@total_stat_do_while_2_5 v4 v5 v6 v7 (@F.out_ter_2 v2 v8) av4 av5 av6 av7 (@total_out_ter_2 v2 v8 av2 av8).2).2

theorem domain_0028 (v2 : E (.seq .t_label)) (v3 : E .t_stat) (v4 : E .t_expr) (v5 : E .t_resvalue) (v6 : E .t_res) : Safe (@F.stat_do_while_3_5 v2 v3 v4 v5 v6) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2)), (first (rest (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))), (first (rest (rest (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2)))), (first (rest (rest (rest (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_do_while_3" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))))⟩
  · rintro ⟨av2, av3, av4, av5, av6⟩
    exact safe (@F.stat_do_while_3_5 v2 v3 v4 v5 v6) (@total_stat_do_while_3_5 v2 v3 v4 v5 v6 av2 av3 av4 av5 av6).2

theorem domain_0029 (v2 : E (.seq .t_label)) (v3 : E .t_stat) (v4 : E .t_expr) (v5 : E .t_resvalue) (v6 : E .t_res) : Safe (@F.stat_do_while_4_5 v2 v3 v4 v5 v6) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_do_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2)), (first (rest (inputs "stat_do_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))), (first (rest (rest (inputs "stat_do_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2)))), (first (rest (rest (rest (inputs "stat_do_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_do_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))))⟩
  · rintro ⟨av2, av3, av4, av5, av6⟩
    exact safe (@F.stat_do_while_4_5 v2 v3 v4 v5 v6) (@total_stat_do_while_4_5 v2 v3 v4 v5 v6 av2 av3 av4 av5 av6).2

theorem domain_0030 (v2 : E (.seq .t_label)) (v3 : E .t_stat) (v4 : E .t_expr) (v5 : E .t_resvalue) (v6 : E .t_res) : Safe (@F.stat_do_while_5_5 v2 v3 v4 v5 v6) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_do_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2)), (first (rest (inputs "stat_do_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))), (first (rest (rest (inputs "stat_do_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2)))), (first (rest (rest (rest (inputs "stat_do_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_do_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))))⟩
  · rintro ⟨av2, av3, av4, av5, av6⟩
    exact safe (@F.stat_do_while_5_5 v2 v3 v4 v5 v6) (@total_stat_do_while_5_5 v2 v3 v4 v5 v6 av2 av3 av4 av5 av6).2

theorem domain_0031 (v2 : E (.seq .t_label)) (v3 : E .t_stat) (v4 : E .t_expr) (v5 : E .t_resvalue) : Safe (@F.stat_do_while_6_4 v2 v3 v4 v5) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_do_while_6" [v2.val,v3.val,v4.val,v5.val] h.2)), (first (rest (inputs "stat_do_while_6" [v2.val,v3.val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "stat_do_while_6" [v2.val,v3.val,v4.val,v5.val] h.2)))), (first (rest (rest (rest (inputs "stat_do_while_6" [v2.val,v3.val,v4.val,v5.val] h.2)))))⟩
  · rintro ⟨av2, av3, av4, av5⟩
    exact safe (@F.stat_do_while_6_4 v2 v3 v4 v5) (@total_stat_do_while_6_4 v2 v3 v4 v5 av2 av3 av4 av5).2

theorem domain_0032 (v1 : E .t_state) (v3 : E (.seq .t_label)) (v4 : E .t_stat) (v5 : E .t_expr) (v6 : E .t_resvalue) : Safe (@F.stat_do_while_7_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] (first (rest (rest (rest (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] h.2)))))))), (first (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] h.2)), (first (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] h.2))), (first (rest (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] h.2)))), (first (rest (rest (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] h.2)))))⟩
  · rintro ⟨av1, av3, av4, av5, av6⟩
    exact safe (@F.stat_do_while_7_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (@total_stat_do_while_7_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) av3 av4 av5 av6 (@total_vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) av1 (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2

theorem domain_0033 (v1 : E .t_state) (v3 : E (.seq .t_label)) (v4 : E .t_stat) (v5 : E .t_expr) (v6 : E .t_resvalue) : Safe (@F.stat_do_while_7_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val] (first (rest (rest (rest (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] h.2)))))))), (first (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] h.2)), (first (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] h.2))), (first (rest (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] h.2)))), (first (rest (rest (rest (inputs "stat_do_while_7" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] h.2)))))⟩
  · rintro ⟨av1, av3, av4, av5, av6⟩
    exact safe (@F.stat_do_while_7_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (@total_stat_do_while_7_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) av3 av4 av5 av6 (@total_vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) av1 (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2

theorem domain_0034 (v2 : E (.seq .t_label)) (v3 : E .t_expr) (v4 : E .t_stat) : Safe (@F.stat_while_3 v2 v3 v4) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_while" [v2.val,v3.val,v4.val] h.2)), (first (rest (inputs "stat_while" [v2.val,v3.val,v4.val] h.2))), (first (rest (rest (inputs "stat_while" [v2.val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av2, av3, av4⟩
    exact safe (@F.stat_while_3 v2 v3 v4) (@total_stat_while_3 v2 v3 v4 av2 av3 av4).2

theorem domain_0035 (v2 : E (.seq .t_label)) (v3 : E .t_expr) (v4 : E .t_stat) (v5 : E .t_resvalue) : Safe (@F.stat_while_1_4 v2 v3 v4 v5) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_while_1" [v2.val,v3.val,v4.val,v5.val] h.2)), (first (rest (inputs "stat_while_1" [v2.val,v3.val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "stat_while_1" [v2.val,v3.val,v4.val,v5.val] h.2)))), (first (rest (rest (rest (inputs "stat_while_1" [v2.val,v3.val,v4.val,v5.val] h.2)))))⟩
  · rintro ⟨av2, av3, av4, av5⟩
    exact safe (@F.stat_while_1_4 v2 v3 v4 v5) (@total_stat_while_1_4 v2 v3 v4 v5 av2 av3 av4 av5).2

theorem domain_0036 (v1 : E .t_state) (v3 : E (.seq .t_label)) (v4 : E .t_expr) (v5 : E .t_stat) (v6 : E .t_resvalue) : Safe (@F.stat_while_2_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] (first (rest (rest (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] h.2)))))))), (first (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] h.2)), (first (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] h.2))), (first (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] h.2)))), (first (rest (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val] h.2)))))⟩
  · rintro ⟨av1, av3, av4, av5, av6⟩
    exact safe (@F.stat_while_2_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (@total_stat_while_2_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) av3 av4 av5 av6 (@total_vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) av1 (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2

theorem domain_0037 (v1 : E .t_state) (v3 : E (.seq .t_label)) (v4 : E .t_expr) (v5 : E .t_stat) (v6 : E .t_resvalue) : Safe (@F.stat_while_2_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val] (first (rest (rest (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] h.2)))))))), (first (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] h.2)), (first (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] h.2))), (first (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] h.2)))), (first (rest (rest (rest (inputs "stat_while_2" [v3.val,v4.val,v5.val,v6.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val] h.2)))))⟩
  · rintro ⟨av1, av3, av4, av5, av6⟩
    exact safe (@F.stat_while_2_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (@total_stat_while_2_5 v3 v4 v5 v6 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) av3 av4 av5 av6 (@total_vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) av1 (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2

theorem domain_0038 (v0 : E .t_resvalue) (v2 : E .t_state) (v4 : E (.seq .t_label)) (v5 : E .t_expr) (v6 : E .t_stat) (v8 : E .t_res) : Safe (@F.stat_while_3_5 v4 v5 v6 v0 (@F.out_ter_2 v2 v8)) ↔ v0.val.ok = true ∧ v2.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (rest (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] h.2))))), (first (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] h.2)))))))), (first (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] h.2)), (first (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] h.2))), (first (rest (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] h.2)))), (first (rest (inputs "out_ter" [v2.val,v8.val] (first (rest (rest (rest (rest (inputs "stat_while_3" [v4.val,v5.val,v6.val,v0.val,(@F.out_ter_2 v2 v8).val] h.2)))))))))⟩
  · rintro ⟨av0, av2, av4, av5, av6, av8⟩
    exact safe (@F.stat_while_3_5 v4 v5 v6 v0 (@F.out_ter_2 v2 v8)) (@total_stat_while_3_5 v4 v5 v6 v0 (@F.out_ter_2 v2 v8) av4 av5 av6 av0 (@total_out_ter_2 v2 v8 av2 av8).2).2

theorem domain_0039 (v2 : E (.seq .t_label)) (v3 : E .t_expr) (v4 : E .t_stat) (v5 : E .t_resvalue) (v6 : E .t_res) : Safe (@F.stat_while_4_5 v2 v3 v4 v5 v6) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2)), (first (rest (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))), (first (rest (rest (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2)))), (first (rest (rest (rest (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_while_4" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))))⟩
  · rintro ⟨av2, av3, av4, av5, av6⟩
    exact safe (@F.stat_while_4_5 v2 v3 v4 v5 v6) (@total_stat_while_4_5 v2 v3 v4 v5 v6 av2 av3 av4 av5 av6).2

theorem domain_0040 (v2 : E (.seq .t_label)) (v3 : E .t_expr) (v4 : E .t_stat) (v5 : E .t_resvalue) (v6 : E .t_res) : Safe (@F.stat_while_5_5 v2 v3 v4 v5 v6) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2)), (first (rest (inputs "stat_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))), (first (rest (rest (inputs "stat_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2)))), (first (rest (rest (rest (inputs "stat_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_while_5" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))))⟩
  · rintro ⟨av2, av3, av4, av5, av6⟩
    exact safe (@F.stat_while_5_5 v2 v3 v4 v5 v6) (@total_stat_while_5_5 v2 v3 v4 v5 v6 av2 av3 av4 av5 av6).2

theorem domain_0041 (v2 : E (.seq .t_label)) (v3 : E .t_expr) (v4 : E .t_stat) (v5 : E .t_resvalue) (v6 : E .t_res) : Safe (@F.stat_while_6_5 v2 v3 v4 v5 v6) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_while_6" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2)), (first (rest (inputs "stat_while_6" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))), (first (rest (rest (inputs "stat_while_6" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2)))), (first (rest (rest (rest (inputs "stat_while_6" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_while_6" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))))⟩
  · rintro ⟨av2, av3, av4, av5, av6⟩
    exact safe (@F.stat_while_6_5 v2 v3 v4 v5 v6) (@total_stat_while_6_5 v2 v3 v4 v5 v6 av2 av3 av4 av5 av6).2

theorem domain_0042 (v2 : E (.seq .t_label)) (v3 : E (.opt .t_expr)) (v4 : E (.opt .t_expr)) (v5 : E .t_stat) : Safe (@F.stat_for_5 v2 (@F.None_0 .t_expr) v3 v4 v5) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_for" [v2.val,(@F.None_0 .t_expr).val,v3.val,v4.val,v5.val] h.2)), (first (rest (rest (inputs "stat_for" [v2.val,(@F.None_0 .t_expr).val,v3.val,v4.val,v5.val] h.2)))), (first (rest (rest (rest (inputs "stat_for" [v2.val,(@F.None_0 .t_expr).val,v3.val,v4.val,v5.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_for" [v2.val,(@F.None_0 .t_expr).val,v3.val,v4.val,v5.val] h.2))))))⟩
  · rintro ⟨av2, av3, av4, av5⟩
    exact safe (@F.stat_for_5 v2 (@F.None_0 .t_expr) v3 v4 v5) (@total_stat_for_5 v2 (@F.None_0 .t_expr) v3 v4 v5 av2 (@total_None_0 .t_expr).2 av3 av4 av5).2

theorem domain_0043 (v2 : E (.seq .t_label)) (v3 : E .t_expr) (v4 : E (.opt .t_expr)) (v5 : E (.opt .t_expr)) (v6 : E .t_stat) : Safe (@F.stat_for_5 v2 (@F.Some_1 .t_expr v3) v4 v5 v6) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_for" [v2.val,(@F.Some_1 .t_expr v3).val,v4.val,v5.val,v6.val] h.2)), (first (inputs "Some" [v3.val] (first (rest (inputs "stat_for" [v2.val,(@F.Some_1 .t_expr v3).val,v4.val,v5.val,v6.val] h.2))))), (first (rest (rest (inputs "stat_for" [v2.val,(@F.Some_1 .t_expr v3).val,v4.val,v5.val,v6.val] h.2)))), (first (rest (rest (rest (inputs "stat_for" [v2.val,(@F.Some_1 .t_expr v3).val,v4.val,v5.val,v6.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_for" [v2.val,(@F.Some_1 .t_expr v3).val,v4.val,v5.val,v6.val] h.2))))))⟩
  · rintro ⟨av2, av3, av4, av5, av6⟩
    exact safe (@F.stat_for_5 v2 (@F.Some_1 .t_expr v3) v4 v5 v6) (@total_stat_for_5 v2 (@F.Some_1 .t_expr v3) v4 v5 v6 av2 (@total_Some_1 .t_expr v3 av3).2 av4 av5 av6).2

theorem domain_0044 (v1 : E .t_state) (v3 : E (.seq .t_label)) (v4 : E .t_value) (v5 : E (.opt .t_expr)) (v6 : E (.opt .t_expr)) (v7 : E .t_stat) : Safe (@F.stat_for_1_5 v3 (@F.ret_2 .t_value v1 v4) v5 v6 v7) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "stat_for_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] h.2))))), (first (inputs "stat_for_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] h.2)), (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "stat_for_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] h.2)))))), (first (rest (rest (inputs "stat_for_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] h.2)))), (first (rest (rest (rest (inputs "stat_for_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_for_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val,v6.val,v7.val] h.2))))))⟩
  · rintro ⟨av1, av3, av4, av5, av6, av7⟩
    exact safe (@F.stat_for_1_5 v3 (@F.ret_2 .t_value v1 v4) v5 v6 v7) (@total_stat_for_1_5 v3 (@F.ret_2 .t_value v1 v4) v5 v6 v7 av3 (@total_ret_2 .t_value v1 v4 av1 av4).2 av5 av6 av7).2

theorem domain_0045 (v2 : E (.seq .t_label)) (v3 : E .t_resvalue) (v4 : E (.opt .t_expr)) (v5 : E .t_stat) : Safe (@F.stat_for_2_5 v2 v3 (@F.None_0 .t_expr) v4 v5) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_for_2" [v2.val,v3.val,(@F.None_0 .t_expr).val,v4.val,v5.val] h.2)), (first (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.None_0 .t_expr).val,v4.val,v5.val] h.2))), (first (rest (rest (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.None_0 .t_expr).val,v4.val,v5.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.None_0 .t_expr).val,v4.val,v5.val] h.2))))))⟩
  · rintro ⟨av2, av3, av4, av5⟩
    exact safe (@F.stat_for_2_5 v2 v3 (@F.None_0 .t_expr) v4 v5) (@total_stat_for_2_5 v2 v3 (@F.None_0 .t_expr) v4 v5 av2 av3 (@total_None_0 .t_expr).2 av4 av5).2

theorem domain_0046 (v2 : E (.seq .t_label)) (v3 : E .t_resvalue) (v4 : E .t_expr) (v5 : E (.opt .t_expr)) (v6 : E .t_stat) : Safe (@F.stat_for_2_5 v2 v3 (@F.Some_1 .t_expr v4) v5 v6) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_for_2" [v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val] h.2)), (first (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val] h.2))), (first (inputs "Some" [v4.val] (first (rest (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val] h.2)))))), (first (rest (rest (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_for_2" [v2.val,v3.val,(@F.Some_1 .t_expr v4).val,v5.val,v6.val] h.2))))))⟩
  · rintro ⟨av2, av3, av4, av5, av6⟩
    exact safe (@F.stat_for_2_5 v2 v3 (@F.Some_1 .t_expr v4) v5 v6) (@total_stat_for_2_5 v2 v3 (@F.Some_1 .t_expr v4) v5 v6 av2 av3 (@total_Some_1 .t_expr v4 av4).2 av5 av6).2

theorem domain_0047 (v1 : E .t_state) (v3 : E (.seq .t_label)) (v4 : E .t_resvalue) (v5 : E .t_expr) (v6 : E (.opt .t_expr)) (v7 : E .t_stat) : Safe (@F.stat_for_3_6 v3 v4 v5 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) v6 v7) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val] (first (rest (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v6.val,v7.val] h.2))))))), (first (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v6.val,v7.val] h.2)), (first (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v6.val,v7.val] h.2))), (first (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v6.val,v7.val] h.2)))), (first (rest (rest (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v6.val,v7.val] h.2)))))), (first (rest (rest (rest (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val,v6.val,v7.val] h.2)))))))⟩
  · rintro ⟨av1, av3, av4, av5, av6, av7⟩
    exact safe (@F.stat_for_3_6 v3 v4 v5 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) v6 v7) (@total_stat_for_3_6 v3 v4 v5 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) v6 v7 av3 av4 av5 (@total_vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) av1 (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2 av6 av7).2

theorem domain_0048 (v1 : E .t_state) (v3 : E (.seq .t_label)) (v4 : E .t_resvalue) (v5 : E .t_expr) (v6 : E .t_value) (v7 : E (.opt .t_expr)) (v8 : E .t_stat) : Safe (@F.stat_for_3_6 v3 v4 v5 (@F.vret_2 v1 v6) v7 v8) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "vret" [v1.val,v6.val] (first (rest (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] h.2))))))), (first (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] h.2)), (first (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] h.2))), (first (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] h.2)))), (first (rest (inputs "vret" [v1.val,v6.val] (first (rest (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] h.2)))))))), (first (rest (rest (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] h.2)))))), (first (rest (rest (rest (rest (rest (inputs "stat_for_3" [v3.val,v4.val,v5.val,(@F.vret_2 v1 v6).val,v7.val,v8.val] h.2)))))))⟩
  · rintro ⟨av1, av3, av4, av5, av6, av7, av8⟩
    exact safe (@F.stat_for_3_6 v3 v4 v5 (@F.vret_2 v1 v6) v7 v8) (@total_stat_for_3_6 v3 v4 v5 (@F.vret_2 v1 v6) v7 v8 av3 av4 av5 (@total_vret_2 v1 v6 av1 av6).2 av7 av8).2

theorem domain_0049 (v2 : E (.seq .t_label)) (v3 : E .t_resvalue) (v4 : E (.opt .t_expr)) (v5 : E (.opt .t_expr)) (v6 : E .t_stat) : Safe (@F.stat_for_4_5 v2 v3 v4 v5 v6) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_for_4" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2)), (first (rest (inputs "stat_for_4" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))), (first (rest (rest (inputs "stat_for_4" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2)))), (first (rest (rest (rest (inputs "stat_for_4" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_for_4" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))))⟩
  · rintro ⟨av2, av3, av4, av5, av6⟩
    exact safe (@F.stat_for_4_5 v2 v3 v4 v5 v6) (@total_stat_for_4_5 v2 v3 v4 v5 v6 av2 av3 av4 av5 av6).2

theorem domain_0050 (v1 : E .t_state) (v3 : E (.seq .t_label)) (v4 : E .t_resvalue) (v6 : E .t_res) (v7 : E (.opt .t_expr)) (v8 : E (.opt .t_expr)) (v9 : E .t_stat) : Safe (@F.stat_for_5_6 v3 v4 v7 (@F.out_ter_2 v1 v6) v8 v9) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true ∧ v9.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,v6.val] (first (rest (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] h.2))))))), (first (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] h.2)), (first (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] h.2))), (first (rest (inputs "out_ter" [v1.val,v6.val] (first (rest (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] h.2)))))))), (first (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] h.2)))), (first (rest (rest (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] h.2)))))), (first (rest (rest (rest (rest (rest (inputs "stat_for_5" [v3.val,v4.val,v7.val,(@F.out_ter_2 v1 v6).val,v8.val,v9.val] h.2)))))))⟩
  · rintro ⟨av1, av3, av4, av6, av7, av8, av9⟩
    exact safe (@F.stat_for_5_6 v3 v4 v7 (@F.out_ter_2 v1 v6) v8 v9) (@total_stat_for_5_6 v3 v4 v7 (@F.out_ter_2 v1 v6) v8 v9 av3 av4 av7 (@total_out_ter_2 v1 v6 av1 av6).2 av8 av9).2

theorem domain_0051 (v2 : E (.seq .t_label)) (v3 : E .t_resvalue) (v4 : E .t_res) (v5 : E (.opt .t_expr)) (v6 : E (.opt .t_expr)) (v7 : E .t_stat) : Safe (@F.stat_for_6_6 v2 v3 v5 v6 v7 v4) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] h.2)), (first (rest (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] h.2))), (first (rest (rest (rest (rest (rest (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] h.2))))))), (first (rest (rest (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] h.2)))), (first (rest (rest (rest (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_for_6" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] h.2))))))⟩
  · rintro ⟨av2, av3, av4, av5, av6, av7⟩
    exact safe (@F.stat_for_6_6 v2 v3 v5 v6 v7 v4) (@total_stat_for_6_6 v2 v3 v5 v6 v7 v4 av2 av3 av5 av6 av7 av4).2

theorem domain_0052 (v2 : E (.seq .t_label)) (v3 : E .t_resvalue) (v4 : E .t_res) (v5 : E (.opt .t_expr)) (v6 : E (.opt .t_expr)) (v7 : E .t_stat) : Safe (@F.stat_for_7_6 v2 v3 v5 v6 v7 v4) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_for_7" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] h.2)), (first (rest (inputs "stat_for_7" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] h.2))), (first (rest (rest (rest (rest (rest (inputs "stat_for_7" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] h.2))))))), (first (rest (rest (inputs "stat_for_7" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] h.2)))), (first (rest (rest (rest (inputs "stat_for_7" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_for_7" [v2.val,v3.val,v5.val,v6.val,v7.val,v4.val] h.2))))))⟩
  · rintro ⟨av2, av3, av4, av5, av6, av7⟩
    exact safe (@F.stat_for_7_6 v2 v3 v5 v6 v7 v4) (@total_stat_for_7_6 v2 v3 v5 v6 v7 v4 av2 av3 av5 av6 av7 av4).2

theorem domain_0053 (v2 : E (.seq .t_label)) (v3 : E .t_resvalue) (v4 : E (.opt .t_expr)) (v5 : E .t_stat) : Safe (@F.stat_for_8_5 v2 v3 v4 (@F.None_0 .t_expr) v5) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.None_0 .t_expr).val,v5.val] h.2)), (first (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.None_0 .t_expr).val,v5.val] h.2))), (first (rest (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.None_0 .t_expr).val,v5.val] h.2)))), (first (rest (rest (rest (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.None_0 .t_expr).val,v5.val] h.2))))))⟩
  · rintro ⟨av2, av3, av4, av5⟩
    exact safe (@F.stat_for_8_5 v2 v3 v4 (@F.None_0 .t_expr) v5) (@total_stat_for_8_5 v2 v3 v4 (@F.None_0 .t_expr) v5 av2 av3 av4 (@total_None_0 .t_expr).2 av5).2

theorem domain_0054 (v2 : E (.seq .t_label)) (v3 : E .t_resvalue) (v4 : E (.opt .t_expr)) (v5 : E .t_expr) (v6 : E .t_stat) : Safe (@F.stat_for_8_5 v2 v3 v4 (@F.Some_1 .t_expr v5) v6) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val] h.2)), (first (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val] h.2))), (first (rest (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val] h.2)))), (first (inputs "Some" [v5.val] (first (rest (rest (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val] h.2))))))), (first (rest (rest (rest (rest (inputs "stat_for_8" [v2.val,v3.val,v4.val,(@F.Some_1 .t_expr v5).val,v6.val] h.2))))))⟩
  · rintro ⟨av2, av3, av4, av5, av6⟩
    exact safe (@F.stat_for_8_5 v2 v3 v4 (@F.Some_1 .t_expr v5) v6) (@total_stat_for_8_5 v2 v3 v4 (@F.Some_1 .t_expr v5) v6 av2 av3 av4 (@total_Some_1 .t_expr v5 av5).2 av6).2

theorem domain_0055 (v1 : E .t_state) (v3 : E (.seq .t_label)) (v4 : E .t_resvalue) (v5 : E .t_value) (v6 : E (.opt .t_expr)) (v7 : E .t_expr) (v8 : E .t_stat) : Safe (@F.stat_for_9_6 v3 v4 v6 v7 (@F.vret_2 v1 v5) v8) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "vret" [v1.val,v5.val] (first (rest (rest (rest (rest (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] h.2)))))))), (first (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] h.2)), (first (rest (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] h.2))), (first (rest (inputs "vret" [v1.val,v5.val] (first (rest (rest (rest (rest (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] h.2))))))))), (first (rest (rest (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] h.2)))), (first (rest (rest (rest (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] h.2))))), (first (rest (rest (rest (rest (rest (inputs "stat_for_9" [v3.val,v4.val,v6.val,v7.val,(@F.vret_2 v1 v5).val,v8.val] h.2)))))))⟩
  · rintro ⟨av1, av3, av4, av5, av6, av7, av8⟩
    exact safe (@F.stat_for_9_6 v3 v4 v6 v7 (@F.vret_2 v1 v5) v8) (@total_stat_for_9_6 v3 v4 v6 v7 (@F.vret_2 v1 v5) v8 av3 av4 av6 av7 (@total_vret_2 v1 v5 av1 av5).2 av8).2

theorem domain_0056 (v2 : E (.seq .t_label)) (v3 : E (.seq (.pair .t_string (.opt .t_expr)))) (v4 : E (.opt .t_expr)) (v5 : E (.opt .t_expr)) (v6 : E .t_stat) : Safe (@F.stat_for_var_5 v2 v3 v4 v5 v6) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_for_var" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2)), (first (rest (inputs "stat_for_var" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))), (first (rest (rest (inputs "stat_for_var" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2)))), (first (rest (rest (rest (inputs "stat_for_var" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_for_var" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))))⟩
  · rintro ⟨av2, av3, av4, av5, av6⟩
    exact safe (@F.stat_for_var_5 v2 v3 v4 v5 v6) (@total_stat_for_var_5 v2 v3 v4 v5 v6 av2 av3 av4 av5 av6).2

theorem domain_0057 (v1 : E .t_state) (v3 : E .t_res) (v4 : E (.seq .t_label)) (v5 : E (.opt .t_expr)) (v6 : E (.opt .t_expr)) (v7 : E .t_stat) : Safe (@F.stat_for_var_1_5 (@F.out_ter_2 v1 v3) v4 v5 v6 v7) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_for_var_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] h.2)))), (first (rest (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_for_var_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] h.2))))), (first (rest (inputs "stat_for_var_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] h.2))), (first (rest (rest (inputs "stat_for_var_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] h.2)))), (first (rest (rest (rest (inputs "stat_for_var_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_for_var_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val,v6.val,v7.val] h.2))))))⟩
  · rintro ⟨av1, av3, av4, av5, av6, av7⟩
    exact safe (@F.stat_for_var_1_5 (@F.out_ter_2 v1 v3) v4 v5 v6 v7) (@total_stat_for_var_1_5 (@F.out_ter_2 v1 v3) v4 v5 v6 v7 (@total_out_ter_2 v1 v3 av1 av3).2 av4 av5 av6 av7).2

theorem domain_0058 (v2 : E .t_label) : Safe (@F.stat_continue_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "stat_continue" [v2.val] h.2))
  · rintro av2
    exact safe (@F.stat_continue_1 v2) (@total_stat_continue_1 v2 av2).2

theorem domain_0059 (v2 : E .t_label) : Safe (@F.stat_break_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "stat_break" [v2.val] h.2))
  · rintro av2
    exact safe (@F.stat_break_1 v2) (@total_stat_break_1 v2 av2).2

theorem domain_0060 (v2 : E .t_expr) : Safe (@F.stat_return_1 (@F.Some_1 .t_expr v2)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "Some" [v2.val] (first (inputs "stat_return" [(@F.Some_1 .t_expr v2).val] h.2))))
  · rintro av2
    exact safe (@F.stat_return_1 (@F.Some_1 .t_expr v2)) (@total_stat_return_1 (@F.Some_1 .t_expr v2) (@total_Some_1 .t_expr v2 av2).2).2

theorem domain_0061 (v1 : E .t_state) (v3 : E .t_value) : Safe (@F.stat_return_1_1 (@F.ret_2 .t_value v1 v3)) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v3.val] (first (inputs "stat_return_1" [(@F.ret_2 .t_value v1 v3).val] h.2)))), (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "stat_return_1" [(@F.ret_2 .t_value v1 v3).val] h.2)))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.stat_return_1_1 (@F.ret_2 .t_value v1 v3)) (@total_stat_return_1_1 (@F.ret_2 .t_value v1 v3) (@total_ret_2 .t_value v1 v3 av1 av3).2).2

theorem domain_0062 (v2 : E .t_expr) (v3 : E .t_stat) : Safe (@F.stat_with_2 v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_with" [v2.val,v3.val] h.2)), (first (rest (inputs "stat_with" [v2.val,v3.val] h.2)))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.stat_with_2 v2 v3) (@total_stat_with_2 v2 v3 av2 av3).2

theorem domain_0063 (v1 : E .t_state) (v4 : E .t_stat) (v5 : E .t_object_loc) : Safe (@F.stat_with_1_2 v4 (@F.vret_2 v1 (@F.value_object_1 v5))) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "vret" [v1.val,(@F.value_object_1 v5).val] (first (rest (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] h.2))))), (first (inputs "stat_with_1" [v4.val,(@F.vret_2 v1 (@F.value_object_1 v5)).val] h.2))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.stat_with_1_2 v4 (@F.vret_2 v1 (@F.value_object_1 v5))) (@total_stat_with_1_2 v4 (@F.vret_2 v1 (@F.value_object_1 v5)) av4 (@total_vret_2 v1 (@F.value_object_1 v5) av1 (@total_value_object_1 v5 (Witness.total v5 rfl)).2).2).2

theorem domain_0064 (v2 : E .t_state) (v8 : E (.seq .t_env_loc)) : Safe (@F.sym42 (.seq .t_env_loc) .t_state v8 v2) ↔ v2.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "," [v8.val,v2.val] h.2))), (first (inputs "," [v8.val,v2.val] h.2))⟩
  · rintro ⟨av2, av8⟩
    exact safe (@F.sym42 (.seq .t_env_loc) .t_state v8 v2) (@total_sym42 (.seq .t_env_loc) .t_state v8 v2 av8 av2).2

theorem domain_0065 (v2 : E .t_expr) (v4 : E .t_switchbody) (v5 : E (.seq .t_label)) : Safe (@F.stat_switch_3 v5 v2 v4) ↔ v2.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "stat_switch" [v5.val,v2.val,v4.val] h.2))), (first (rest (rest (inputs "stat_switch" [v5.val,v2.val,v4.val] h.2)))), (first (inputs "stat_switch" [v5.val,v2.val,v4.val] h.2))⟩
  · rintro ⟨av2, av4, av5⟩
    exact safe (@F.stat_switch_3 v5 v2 v4) (@total_stat_switch_3 v5 v2 v4 av5 av2 av4).2

theorem domain_0066 (v0 : E .t_state) (v3 : E .t_value) (v6 : E (.seq .t_switchclause)) (v7 : E (.seq .t_label)) : Safe (@F.stat_switch_1_3 (@F.ret_2 .t_value v0 v3) v7 (@F.switchbody_nodefault_1 v6)) ↔ v0.val.ok = true ∧ v3.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v0.val,v3.val] (first (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val] h.2)))), (first (rest (inputs "ret" [v0.val,v3.val] (first (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val] h.2))))), (first (inputs "switchbody_nodefault" [v6.val] (first (rest (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val] h.2)))))), (first (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v3).val,v7.val,(@F.switchbody_nodefault_1 v6).val] h.2)))⟩
  · rintro ⟨av0, av3, av6, av7⟩
    exact safe (@F.stat_switch_1_3 (@F.ret_2 .t_value v0 v3) v7 (@F.switchbody_nodefault_1 v6)) (@total_stat_switch_1_3 (@F.ret_2 .t_value v0 v3) v7 (@F.switchbody_nodefault_1 v6) (@total_ret_2 .t_value v0 v3 av0 av3).2 av7 (@total_switchbody_nodefault_1 v6 av6).2).2

theorem domain_0067 (v0 : E .t_state) (v5 : E .t_value) (v6 : E (.seq .t_switchclause)) (v7 : E (.seq .t_switchclause)) (v8 : E (.seq .t_stat)) (v9 : E (.seq .t_label)) : Safe (@F.stat_switch_1_3 (@F.ret_2 .t_value v0 v5) v9 (@F.switchbody_withdefault_3 v6 v8 v7)) ↔ v0.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true ∧ v9.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v0.val,v5.val] (first (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] h.2)))), (first (rest (inputs "ret" [v0.val,v5.val] (first (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] h.2))))), (first (inputs "switchbody_withdefault" [v6.val,v8.val,v7.val] (first (rest (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] h.2)))))), (first (rest (rest (inputs "switchbody_withdefault" [v6.val,v8.val,v7.val] (first (rest (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] h.2)))))))), (first (rest (inputs "switchbody_withdefault" [v6.val,v8.val,v7.val] (first (rest (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] h.2))))))), (first (rest (inputs "stat_switch_1" [(@F.ret_2 .t_value v0 v5).val,v9.val,(@F.switchbody_withdefault_3 v6 v8 v7).val] h.2)))⟩
  · rintro ⟨av0, av5, av6, av7, av8, av9⟩
    exact safe (@F.stat_switch_1_3 (@F.ret_2 .t_value v0 v5) v9 (@F.switchbody_withdefault_3 v6 v8 v7)) (@total_stat_switch_1_3 (@F.ret_2 .t_value v0 v5) v9 (@F.switchbody_withdefault_3 v6 v8 v7) (@total_ret_2 .t_value v0 v5 av0 av5).2 av9 (@total_switchbody_withdefault_3 v6 v8 v7 av6 av8 av7).2).2

theorem domain_0068 (v0 : E .t_state) (v3 : E .t_res) (v6 : E (.seq .t_label)) : Safe (@F.stat_switch_2_2 (@F.out_ter_2 v0 v3) v6) ↔ v0.val.ok = true ∧ v3.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v0.val,v3.val] (first (inputs "stat_switch_2" [(@F.out_ter_2 v0 v3).val,v6.val] h.2)))), (first (rest (inputs "out_ter" [v0.val,v3.val] (first (inputs "stat_switch_2" [(@F.out_ter_2 v0 v3).val,v6.val] h.2))))), (first (rest (inputs "stat_switch_2" [(@F.out_ter_2 v0 v3).val,v6.val] h.2)))⟩
  · rintro ⟨av0, av3, av6⟩
    exact safe (@F.stat_switch_2_2 (@F.out_ter_2 v0 v3) v6) (@total_stat_switch_2_2 (@F.out_ter_2 v0 v3) v6 (@total_out_ter_2 v0 v3 av0 av3).2 av6).2

theorem domain_0069 (v4 : E .t_resvalue) (v5 : E .t_label) : Safe (@F.res_intro_3 (@F.restype_break_0) v4 v5) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "res_intro" [(@F.restype_break_0).val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "res_intro" [(@F.restype_break_0).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.res_intro_3 (@F.restype_break_0) v4 v5) (@total_res_intro_3 (@F.restype_break_0) v4 v5 (@total_restype_break_0).2 av4 av5).2

theorem domain_0070 (v1 : E .t_state) (v3 : E .t_resvalue) (v4 : E (.seq .t_label)) : Safe (@F.stat_switch_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) v4) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "stat_switch_2" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] h.2)))), (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "stat_switch_2" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] h.2))))))), (first (rest (inputs "stat_switch_2" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] h.2)))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.stat_switch_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) v4) (@total_stat_switch_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) v4 (@total_out_ter_2 v1 (@F.res_normal_1 v3) av1 (@total_res_normal_1 v3 av3).2).2 av4).2

theorem domain_0071 (v2 : E .t_value) (v3 : E .t_resvalue) : Safe (@F.stat_switch_nodefault_1_3 v2 v3 (@F.nil_0 .t_switchclause)) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_switch_nodefault_1" [v2.val,v3.val,(@F.nil_0 .t_switchclause).val] h.2)), (first (rest (inputs "stat_switch_nodefault_1" [v2.val,v3.val,(@F.nil_0 .t_switchclause).val] h.2)))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.stat_switch_nodefault_1_3 v2 v3 (@F.nil_0 .t_switchclause)) (@total_stat_switch_nodefault_1_3 v2 v3 (@F.nil_0 .t_switchclause) av2 av3 (@total_nil_0 .t_switchclause).2).2

theorem domain_0072 (v2 : E .t_expr) (v3 : E .t_value) (v4 : E .t_resvalue) (v5 : E (.seq .t_stat)) (v6 : E (.seq .t_switchclause)) : Safe (@F.stat_switch_nodefault_1_3 v3 v4 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6)) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "switchclause_intro" [v2.val,v5.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v6.val] (first (rest (rest (inputs "stat_switch_nodefault_1" [v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6).val] h.2)))))))), (first (inputs "stat_switch_nodefault_1" [v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6).val] h.2)), (first (rest (inputs "stat_switch_nodefault_1" [v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6).val] h.2))), (first (rest (inputs "switchclause_intro" [v2.val,v5.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v6.val] (first (rest (rest (inputs "stat_switch_nodefault_1" [v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6).val] h.2))))))))), (first (rest (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v6.val] (first (rest (rest (inputs "stat_switch_nodefault_1" [v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6).val] h.2)))))))⟩
  · rintro ⟨av2, av3, av4, av5, av6⟩
    exact safe (@F.stat_switch_nodefault_1_3 v3 v4 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6)) (@total_stat_switch_nodefault_1_3 v3 v4 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6) av3 av4 (@total_sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v6 (@total_switchclause_intro_2 v2 v5 av2 av5).2 av6).2).2

theorem domain_0073 (v1 : E .t_state) (v4 : E .t_value) (v5 : E .t_value) (v6 : E .t_resvalue) (v7 : E (.seq .t_stat)) (v8 : E (.seq .t_switchclause)) : Safe (@F.stat_switch_nodefault_2_5 (@F.ret_2 .t_value v1 v5) v4 v6 v7 v8) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v5.val] (first (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] h.2)))), (first (rest (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] h.2))), (first (rest (inputs "ret" [v1.val,v5.val] (first (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] h.2))))), (first (rest (rest (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] h.2)))), (first (rest (rest (rest (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_switch_nodefault_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val] h.2))))))⟩
  · rintro ⟨av1, av4, av5, av6, av7, av8⟩
    exact safe (@F.stat_switch_nodefault_2_5 (@F.ret_2 .t_value v1 v5) v4 v6 v7 v8) (@total_stat_switch_nodefault_2_5 (@F.ret_2 .t_value v1 v5) v4 v6 v7 v8 (@total_ret_2 .t_value v1 v5 av1 av5).2 av4 av6 av7 av8).2

theorem domain_0074 (v2 : E .t_value) (v3 : E .t_resvalue) (v4 : E (.seq .t_switchclause)) (v5 : E (.seq .t_stat)) : Safe (@F.stat_switch_nodefault_3_5 (@F.false_0) v2 v3 v5 v4) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "stat_switch_nodefault_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val] h.2))), (first (rest (rest (inputs "stat_switch_nodefault_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val] h.2)))), (first (rest (rest (rest (rest (inputs "stat_switch_nodefault_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val] h.2)))))), (first (rest (rest (rest (inputs "stat_switch_nodefault_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val] h.2)))))⟩
  · rintro ⟨av2, av3, av4, av5⟩
    exact safe (@F.stat_switch_nodefault_3_5 (@F.false_0) v2 v3 v5 v4) (@total_stat_switch_nodefault_3_5 (@F.false_0) v2 v3 v5 v4 (@total_false_0).2 av2 av3 av5 av4).2

theorem domain_0075 (v2 : E (.seq .t_stat)) (v5 : E (.seq .t_switchclause)) (v6 : E .t_value) (v7 : E .t_resvalue) : Safe (@F.stat_switch_nodefault_3_5 (@F.true_0) v6 v7 v2 v5) ↔ v2.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (rest (rest (inputs "stat_switch_nodefault_3" [(@F.true_0).val,v6.val,v7.val,v2.val,v5.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_switch_nodefault_3" [(@F.true_0).val,v6.val,v7.val,v2.val,v5.val] h.2)))))), (first (rest (inputs "stat_switch_nodefault_3" [(@F.true_0).val,v6.val,v7.val,v2.val,v5.val] h.2))), (first (rest (rest (inputs "stat_switch_nodefault_3" [(@F.true_0).val,v6.val,v7.val,v2.val,v5.val] h.2))))⟩
  · rintro ⟨av2, av5, av6, av7⟩
    exact safe (@F.stat_switch_nodefault_3_5 (@F.true_0) v6 v7 v2 v5) (@total_stat_switch_nodefault_3_5 (@F.true_0) v6 v7 v2 v5 (@total_true_0).2 av6 av7 av2 av5).2

theorem domain_0076 (v1 : E .t_state) (v3 : E .t_resvalue) (v4 : E (.seq .t_switchclause)) : Safe (@F.stat_switch_nodefault_4_2 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) v4) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "stat_switch_nodefault_4" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] h.2)))), (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "stat_switch_nodefault_4" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] h.2))))))), (first (rest (inputs "stat_switch_nodefault_4" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val] h.2)))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.stat_switch_nodefault_4_2 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) v4) (@total_stat_switch_nodefault_4_2 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) v4 (@total_out_ter_2 v1 (@F.res_normal_1 v3) av1 (@total_res_normal_1 v3 av3).2).2 av4).2

theorem domain_0077 (v2 : E .t_resvalue) : Safe (@F.stat_switch_nodefault_5_2 v2 (@F.nil_0 .t_switchclause)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "stat_switch_nodefault_5" [v2.val,(@F.nil_0 .t_switchclause).val] h.2))
  · rintro av2
    exact safe (@F.stat_switch_nodefault_5_2 v2 (@F.nil_0 .t_switchclause)) (@total_stat_switch_nodefault_5_2 v2 (@F.nil_0 .t_switchclause) av2 (@total_nil_0 .t_switchclause).2).2

theorem domain_0078 (v2 : E (.seq .t_stat)) (v5 : E (.seq .t_switchclause)) (v6 : E .t_resvalue) (v7 : E .t_expr) : Safe (@F.stat_switch_nodefault_5_2 v6 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5)) ↔ v2.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "switchclause_intro" [v7.val,v2.val] (first (inputs "::" [(@F.switchclause_intro_2 v7 v2).val,v5.val] (first (rest (inputs "stat_switch_nodefault_5" [v6.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5).val] h.2)))))))), (first (rest (inputs "::" [(@F.switchclause_intro_2 v7 v2).val,v5.val] (first (rest (inputs "stat_switch_nodefault_5" [v6.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5).val] h.2)))))), (first (inputs "stat_switch_nodefault_5" [v6.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5).val] h.2)), (first (inputs "switchclause_intro" [v7.val,v2.val] (first (inputs "::" [(@F.switchclause_intro_2 v7 v2).val,v5.val] (first (rest (inputs "stat_switch_nodefault_5" [v6.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5).val] h.2)))))))⟩
  · rintro ⟨av2, av5, av6, av7⟩
    exact safe (@F.stat_switch_nodefault_5_2 v6 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5)) (@total_stat_switch_nodefault_5_2 v6 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5) av6 (@total_sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v5 (@total_switchclause_intro_2 v7 v2 av7 av2).2 av5).2).2

theorem domain_0079 (v1 : E .t_state) (v3 : E .t_res) (v4 : E .t_resvalue) (v6 : E (.seq .t_switchclause)) : Safe (@F.stat_switch_nodefault_6_3 v4 (@F.out_ter_2 v1 v3) v6) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_switch_nodefault_6" [v4.val,(@F.out_ter_2 v1 v3).val,v6.val] h.2))))), (first (rest (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_switch_nodefault_6" [v4.val,(@F.out_ter_2 v1 v3).val,v6.val] h.2)))))), (first (inputs "stat_switch_nodefault_6" [v4.val,(@F.out_ter_2 v1 v3).val,v6.val] h.2)), (first (rest (rest (inputs "stat_switch_nodefault_6" [v4.val,(@F.out_ter_2 v1 v3).val,v6.val] h.2))))⟩
  · rintro ⟨av1, av3, av4, av6⟩
    exact safe (@F.stat_switch_nodefault_6_3 v4 (@F.out_ter_2 v1 v3) v6) (@total_stat_switch_nodefault_6_3 v4 (@F.out_ter_2 v1 v3) v6 av4 (@total_out_ter_2 v1 v3 av1 av3).2 av6).2

theorem domain_0080 (v0 : E .t_state) (v3 : E .t_res) (v5 : E (.seq .t_switchclause)) (v6 : E .t_resvalue) : Safe (@F.stat_switch_nodefault_6_3 v6 (@F.out_ter_2 v0 v3) v5) ↔ v0.val.ok = true ∧ v3.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v0.val,v3.val] (first (rest (inputs "stat_switch_nodefault_6" [v6.val,(@F.out_ter_2 v0 v3).val,v5.val] h.2))))), (first (rest (inputs "out_ter" [v0.val,v3.val] (first (rest (inputs "stat_switch_nodefault_6" [v6.val,(@F.out_ter_2 v0 v3).val,v5.val] h.2)))))), (first (rest (rest (inputs "stat_switch_nodefault_6" [v6.val,(@F.out_ter_2 v0 v3).val,v5.val] h.2)))), (first (inputs "stat_switch_nodefault_6" [v6.val,(@F.out_ter_2 v0 v3).val,v5.val] h.2))⟩
  · rintro ⟨av0, av3, av5, av6⟩
    exact safe (@F.stat_switch_nodefault_6_3 v6 (@F.out_ter_2 v0 v3) v5) (@total_stat_switch_nodefault_6_3 v6 (@F.out_ter_2 v0 v3) v5 av6 (@total_out_ter_2 v0 v3 av0 av3).2 av5).2

theorem domain_0081 (v2 : E .t_value) (v3 : E .t_resvalue) (v4 : E (.seq .t_stat)) (v5 : E (.seq .t_switchclause)) : Safe (@F.stat_switch_default_A_1_6 (@F.true_0) v2 v3 (@F.nil_0 .t_switchclause) v4 v5) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] h.2)))), (first (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] h.2)))))), (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] h.2)))))))⟩
  · rintro ⟨av2, av3, av4, av5⟩
    exact safe (@F.stat_switch_default_A_1_6 (@F.true_0) v2 v3 (@F.nil_0 .t_switchclause) v4 v5) (@total_stat_switch_default_A_1_6 (@F.true_0) v2 v3 (@F.nil_0 .t_switchclause) v4 v5 (@total_true_0).2 av2 av3 (@total_nil_0 .t_switchclause).2 av4 av5).2

theorem domain_0082 (v2 : E .t_value) (v3 : E .t_resvalue) (v4 : E (.seq .t_stat)) (v5 : E (.seq .t_switchclause)) : Safe (@F.stat_switch_default_A_1_6 (@F.false_0) v2 v3 (@F.nil_0 .t_switchclause) v4 v5) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] h.2)))), (first (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] h.2)))))), (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v2.val,v3.val,(@F.nil_0 .t_switchclause).val,v4.val,v5.val] h.2)))))))⟩
  · rintro ⟨av2, av3, av4, av5⟩
    exact safe (@F.stat_switch_default_A_1_6 (@F.false_0) v2 v3 (@F.nil_0 .t_switchclause) v4 v5) (@total_stat_switch_default_A_1_6 (@F.false_0) v2 v3 (@F.nil_0 .t_switchclause) v4 v5 (@total_false_0).2 av2 av3 (@total_nil_0 .t_switchclause).2 av4 av5).2

theorem domain_0083 (v2 : E .t_expr) (v4 : E .t_value) (v5 : E .t_resvalue) (v6 : E (.seq .t_stat)) (v7 : E (.seq .t_stat)) (v8 : E (.seq .t_switchclause)) (v9 : E (.seq .t_switchclause)) : Safe (@F.stat_switch_default_A_1_6 (@F.true_0) v4 v5 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8) v7 v9) ↔ v2.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true ∧ v9.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "switchclause_intro" [v2.val,v6.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v6).val,v8.val] (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] h.2))))))))), (first (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] h.2))), (first (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] h.2)))), (first (rest (inputs "switchclause_intro" [v2.val,v6.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v6).val,v8.val] (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] h.2)))))))))), (first (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] h.2)))))), (first (rest (inputs "::" [(@F.switchclause_intro_2 v2 v6).val,v8.val] (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] h.2)))))))), (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.true_0).val,v4.val,v5.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val,v7.val,v9.val] h.2)))))))⟩
  · rintro ⟨av2, av4, av5, av6, av7, av8, av9⟩
    exact safe (@F.stat_switch_default_A_1_6 (@F.true_0) v4 v5 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8) v7 v9) (@total_stat_switch_default_A_1_6 (@F.true_0) v4 v5 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8) v7 v9 (@total_true_0).2 av4 av5 (@total_sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8 (@total_switchclause_intro_2 v2 v6 av2 av6).2 av8).2 av7 av9).2

theorem domain_0084 (v2 : E .t_expr) (v3 : E .t_value) (v4 : E .t_resvalue) (v5 : E (.seq .t_stat)) (v6 : E (.seq .t_stat)) (v7 : E (.seq .t_switchclause)) (v8 : E (.seq .t_switchclause)) : Safe (@F.stat_switch_default_A_1_6 (@F.false_0) v3 v4 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7) v6 v8) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "switchclause_intro" [v2.val,v5.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v7.val] (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] h.2))))))))), (first (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] h.2))), (first (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] h.2)))), (first (rest (inputs "switchclause_intro" [v2.val,v5.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v7.val] (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] h.2)))))))))), (first (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] h.2)))))), (first (rest (inputs "::" [(@F.switchclause_intro_2 v2 v5).val,v7.val] (first (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] h.2)))))))), (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_1" [(@F.false_0).val,v3.val,v4.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7).val,v6.val,v8.val] h.2)))))))⟩
  · rintro ⟨av2, av3, av4, av5, av6, av7, av8⟩
    exact safe (@F.stat_switch_default_A_1_6 (@F.false_0) v3 v4 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7) v6 v8) (@total_stat_switch_default_A_1_6 (@F.false_0) v3 v4 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7) v6 v8 (@total_false_0).2 av3 av4 (@total_sym47 .t_switchclause (@F.switchclause_intro_2 v2 v5) v7 (@total_switchclause_intro_2 v2 v5 av2 av5).2 av7).2 av6 av8).2

theorem domain_0085 (v1 : E .t_state) (v4 : E .t_value) (v5 : E .t_value) (v6 : E .t_resvalue) (v7 : E (.seq .t_stat)) (v8 : E (.seq .t_switchclause)) (v9 : E (.seq .t_stat)) (v10 : E (.seq .t_switchclause)) : Safe (@F.stat_switch_default_A_2_7 (@F.ret_2 .t_value v1 v5) v4 v6 v7 v8 v9 v10) ↔ v1.val.ok = true ∧ v10.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true ∧ v9.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v5.val] (first (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] h.2)))), (first (rest (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] h.2)))))))), (first (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] h.2))), (first (rest (inputs "ret" [v1.val,v5.val] (first (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] h.2))))), (first (rest (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] h.2)))), (first (rest (rest (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] h.2)))))), (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_2" [(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val,v7.val,v8.val,v9.val,v10.val] h.2)))))))⟩
  · rintro ⟨av1, av10, av4, av5, av6, av7, av8, av9⟩
    exact safe (@F.stat_switch_default_A_2_7 (@F.ret_2 .t_value v1 v5) v4 v6 v7 v8 v9 v10) (@total_stat_switch_default_A_2_7 (@F.ret_2 .t_value v1 v5) v4 v6 v7 v8 v9 v10 (@total_ret_2 .t_value v1 v5 av1 av5).2 av4 av6 av7 av8 av9 av10).2

theorem domain_0086 (v2 : E .t_value) (v3 : E .t_resvalue) (v4 : E (.seq .t_switchclause)) (v5 : E (.seq .t_stat)) (v6 : E (.seq .t_stat)) (v7 : E (.seq .t_switchclause)) : Safe (@F.stat_switch_default_A_3_7 (@F.false_0) v2 v3 v5 v4 v6 v7) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "stat_switch_default_A_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] h.2))), (first (rest (rest (inputs "stat_switch_default_A_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] h.2)))), (first (rest (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] h.2)))))), (first (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] h.2))))), (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] h.2))))))), (first (rest (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] h.2))))))))⟩
  · rintro ⟨av2, av3, av4, av5, av6, av7⟩
    exact safe (@F.stat_switch_default_A_3_7 (@F.false_0) v2 v3 v5 v4 v6 v7) (@total_stat_switch_default_A_3_7 (@F.false_0) v2 v3 v5 v4 v6 v7 (@total_false_0).2 av2 av3 av5 av4 av6 av7).2

theorem domain_0087 (v2 : E .t_value) (v3 : E .t_resvalue) (v4 : E (.seq .t_switchclause)) (v5 : E (.seq .t_stat)) (v6 : E (.seq .t_stat)) (v7 : E (.seq .t_switchclause)) : Safe (@F.stat_switch_default_A_3_7 (@F.true_0) v2 v3 v5 v4 v6 v7) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "stat_switch_default_A_3" [(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] h.2))), (first (rest (rest (inputs "stat_switch_default_A_3" [(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] h.2)))), (first (rest (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] h.2)))))), (first (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] h.2))))), (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] h.2))))))), (first (rest (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_3" [(@F.true_0).val,v2.val,v3.val,v5.val,v4.val,v6.val,v7.val] h.2))))))))⟩
  · rintro ⟨av2, av3, av4, av5, av6, av7⟩
    exact safe (@F.stat_switch_default_A_3_7 (@F.true_0) v2 v3 v5 v4 v6 v7) (@total_stat_switch_default_A_3_7 (@F.true_0) v2 v3 v5 v4 v6 v7 (@total_true_0).2 av2 av3 av5 av4 av6 av7).2

theorem domain_0088 (v3 : E .t_resvalue) (v4 : E (.seq .t_stat)) (v5 : E (.seq .t_switchclause)) (v6 : E (.seq .t_stat)) (v7 : E (.seq .t_switchclause)) (v9 : E .t_value) : Safe (@F.stat_switch_default_A_4_6 v3 v9 v4 v5 v6 v7) ↔ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true ∧ v9.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_switch_default_A_4" [v3.val,v9.val,v4.val,v5.val,v6.val,v7.val] h.2)), (first (rest (rest (inputs "stat_switch_default_A_4" [v3.val,v9.val,v4.val,v5.val,v6.val,v7.val] h.2)))), (first (rest (rest (rest (inputs "stat_switch_default_A_4" [v3.val,v9.val,v4.val,v5.val,v6.val,v7.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_switch_default_A_4" [v3.val,v9.val,v4.val,v5.val,v6.val,v7.val] h.2)))))), (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_4" [v3.val,v9.val,v4.val,v5.val,v6.val,v7.val] h.2))))))), (first (rest (inputs "stat_switch_default_A_4" [v3.val,v9.val,v4.val,v5.val,v6.val,v7.val] h.2)))⟩
  · rintro ⟨av3, av4, av5, av6, av7, av9⟩
    exact safe (@F.stat_switch_default_A_4_6 v3 v9 v4 v5 v6 v7) (@total_stat_switch_default_A_4_6 v3 v9 v4 v5 v6 v7 av3 av9 av4 av5 av6 av7).2

theorem domain_0089 (v0 : E .t_state) (v3 : E .t_value) (v4 : E .t_resvalue) (v5 : E .t_resvalue) (v7 : E (.seq .t_switchclause)) (v8 : E (.seq .t_switchclause)) (v9 : E (.seq .t_stat)) : Safe (@F.stat_switch_default_A_5_6 v4 (@F.out_ter_2 v0 (@F.res_normal_1 v5)) v3 v7 v9 v8) ↔ v0.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true ∧ v9.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 v5).val] (first (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] h.2))))), (first (rest (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] h.2)))), (first (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] h.2)), (first (inputs "res_normal" [v5.val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 v5).val] (first (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] h.2)))))))), (first (rest (rest (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] h.2))))), (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] h.2))))))), (first (rest (rest (rest (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 (@F.res_normal_1 v5)).val,v3.val,v7.val,v9.val,v8.val] h.2))))))⟩
  · rintro ⟨av0, av3, av4, av5, av7, av8, av9⟩
    exact safe (@F.stat_switch_default_A_5_6 v4 (@F.out_ter_2 v0 (@F.res_normal_1 v5)) v3 v7 v9 v8) (@total_stat_switch_default_A_5_6 v4 (@F.out_ter_2 v0 (@F.res_normal_1 v5)) v3 v7 v9 v8 av4 (@total_out_ter_2 v0 (@F.res_normal_1 v5) av0 (@total_res_normal_1 v5 av5).2).2 av3 av7 av9 av8).2

theorem domain_0090 (v0 : E .t_state) (v3 : E .t_value) (v4 : E .t_resvalue) (v5 : E .t_res) (v6 : E (.seq .t_switchclause)) (v7 : E (.seq .t_switchclause)) (v8 : E (.seq .t_stat)) : Safe (@F.stat_switch_default_A_5_6 v4 (@F.out_ter_2 v0 v5) v3 v6 v8 v7) ↔ v0.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v0.val,v5.val] (first (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 v5).val,v3.val,v6.val,v8.val,v7.val] h.2))))), (first (rest (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 v5).val,v3.val,v6.val,v8.val,v7.val] h.2)))), (first (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 v5).val,v3.val,v6.val,v8.val,v7.val] h.2)), (first (rest (inputs "out_ter" [v0.val,v5.val] (first (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 v5).val,v3.val,v6.val,v8.val,v7.val] h.2)))))), (first (rest (rest (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 v5).val,v3.val,v6.val,v8.val,v7.val] h.2))))), (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 v5).val,v3.val,v6.val,v8.val,v7.val] h.2))))))), (first (rest (rest (rest (rest (inputs "stat_switch_default_A_5" [v4.val,(@F.out_ter_2 v0 v5).val,v3.val,v6.val,v8.val,v7.val] h.2))))))⟩
  · rintro ⟨av0, av3, av4, av5, av6, av7, av8⟩
    exact safe (@F.stat_switch_default_A_5_6 v4 (@F.out_ter_2 v0 v5) v3 v6 v8 v7) (@total_stat_switch_default_A_5_6 v4 (@F.out_ter_2 v0 v5) v3 v6 v8 v7 av4 (@total_out_ter_2 v0 v5 av0 av5).2 av3 av6 av8 av7).2

theorem domain_0091 (v2 : E .t_value) (v3 : E .t_resvalue) (v4 : E (.seq .t_stat)) : Safe (@F.stat_switch_default_B_1_4 v2 v3 v4 (@F.nil_0 .t_switchclause)) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_switch_default_B_1" [v2.val,v3.val,v4.val,(@F.nil_0 .t_switchclause).val] h.2)), (first (rest (inputs "stat_switch_default_B_1" [v2.val,v3.val,v4.val,(@F.nil_0 .t_switchclause).val] h.2))), (first (rest (rest (inputs "stat_switch_default_B_1" [v2.val,v3.val,v4.val,(@F.nil_0 .t_switchclause).val] h.2))))⟩
  · rintro ⟨av2, av3, av4⟩
    exact safe (@F.stat_switch_default_B_1_4 v2 v3 v4 (@F.nil_0 .t_switchclause)) (@total_stat_switch_default_B_1_4 v2 v3 v4 (@F.nil_0 .t_switchclause) av2 av3 av4 (@total_nil_0 .t_switchclause).2).2

theorem domain_0092 (v2 : E .t_expr) (v4 : E .t_value) (v5 : E .t_resvalue) (v6 : E (.seq .t_stat)) (v7 : E (.seq .t_stat)) (v8 : E (.seq .t_switchclause)) : Safe (@F.stat_switch_default_B_1_4 v4 v5 v7 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8)) ↔ v2.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "switchclause_intro" [v2.val,v6.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v6).val,v8.val] (first (rest (rest (rest (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] h.2))))))))), (first (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] h.2)), (first (rest (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] h.2))), (first (rest (inputs "switchclause_intro" [v2.val,v6.val] (first (inputs "::" [(@F.switchclause_intro_2 v2 v6).val,v8.val] (first (rest (rest (rest (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] h.2)))))))))), (first (rest (rest (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] h.2)))), (first (rest (inputs "::" [(@F.switchclause_intro_2 v2 v6).val,v8.val] (first (rest (rest (rest (inputs "stat_switch_default_B_1" [v4.val,v5.val,v7.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8).val] h.2))))))))⟩
  · rintro ⟨av2, av4, av5, av6, av7, av8⟩
    exact safe (@F.stat_switch_default_B_1_4 v4 v5 v7 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8)) (@total_stat_switch_default_B_1_4 v4 v5 v7 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8) av4 av5 av7 (@total_sym47 .t_switchclause (@F.switchclause_intro_2 v2 v6) v8 (@total_switchclause_intro_2 v2 v6 av2 av6).2 av8).2).2

theorem domain_0093 (v0 : E .t_state) (v4 : E .t_value) (v5 : E .t_value) (v6 : E .t_resvalue) (v7 : E (.seq .t_stat)) (v8 : E (.seq .t_switchclause)) (v9 : E (.seq .t_stat)) : Safe (@F.stat_switch_default_B_2_6 (@F.ret_2 .t_value v0 v5) v4 v6 v7 v9 v8) ↔ v0.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true ∧ v9.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v0.val,v5.val] (first (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] h.2)))), (first (rest (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] h.2))), (first (rest (inputs "ret" [v0.val,v5.val] (first (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] h.2))))), (first (rest (rest (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] h.2)))), (first (rest (rest (rest (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] h.2))))), (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] h.2))))))), (first (rest (rest (rest (rest (inputs "stat_switch_default_B_2" [(@F.ret_2 .t_value v0 v5).val,v4.val,v6.val,v7.val,v9.val,v8.val] h.2))))))⟩
  · rintro ⟨av0, av4, av5, av6, av7, av8, av9⟩
    exact safe (@F.stat_switch_default_B_2_6 (@F.ret_2 .t_value v0 v5) v4 v6 v7 v9 v8) (@total_stat_switch_default_B_2_6 (@F.ret_2 .t_value v0 v5) v4 v6 v7 v9 v8 (@total_ret_2 .t_value v0 v5 av0 av5).2 av4 av6 av7 av9 av8).2

theorem domain_0094 (v2 : E .t_value) (v3 : E .t_resvalue) (v4 : E (.seq .t_switchclause)) (v5 : E (.seq .t_stat)) (v6 : E (.seq .t_stat)) : Safe (@F.stat_switch_default_B_3_6 (@F.false_0) v2 v3 v5 v6 v4) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "stat_switch_default_B_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v6.val,v4.val] h.2))), (first (rest (rest (inputs "stat_switch_default_B_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v6.val,v4.val] h.2)))), (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_B_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v6.val,v4.val] h.2))))))), (first (rest (rest (rest (inputs "stat_switch_default_B_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v6.val,v4.val] h.2))))), (first (rest (rest (rest (rest (inputs "stat_switch_default_B_3" [(@F.false_0).val,v2.val,v3.val,v5.val,v6.val,v4.val] h.2))))))⟩
  · rintro ⟨av2, av3, av4, av5, av6⟩
    exact safe (@F.stat_switch_default_B_3_6 (@F.false_0) v2 v3 v5 v6 v4) (@total_stat_switch_default_B_3_6 (@F.false_0) v2 v3 v5 v6 v4 (@total_false_0).2 av2 av3 av5 av6 av4).2

theorem domain_0095 (v3 : E .t_resvalue) (v4 : E (.seq .t_stat)) (v5 : E (.seq .t_switchclause)) (v6 : E (.seq .t_stat)) (v8 : E .t_value) : Safe (@F.stat_switch_default_B_3_6 (@F.true_0) v8 v3 v4 v6 v5) ↔ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (rest (inputs "stat_switch_default_B_3" [(@F.true_0).val,v8.val,v3.val,v4.val,v6.val,v5.val] h.2)))), (first (rest (rest (rest (inputs "stat_switch_default_B_3" [(@F.true_0).val,v8.val,v3.val,v4.val,v6.val,v5.val] h.2))))), (first (rest (rest (rest (rest (rest (inputs "stat_switch_default_B_3" [(@F.true_0).val,v8.val,v3.val,v4.val,v6.val,v5.val] h.2))))))), (first (rest (rest (rest (rest (inputs "stat_switch_default_B_3" [(@F.true_0).val,v8.val,v3.val,v4.val,v6.val,v5.val] h.2)))))), (first (rest (inputs "stat_switch_default_B_3" [(@F.true_0).val,v8.val,v3.val,v4.val,v6.val,v5.val] h.2)))⟩
  · rintro ⟨av3, av4, av5, av6, av8⟩
    exact safe (@F.stat_switch_default_B_3_6 (@F.true_0) v8 v3 v4 v6 v5) (@total_stat_switch_default_B_3_6 (@F.true_0) v8 v3 v4 v6 v5 (@total_true_0).2 av8 av3 av4 av6 av5).2

theorem domain_0096 (v0 : E .t_state) (v3 : E .t_resvalue) (v4 : E (.seq .t_switchclause)) (v5 : E (.seq .t_stat)) : Safe (@F.stat_switch_default_B_4_3 (@F.out_ter_2 v0 (@F.res_normal_1 v3)) v5 v4) ↔ v0.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 v3).val] (first (inputs "stat_switch_default_B_4" [(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val,v5.val,v4.val] h.2)))), (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 v3).val] (first (inputs "stat_switch_default_B_4" [(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val,v5.val,v4.val] h.2))))))), (first (rest (rest (inputs "stat_switch_default_B_4" [(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val,v5.val,v4.val] h.2)))), (first (rest (inputs "stat_switch_default_B_4" [(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val,v5.val,v4.val] h.2)))⟩
  · rintro ⟨av0, av3, av4, av5⟩
    exact safe (@F.stat_switch_default_B_4_3 (@F.out_ter_2 v0 (@F.res_normal_1 v3)) v5 v4) (@total_stat_switch_default_B_4_3 (@F.out_ter_2 v0 (@F.res_normal_1 v3)) v5 v4 (@total_out_ter_2 v0 (@F.res_normal_1 v3) av0 (@total_res_normal_1 v3 av3).2).2 av5 av4).2

theorem domain_0097 (v4 : E (.seq .t_stat)) (v5 : E .t_value) (v6 : E .t_resvalue) (v7 : E (.seq .t_switchclause)) : Safe (@F.stat_switch_default_5_4 v5 v6 v4 v7) ↔ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (rest (inputs "stat_switch_default_5" [v5.val,v6.val,v4.val,v7.val] h.2)))), (first (inputs "stat_switch_default_5" [v5.val,v6.val,v4.val,v7.val] h.2)), (first (rest (inputs "stat_switch_default_5" [v5.val,v6.val,v4.val,v7.val] h.2))), (first (rest (rest (rest (inputs "stat_switch_default_5" [v5.val,v6.val,v4.val,v7.val] h.2)))))⟩
  · rintro ⟨av4, av5, av6, av7⟩
    exact safe (@F.stat_switch_default_5_4 v5 v6 v4 v7) (@total_stat_switch_default_5_4 v5 v6 v4 v7 av5 av6 av4 av7).2

theorem domain_0098 (v0 : E .t_state) (v4 : E .t_resvalue) (v5 : E (.seq .t_switchclause)) : Safe (@F.stat_switch_default_6_2 (@F.out_ter_2 v0 (@F.res_normal_1 v4)) v5) ↔ v0.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 v4).val] (first (inputs "stat_switch_default_6" [(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v5.val] h.2)))), (first (inputs "res_normal" [v4.val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 v4).val] (first (inputs "stat_switch_default_6" [(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v5.val] h.2))))))), (first (rest (inputs "stat_switch_default_6" [(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v5.val] h.2)))⟩
  · rintro ⟨av0, av4, av5⟩
    exact safe (@F.stat_switch_default_6_2 (@F.out_ter_2 v0 (@F.res_normal_1 v4)) v5) (@total_stat_switch_default_6_2 (@F.out_ter_2 v0 (@F.res_normal_1 v4)) v5 (@total_out_ter_2 v0 (@F.res_normal_1 v4) av0 (@total_res_normal_1 v4 av4).2).2 av5).2

theorem domain_0099 (v2 : E .t_resvalue) : Safe (@F.stat_switch_default_7_2 v2 (@F.nil_0 .t_switchclause)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "stat_switch_default_7" [v2.val,(@F.nil_0 .t_switchclause).val] h.2))
  · rintro av2
    exact safe (@F.stat_switch_default_7_2 v2 (@F.nil_0 .t_switchclause)) (@total_stat_switch_default_7_2 v2 (@F.nil_0 .t_switchclause) av2 (@total_nil_0 .t_switchclause).2).2

theorem domain_0100 (v2 : E (.seq .t_stat)) (v3 : E .t_resvalue) (v6 : E (.seq .t_switchclause)) (v7 : E .t_expr) : Safe (@F.stat_switch_default_7_2 v3 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6)) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "switchclause_intro" [v7.val,v2.val] (first (inputs "::" [(@F.switchclause_intro_2 v7 v2).val,v6.val] (first (rest (inputs "stat_switch_default_7" [v3.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6).val] h.2)))))))), (first (inputs "stat_switch_default_7" [v3.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6).val] h.2)), (first (rest (inputs "::" [(@F.switchclause_intro_2 v7 v2).val,v6.val] (first (rest (inputs "stat_switch_default_7" [v3.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6).val] h.2)))))), (first (inputs "switchclause_intro" [v7.val,v2.val] (first (inputs "::" [(@F.switchclause_intro_2 v7 v2).val,v6.val] (first (rest (inputs "stat_switch_default_7" [v3.val,(@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6).val] h.2)))))))⟩
  · rintro ⟨av2, av3, av6, av7⟩
    exact safe (@F.stat_switch_default_7_2 v3 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6)) (@total_stat_switch_default_7_2 v3 (@F.sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6) av3 (@total_sym47 .t_switchclause (@F.switchclause_intro_2 v7 v2) v6 (@total_switchclause_intro_2 v7 v2 av7 av2).2 av6).2).2

theorem domain_0101 (v0 : E .t_state) (v3 : E .t_resvalue) (v4 : E .t_resvalue) (v6 : E (.seq .t_switchclause)) : Safe (@F.stat_switch_default_8_3 v3 (@F.out_ter_2 v0 (@F.res_normal_1 v4)) v6) ↔ v0.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 v4).val] (first (rest (inputs "stat_switch_default_8" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v6.val] h.2))))), (first (inputs "stat_switch_default_8" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v6.val] h.2)), (first (inputs "res_normal" [v4.val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 v4).val] (first (rest (inputs "stat_switch_default_8" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v6.val] h.2)))))))), (first (rest (rest (inputs "stat_switch_default_8" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 v4)).val,v6.val] h.2))))⟩
  · rintro ⟨av0, av3, av4, av6⟩
    exact safe (@F.stat_switch_default_8_3 v3 (@F.out_ter_2 v0 (@F.res_normal_1 v4)) v6) (@total_stat_switch_default_8_3 v3 (@F.out_ter_2 v0 (@F.res_normal_1 v4)) v6 av3 (@total_out_ter_2 v0 (@F.res_normal_1 v4) av0 (@total_res_normal_1 v4 av4).2).2 av6).2

theorem domain_0102 (v0 : E .t_state) (v3 : E .t_res) (v4 : E (.seq .t_switchclause)) (v5 : E .t_resvalue) : Safe (@F.stat_switch_default_8_3 v5 (@F.out_ter_2 v0 v3) v4) ↔ v0.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v0.val,v3.val] (first (rest (inputs "stat_switch_default_8" [v5.val,(@F.out_ter_2 v0 v3).val,v4.val] h.2))))), (first (rest (inputs "out_ter" [v0.val,v3.val] (first (rest (inputs "stat_switch_default_8" [v5.val,(@F.out_ter_2 v0 v3).val,v4.val] h.2)))))), (first (rest (rest (inputs "stat_switch_default_8" [v5.val,(@F.out_ter_2 v0 v3).val,v4.val] h.2)))), (first (inputs "stat_switch_default_8" [v5.val,(@F.out_ter_2 v0 v3).val,v4.val] h.2))⟩
  · rintro ⟨av0, av3, av4, av5⟩
    exact safe (@F.stat_switch_default_8_3 v5 (@F.out_ter_2 v0 v3) v4) (@total_stat_switch_default_8_3 v5 (@F.out_ter_2 v0 v3) v4 av5 (@total_out_ter_2 v0 v3 av0 av3).2 av4).2

theorem domain_0103 (v2 : E .t_string) (v3 : E .t_stat) : Safe (@F.stat_label_2 v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_label" [v2.val,v3.val] h.2)), (first (rest (inputs "stat_label" [v2.val,v3.val] h.2)))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.stat_label_2 v2 v3) (@total_stat_label_2 v2 v3 av2 av3).2

theorem domain_0104 (v1 : E .t_state) (v2 : E .t_label) (v4 : E .t_res) : Safe (@F.stat_label_1_2 v2 (@F.out_ter_2 v1 v4)) ↔ v1.val.ok = true ∧ v2.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,v4.val] (first (rest (inputs "stat_label_1" [v2.val,(@F.out_ter_2 v1 v4).val] h.2))))), (first (inputs "stat_label_1" [v2.val,(@F.out_ter_2 v1 v4).val] h.2)), (first (rest (inputs "out_ter" [v1.val,v4.val] (first (rest (inputs "stat_label_1" [v2.val,(@F.out_ter_2 v1 v4).val] h.2))))))⟩
  · rintro ⟨av1, av2, av4⟩
    exact safe (@F.stat_label_1_2 v2 (@F.out_ter_2 v1 v4)) (@total_stat_label_1_2 v2 (@F.out_ter_2 v1 v4) av2 (@total_out_ter_2 v1 v4 av1 av4).2).2

theorem domain_0105 (v1 : E .t_state) (v3 : E .t_res) (v5 : E .t_label) : Safe (@F.stat_label_1_2 v5 (@F.out_ter_2 v1 v3)) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_label_1" [v5.val,(@F.out_ter_2 v1 v3).val] h.2))))), (first (rest (inputs "out_ter" [v1.val,v3.val] (first (rest (inputs "stat_label_1" [v5.val,(@F.out_ter_2 v1 v3).val] h.2)))))), (first (inputs "stat_label_1" [v5.val,(@F.out_ter_2 v1 v3).val] h.2))⟩
  · rintro ⟨av1, av3, av5⟩
    exact safe (@F.stat_label_1_2 v5 (@F.out_ter_2 v1 v3)) (@total_stat_label_1_2 v5 (@F.out_ter_2 v1 v3) av5 (@total_out_ter_2 v1 v3 av1 av3).2).2

theorem domain_0106 (v1 : E .t_state) (v3 : E .t_res) (v4 : E .t_resvalue) (v5 : E .t_label) (i3 : (@F.stat_label_1_2 v5 (@F.out_ter_2 v1 v3)).val.ok = true) : Safe (@F.res_intro_3 (@F.restype_break_0) v4 v5) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "res_intro" [(@F.restype_break_0).val,v4.val,v5.val] h.2)))
  · rintro av4
    exact safe (@F.res_intro_3 (@F.restype_break_0) v4 v5) (@total_res_intro_3 (@F.restype_break_0) v4 v5 (@total_restype_break_0).2 av4 (first (inputs "stat_label_1" [v5.val,(@F.out_ter_2 v1 v3).val] i3))).2

theorem domain_0107 (v2 : E .t_expr) : Safe (@F.stat_throw_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "stat_throw" [v2.val] h.2))
  · rintro av2
    exact safe (@F.stat_throw_1 v2) (@total_stat_throw_1 v2 av2).2

theorem domain_0108 (v1 : E .t_state) (v3 : E .t_value) : Safe (@F.stat_throw_1_1 (@F.ret_2 .t_value v1 v3)) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v3.val] (first (inputs "stat_throw_1" [(@F.ret_2 .t_value v1 v3).val] h.2)))), (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "stat_throw_1" [(@F.ret_2 .t_value v1 v3).val] h.2)))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.stat_throw_1_1 (@F.ret_2 .t_value v1 v3)) (@total_stat_throw_1_1 (@F.ret_2 .t_value v1 v3) (@total_ret_2 .t_value v1 v3 av1 av3).2).2

theorem domain_0109 (v2 : E .t_stat) (v3 : E (.opt (.pair .t_string .t_stat))) (v4 : E (.opt .t_stat)) : Safe (@F.stat_try_3 v2 v3 v4) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_try" [v2.val,v3.val,v4.val] h.2)), (first (rest (inputs "stat_try" [v2.val,v3.val,v4.val] h.2))), (first (rest (rest (inputs "stat_try" [v2.val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av2, av3, av4⟩
    exact safe (@F.stat_try_3 v2 v3 v4) (@total_stat_try_3 v2 v3 v4 av2 av3 av4).2

theorem domain_0110 (v1 : E .t_state) (v3 : E .t_res) (v4 : E (.opt (.pair .t_string .t_stat))) (v5 : E (.opt .t_stat)) : Safe (@F.stat_try_1_3 (@F.out_ter_2 v1 v3) v4 v5) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val] h.2)))), (first (rest (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val] h.2))))), (first (rest (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av1, av3, av4, av5⟩
    exact safe (@F.stat_try_1_3 (@F.out_ter_2 v1 v3) v4 v5) (@total_stat_try_1_3 (@F.out_ter_2 v1 v3) v4 v5 (@total_out_ter_2 v1 v3 av1 av3).2 av4 av5).2

theorem domain_0111 (v1 : E .t_state) (v3 : E .t_res) (v4 : E (.opt .t_stat)) : Safe (@F.stat_try_1_3 (@F.out_ter_2 v1 v3) (@F.None_0 (.pair .t_string .t_stat)) v4) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,(@F.None_0 (.pair .t_string .t_stat)).val,v4.val] h.2)))), (first (rest (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,(@F.None_0 (.pair .t_string .t_stat)).val,v4.val] h.2))))), (first (rest (rest (inputs "stat_try_1" [(@F.out_ter_2 v1 v3).val,(@F.None_0 (.pair .t_string .t_stat)).val,v4.val] h.2))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.stat_try_1_3 (@F.out_ter_2 v1 v3) (@F.None_0 (.pair .t_string .t_stat)) v4) (@total_stat_try_1_3 (@F.out_ter_2 v1 v3) (@F.None_0 (.pair .t_string .t_stat)) v4 (@total_out_ter_2 v1 v3 av1 av3).2 (@total_None_0 (.pair .t_string .t_stat)).2 av4).2

theorem domain_0112 (v2 : E .t_state) (v9 : E .t_string) (v10 : E .t_res) (v11 : E .t_stat) (v12 : E (.opt .t_stat)) : Safe (@F.stat_try_1_3 (@F.out_ter_2 v2 v10) (@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)) v12) ↔ v10.val.ok = true ∧ v11.val.ok = true ∧ v12.val.ok = true ∧ v2.val.ok = true ∧ v9.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] h.2))))), (first (rest (inputs "," [v9.val,v11.val] (first (inputs "Some" [(@F.sym42 .t_string .t_stat v9 v11).val] (first (rest (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] h.2)))))))), (first (rest (rest (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] h.2)))), (first (inputs "out_ter" [v2.val,v10.val] (first (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] h.2)))), (first (inputs "," [v9.val,v11.val] (first (inputs "Some" [(@F.sym42 .t_string .t_stat v9 v11).val] (first (rest (inputs "stat_try_1" [(@F.out_ter_2 v2 v10).val,(@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)).val,v12.val] h.2)))))))⟩
  · rintro ⟨av10, av11, av12, av2, av9⟩
    exact safe (@F.stat_try_1_3 (@F.out_ter_2 v2 v10) (@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)) v12) (@total_stat_try_1_3 (@F.out_ter_2 v2 v10) (@F.Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11)) v12 (@total_out_ter_2 v2 v10 av2 av10).2 (@total_Some_1 (.pair .t_string .t_stat) (@F.sym42 .t_string .t_stat v9 v11) (@total_sym42 .t_string .t_stat v9 v11 av9 av11).2).2 av12).2

theorem domain_0113 (v3 : E .t_state) (v6 : E (.seq .t_env_loc)) : Safe (@F.sym42 (.seq .t_env_loc) .t_state v6 v3) ↔ v3.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "," [v6.val,v3.val] h.2))), (first (inputs "," [v6.val,v3.val] h.2))⟩
  · rintro ⟨av3, av6⟩
    exact safe (@F.sym42 (.seq .t_env_loc) .t_state v6 v3) (@total_sym42 (.seq .t_env_loc) .t_state v6 v3 av6 av3).2

theorem domain_0114 (v7 : E (.seq .t_env_loc)) (v8 : E .t_env_loc) : Safe (@F.sym47 .t_env_loc v8 v7) ↔ v7.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "::" [v8.val,v7.val] h.2)))
  · rintro av7
    exact safe (@F.sym47 .t_env_loc v8 v7) (@total_sym47 .t_env_loc v8 v7 (Witness.total v8 rfl) av7).2

theorem domain_0115 (v0 : E .t_value) : Safe (@F.resvalue_value_1 v0) ↔ v0.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "resvalue_value" [v0.val] h.2))
  · rintro av0
    exact safe (@F.resvalue_value_1 v0) (@total_resvalue_value_1 v0 av0).2

theorem domain_0116 (v2 : E .t_state) (v3 : E (.seq .t_env_loc)) (v4 : E .t_stat) (v5 : E (.opt .t_stat)) : Safe (@F.stat_try_2_4 (@F.out_void_1 v2) v3 v4 v5) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_void" [v2.val] (first (inputs "stat_try_2" [(@F.out_void_1 v2).val,v3.val,v4.val,v5.val] h.2)))), (first (rest (inputs "stat_try_2" [(@F.out_void_1 v2).val,v3.val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "stat_try_2" [(@F.out_void_1 v2).val,v3.val,v4.val,v5.val] h.2)))), (first (rest (rest (rest (inputs "stat_try_2" [(@F.out_void_1 v2).val,v3.val,v4.val,v5.val] h.2)))))⟩
  · rintro ⟨av2, av3, av4, av5⟩
    exact safe (@F.stat_try_2_4 (@F.out_void_1 v2) v3 v4 v5) (@total_stat_try_2_4 (@F.out_void_1 v2) v3 v4 v5 (@total_out_void_1 v2 av2).2 av3 av4 av5).2

theorem domain_0117 (v1 : E .t_state) (v3 : E .t_res) (v4 : E (.opt .t_stat)) : Safe (@F.stat_try_3_2 (@F.out_ter_2 v1 v3) v4) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_try_3" [(@F.out_ter_2 v1 v3).val,v4.val] h.2)))), (first (rest (inputs "out_ter" [v1.val,v3.val] (first (inputs "stat_try_3" [(@F.out_ter_2 v1 v3).val,v4.val] h.2))))), (first (rest (inputs "stat_try_3" [(@F.out_ter_2 v1 v3).val,v4.val] h.2)))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.stat_try_3_2 (@F.out_ter_2 v1 v3) v4) (@total_stat_try_3_2 (@F.out_ter_2 v1 v3) v4 (@total_out_ter_2 v1 v3 av1 av3).2 av4).2

theorem domain_0118 (v2 : E .t_res) : Safe (@F.stat_try_4_2 v2 (@F.None_0 .t_stat)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "stat_try_4" [v2.val,(@F.None_0 .t_stat).val] h.2))
  · rintro av2
    exact safe (@F.stat_try_4_2 v2 (@F.None_0 .t_stat)) (@total_stat_try_4_2 v2 (@F.None_0 .t_stat) av2 (@total_None_0 .t_stat).2).2

theorem domain_0119 (v2 : E .t_res) (v3 : E .t_stat) : Safe (@F.stat_try_4_2 v2 (@F.Some_1 .t_stat v3)) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "stat_try_4" [v2.val,(@F.Some_1 .t_stat v3).val] h.2)), (first (inputs "Some" [v3.val] (first (rest (inputs "stat_try_4" [v2.val,(@F.Some_1 .t_stat v3).val] h.2)))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.stat_try_4_2 v2 (@F.Some_1 .t_stat v3)) (@total_stat_try_4_2 v2 (@F.Some_1 .t_stat v3) av2 (@total_Some_1 .t_stat v3 av3).2).2

theorem domain_0120 (v1 : E .t_state) (v3 : E .t_res) (v4 : E .t_resvalue) : Safe (@F.stat_try_5_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 v4))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (rest (inputs "stat_try_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val] h.2))))), (first (inputs "stat_try_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val] h.2)), (first (inputs "res_normal" [v4.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v4).val] (first (rest (inputs "stat_try_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 v4)).val] h.2))))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.stat_try_5_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 v4))) (@total_stat_try_5_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 v4)) av3 (@total_out_ter_2 v1 (@F.res_normal_1 v4) av1 (@total_res_normal_1 v4 av4).2).2).2

theorem domain_0121 (v2 : E .t_string) : Safe (@F.expr_identifier_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "expr_identifier" [v2.val] h.2))
  · rintro av2
    exact safe (@F.expr_identifier_1 v2) (@total_expr_identifier_1 v2 av2).2

theorem domain_0122 (v1 : E .t_state) (v3 : E .t_ref) : Safe (@F.expr_identifier_1_1 (@F.ret_2 .t_ref v1 v3)) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v3.val] (first (inputs "expr_identifier_1" [(@F.ret_2 .t_ref v1 v3).val] h.2)))), (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "expr_identifier_1" [(@F.ret_2 .t_ref v1 v3).val] h.2)))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.expr_identifier_1_1 (@F.ret_2 .t_ref v1 v3)) (@total_expr_identifier_1_1 (@F.ret_2 .t_ref v1 v3) (@total_ret_2 .t_ref v1 v3 av1 av3).2).2

theorem domain_0123 (v2 : E .t_literal) : Safe (@F.expr_literal_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "expr_literal" [v2.val] h.2))
  · rintro av2
    exact safe (@F.expr_literal_1 v2) (@total_expr_literal_1 v2 av2).2

theorem domain_0124 (v2 : E (.seq (.opt .t_expr))) : Safe (@F.expr_array_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "expr_array" [v2.val] h.2))
  · rintro av2
    exact safe (@F.expr_array_1 v2) (@total_expr_array_1 v2 av2).2

theorem domain_0125 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E (.seq (.opt .t_expr))) : Safe (@F.expr_array_0_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "expr_array_0" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] h.2)))), (first (rest (inputs "expr_array_0" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] h.2)))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.expr_array_0_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4) (@total_expr_array_0_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2 av4).2

theorem domain_0126 (v2 : E .t_object_loc) (v3 : E (.seq (.opt .t_expr))) : Safe (@F.expr_array_1_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "expr_array_1" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.expr_array_1_2 v2 v3) (@total_expr_array_1_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0127 (v5 : E (.seq (.opt .t_expr))) (v6 : E (.seq (.opt .t_expr))) : Safe (@F.LibList_append_2 (.opt .t_expr) v5 v6) ↔ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "LibList.append" [v5.val,v6.val] h.2)), (first (rest (inputs "LibList.append" [v5.val,v6.val] h.2)))⟩
  · rintro ⟨av5, av6⟩
    exact safe (@F.LibList_append_2 (.opt .t_expr) v5 v6) (append rfl v5 v6 av5 av6).2

theorem domain_0128 (local0 : E .t_expr) (local1 : E (.seq (.opt .t_expr))) : Safe (@F.sym38 (.opt .t_expr) local1 (@F.Some_1 .t_expr local0)) ↔ local0.val.ok = true ∧ local1.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "Some" [local0.val] (first (rest (inputs "&" [local1.val,(@F.Some_1 .t_expr local0).val] h.2))))), (first (inputs "&" [local1.val,(@F.Some_1 .t_expr local0).val] h.2))⟩
  · rintro ⟨alocal0, alocal1⟩
    exact safe (@F.sym38 (.opt .t_expr) local1 (@F.Some_1 .t_expr local0)) (@total_sym38 (.opt .t_expr) local1 (@F.Some_1 .t_expr local0) alocal1 (@total_Some_1 .t_expr local0 alocal0).2).2

theorem domain_0129 (local0 : E .t_expr) : Safe (@F.Some_1 .t_expr local0) ↔ local0.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "Some" [local0.val] h.2))
  · rintro alocal0
    exact safe (@F.Some_1 .t_expr local0) (@total_Some_1 .t_expr local0 alocal0).2

theorem domain_0130 (v2 : E .t_object_loc) (v3 : E (.seq (.opt .t_expr))) (v4 : E .t_int) : Safe (@F.expr_array_2_3 v2 v3 v4) ↔ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "expr_array_2" [v2.val,v3.val,v4.val] h.2))), (first (rest (rest (inputs "expr_array_2" [v2.val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av3, av4⟩
    exact safe (@F.expr_array_2_3 v2 v3 v4) (@total_expr_array_2_3 v2 v3 v4 (Witness.total v2 rfl) av3 av4).2

theorem domain_0131 (v2 : E .t_object_loc) (v3 : E .t_int) : Safe (@F.expr_array_3_3 v2 (@F.nil_0 (.opt .t_expr)) v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "expr_array_3" [v2.val,(@F.nil_0 (.opt .t_expr)).val,v3.val] h.2))))
  · rintro av3
    exact safe (@F.expr_array_3_3 v2 (@F.nil_0 (.opt .t_expr)) v3) (@total_expr_array_3_3 v2 (@F.nil_0 (.opt .t_expr)) v3 (Witness.total v2 rfl) (@total_nil_0 (.opt .t_expr)).2 av3).2

theorem domain_0132 (v2 : E .t_object_loc) (v3 : E (.seq (.opt .t_expr))) (v8 : E .t_int) : Safe (@F.expr_array_3_3 v2 (@F.sym47 (.opt .t_expr) (@F.None_0 .t_expr) v3) v8) ↔ v3.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "::" [(@F.None_0 .t_expr).val,v3.val] (first (rest (inputs "expr_array_3" [v2.val,(@F.sym47 (.opt .t_expr) (@F.None_0 .t_expr) v3).val,v8.val] h.2)))))), (first (rest (rest (inputs "expr_array_3" [v2.val,(@F.sym47 (.opt .t_expr) (@F.None_0 .t_expr) v3).val,v8.val] h.2))))⟩
  · rintro ⟨av3, av8⟩
    exact safe (@F.expr_array_3_3 v2 (@F.sym47 (.opt .t_expr) (@F.None_0 .t_expr) v3) v8) (@total_expr_array_3_3 v2 (@F.sym47 (.opt .t_expr) (@F.None_0 .t_expr) v3) v8 (Witness.total v2 rfl) (@total_sym47 (.opt .t_expr) (@F.None_0 .t_expr) v3 (@total_None_0 .t_expr).2 av3).2 av8).2

theorem domain_0133 (local0 : E .t_expr) (local1 : E (.seq (.opt .t_expr))) : Safe (@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr local0) local1) ↔ local0.val.ok = true ∧ local1.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "Some" [local0.val] (first (inputs "::" [(@F.Some_1 .t_expr local0).val,local1.val] h.2)))), (first (rest (inputs "::" [(@F.Some_1 .t_expr local0).val,local1.val] h.2)))⟩
  · rintro ⟨alocal0, alocal1⟩
    exact safe (@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr local0) local1) (@total_sym47 (.opt .t_expr) (@F.Some_1 .t_expr local0) local1 (@total_Some_1 .t_expr local0 alocal0).2 alocal1).2

theorem domain_0134 (v2 : E .t_object_loc) (v5 : E (.seq (.opt .t_expr))) (v6 : E .t_expr) (v7 : E .t_int) : Safe (@F.expr_array_3_3 v2 (@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5) v7) ↔ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "::" [(@F.Some_1 .t_expr v6).val,v5.val] (first (rest (inputs "expr_array_3" [v2.val,(@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5).val,v7.val] h.2)))))), (first (inputs "Some" [v6.val] (first (inputs "::" [(@F.Some_1 .t_expr v6).val,v5.val] (first (rest (inputs "expr_array_3" [v2.val,(@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5).val,v7.val] h.2))))))), (first (rest (rest (inputs "expr_array_3" [v2.val,(@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5).val,v7.val] h.2))))⟩
  · rintro ⟨av5, av6, av7⟩
    exact safe (@F.expr_array_3_3 v2 (@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5) v7) (@total_expr_array_3_3 v2 (@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5) v7 (Witness.total v2 rfl) (@total_sym47 (.opt .t_expr) (@F.Some_1 .t_expr v6) v5 (@total_Some_1 .t_expr v6 av6).2 av5).2 av7).2

theorem domain_0135 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (v7 : E (.seq (.opt .t_expr))) (v8 : E .t_int) : Safe (@F.expr_array_3_1_4 v3 (@F.ret_2 .t_value v1 v4) v7 v8) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_array_3_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val] h.2))))), (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_array_3_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val] h.2)))))), (first (rest (rest (inputs "expr_array_3_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val] h.2)))), (first (rest (rest (rest (inputs "expr_array_3_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v7.val,v8.val] h.2)))))⟩
  · rintro ⟨av1, av4, av7, av8⟩
    exact safe (@F.expr_array_3_1_4 v3 (@F.ret_2 .t_value v1 v4) v7 v8) (@total_expr_array_3_1_4 v3 (@F.ret_2 .t_value v1 v4) v7 v8 (Witness.total v3 rfl) (@total_ret_2 .t_value v1 v4 av1 av4).2 av7 av8).2

theorem domain_0136 (v0 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_value) (v7 : E (.seq (.opt .t_expr))) (v8 : E .t_int) : Safe (@F.expr_array_3_2_5 v3 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v7 v8) ↔ v0.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] h.2)))))), (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] h.2))))))))))), (first (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] h.2))), (first (rest (rest (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] h.2))))), (first (rest (rest (rest (rest (inputs "expr_array_3_2" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val,v8.val] h.2))))))⟩
  · rintro ⟨av0, av4, av5, av7, av8⟩
    exact safe (@F.expr_array_3_2_5 v3 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v7 v8) (@total_expr_array_3_2_5 v3 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v7 v8 (Witness.total v3 rfl) av5 (@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v4)) av0 (@total_res_normal_1 (@F.resvalue_value_1 v4) (@total_resvalue_value_1 v4 av4).2).2).2 av7 av8).2

theorem domain_0137 (v0 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_int) (v6 : E (.seq (.opt .t_expr))) (v7 : E .t_int) : Safe (@F.expr_array_3_3_5 v3 v4 (@F.ret_2 .t_int v0 v5) v6 v7) ↔ v0.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v0.val,v5.val] (first (rest (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] h.2)))))), (first (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] h.2))), (first (rest (inputs "ret" [v0.val,v5.val] (first (rest (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] h.2))))))), (first (rest (rest (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] h.2))))), (first (rest (rest (rest (rest (inputs "expr_array_3_3" [v3.val,v4.val,(@F.ret_2 .t_int v0 v5).val,v6.val,v7.val] h.2))))))⟩
  · rintro ⟨av0, av4, av5, av6, av7⟩
    exact safe (@F.expr_array_3_3_5 v3 v4 (@F.ret_2 .t_int v0 v5) v6 v7) (@total_expr_array_3_3_5 v3 v4 (@F.ret_2 .t_int v0 v5) v6 v7 (Witness.total v3 rfl) av4 (@total_ret_2 .t_int v0 v5 av0 av5).2 av6 av7).2

theorem domain_0138 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_string) (v6 : E (.seq (.opt .t_expr))) : Safe (@F.expr_array_3_4_4 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))) v6) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] h.2)))))), (first (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] h.2))), (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] h.2))))))))))))))), (first (rest (rest (rest (inputs "expr_array_3_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val,v6.val] h.2)))))⟩
  · rintro ⟨av1, av4, av5, av6⟩
    exact safe (@F.expr_array_3_4_4 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))) v6) (@total_expr_array_3_4_4 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))) v6 (Witness.total v3 rfl) av4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)) (@total_value_prim_1 (@F.prim_string_1 v5) (@total_prim_string_1 v5 av5).2).2).2).2).2 av6).2

theorem domain_0139 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E (.seq (.opt .t_expr))) (v7 : E .t_bool) : Safe (@F.expr_array_3_5_3 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))) v4) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7)))).val] (first (rest (inputs "expr_array_3_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))).val,v4.val] h.2))))), (first (rest (rest (inputs "expr_array_3_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))).val,v4.val] h.2)))), (first (inputs "prim_bool" [v7.val] (first (inputs "value_prim" [(@F.prim_bool_1 v7).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v7)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7)))).val] (first (rest (inputs "expr_array_3_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))).val,v4.val] h.2))))))))))))))⟩
  · rintro ⟨av1, av4, av7⟩
    exact safe (@F.expr_array_3_5_3 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))) v4) (@total_expr_array_3_5_3 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))) v4 (Witness.total v3 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7)) (@total_value_prim_1 (@F.prim_bool_1 v7) (@total_prim_bool_1 v7 av7).2).2).2).2).2 av4).2

theorem domain_0140 (v0 : E .t_state) (v3 : E .t_object_loc) (v5 : E .t_int) : Safe (@F.expr_array_add_length_3 v3 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))) ↔ v0.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (rest (rest (inputs "expr_array_add_length" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] h.2)))))), (first (rest (inputs "expr_array_add_length" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] h.2)))⟩
  · rintro ⟨av0, av5⟩
    exact safe (@F.expr_array_add_length_3 v3 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))) (@total_expr_array_add_length_3 v3 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) (Witness.total v3 rfl) av5 (@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) av0 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2).2

theorem domain_0141 (v2 : E .t_object_loc) (v5 : E .t_int) : Safe (@F.expr_array_add_length_0_2 v2 v5) ↔ v5.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "expr_array_add_length_0" [v2.val,v5.val] h.2)))
  · rintro av5
    exact safe (@F.expr_array_add_length_0_2 v2 v5) (@total_expr_array_add_length_0_2 v2 v5 (Witness.total v2 rfl) av5).2

theorem domain_0142 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (v7 : E .t_int) : Safe (@F.expr_array_add_length_1_3 v3 v7 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_add_length_1" [v3.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2)))))), (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (rest (inputs "expr_array_add_length_1" [v3.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2))))))))))), (first (rest (inputs "expr_array_add_length_1" [v3.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2)))⟩
  · rintro ⟨av1, av4, av7⟩
    exact safe (@F.expr_array_add_length_1_3 v3 v7 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))) (@total_expr_array_add_length_1_3 v3 v7 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) (Witness.total v3 rfl) av7 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v4) (@total_resvalue_value_1 v4 av4).2).2).2).2

theorem domain_0143 (v1 : E .t_state) (v3 : E .t_object_loc) (v5 : E .t_int) (v7 : E .t_int) : Safe (@F.expr_array_add_length_2_3 v3 (@F.ret_2 .t_int v1 v5) v7) ↔ v1.val.ok = true ∧ v5.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_array_add_length_2" [v3.val,(@F.ret_2 .t_int v1 v5).val,v7.val] h.2))))), (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_array_add_length_2" [v3.val,(@F.ret_2 .t_int v1 v5).val,v7.val] h.2)))))), (first (rest (rest (inputs "expr_array_add_length_2" [v3.val,(@F.ret_2 .t_int v1 v5).val,v7.val] h.2))))⟩
  · rintro ⟨av1, av5, av7⟩
    exact safe (@F.expr_array_add_length_2_3 v3 (@F.ret_2 .t_int v1 v5) v7) (@total_expr_array_add_length_2_3 v3 (@F.ret_2 .t_int v1 v5) v7 (Witness.total v3 rfl) (@total_ret_2 .t_int v1 v5 av1 av5).2 av7).2

theorem domain_0144 (v0 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_int) : Safe (@F.expr_array_add_length_3_2 v3 (@F.ret_2 .t_int v0 v4)) ↔ v0.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v0.val,v4.val] (first (rest (inputs "expr_array_add_length_3" [v3.val,(@F.ret_2 .t_int v0 v4).val] h.2))))), (first (rest (inputs "ret" [v0.val,v4.val] (first (rest (inputs "expr_array_add_length_3" [v3.val,(@F.ret_2 .t_int v0 v4).val] h.2))))))⟩
  · rintro ⟨av0, av4⟩
    exact safe (@F.expr_array_add_length_3_2 v3 (@F.ret_2 .t_int v0 v4)) (@total_expr_array_add_length_3_2 v3 (@F.ret_2 .t_int v0 v4) (Witness.total v3 rfl) (@total_ret_2 .t_int v0 v4 av0 av4).2).2

theorem domain_0145 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_res) : Safe (@F.expr_array_add_length_4_2 v3 (@F.out_ter_2 v1 v4)) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,v4.val] (first (rest (inputs "expr_array_add_length_4" [v3.val,(@F.out_ter_2 v1 v4).val] h.2))))), (first (rest (inputs "out_ter" [v1.val,v4.val] (first (rest (inputs "expr_array_add_length_4" [v3.val,(@F.out_ter_2 v1 v4).val] h.2))))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.expr_array_add_length_4_2 v3 (@F.out_ter_2 v1 v4)) (@total_expr_array_add_length_4_2 v3 (@F.out_ter_2 v1 v4) (Witness.total v3 rfl) (@total_out_ter_2 v1 v4 av1 av4).2).2

theorem domain_0146 (v2 : E (.seq (.pair .t_propname .t_propbody))) : Safe (@F.expr_object_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "expr_object" [v2.val] h.2))
  · rintro av2
    exact safe (@F.expr_object_1 v2) (@total_expr_object_1 v2 av2).2

theorem domain_0147 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E (.seq (.pair .t_propname .t_propbody))) : Safe (@F.expr_object_0_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "expr_object_0" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] h.2)))), (first (rest (inputs "expr_object_0" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] h.2)))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.expr_object_0_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4) (@total_expr_object_0_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2 av4).2

theorem domain_0148 (v3 : E .t_object_loc) (v4 : E .t_propname) (v5 : E .t_propbody) (v6 : E (.seq (.pair .t_propname .t_propbody))) : Safe (@F.expr_object_1_2 v3 (@F.sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6)) ↔ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "," [v4.val,v5.val] (first (inputs "::" [(@F.sym42 .t_propname .t_propbody v4 v5).val,v6.val] (first (rest (inputs "expr_object_1" [v3.val,(@F.sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6).val] h.2))))))), (first (rest (inputs "," [v4.val,v5.val] (first (inputs "::" [(@F.sym42 .t_propname .t_propbody v4 v5).val,v6.val] (first (rest (inputs "expr_object_1" [v3.val,(@F.sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6).val] h.2)))))))), (first (rest (inputs "::" [(@F.sym42 .t_propname .t_propbody v4 v5).val,v6.val] (first (rest (inputs "expr_object_1" [v3.val,(@F.sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6).val] h.2))))))⟩
  · rintro ⟨av4, av5, av6⟩
    exact safe (@F.expr_object_1_2 v3 (@F.sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6)) (@total_expr_object_1_2 v3 (@F.sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6) (Witness.total v3 rfl) (@total_sym47 (.pair .t_propname .t_propbody) (@F.sym42 .t_propname .t_propbody v4 v5) v6 (@total_sym42 .t_propname .t_propbody v4 v5 av4 av5).2 av6).2).2

theorem domain_0149 (v2 : E .t_expr) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E (.seq (.pair .t_propname .t_propbody))) : Safe (@F.expr_object_2_4 v3 v4 (@F.propbody_val_1 v2) v5) ↔ v2.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "propbody_val" [v2.val] (first (rest (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_val_1 v2).val,v5.val] h.2)))))), (first (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_val_1 v2).val,v5.val] h.2))), (first (rest (rest (rest (inputs "expr_object_2" [v3.val,v4.val,(@F.propbody_val_1 v2).val,v5.val] h.2)))))⟩
  · rintro ⟨av2, av4, av5⟩
    exact safe (@F.expr_object_2_4 v3 v4 (@F.propbody_val_1 v2) v5) (@total_expr_object_2_4 v3 v4 (@F.propbody_val_1 v2) v5 (Witness.total v3 rfl) av4 (@total_propbody_val_1 v2 av2).2 av5).2

theorem domain_0150 (v0 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) (v6 : E .t_value) (v8 : E (.seq (.pair .t_propname .t_propbody))) : Safe (@F.expr_object_3_val_4 v3 v4 (@F.ret_2 .t_value v0 v6) v8) ↔ v0.val.ok = true ∧ v4.val.ok = true ∧ v6.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v0.val,v6.val] (first (rest (rest (inputs "expr_object_3_val" [v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val] h.2)))))), (first (rest (inputs "expr_object_3_val" [v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val] h.2))), (first (rest (inputs "ret" [v0.val,v6.val] (first (rest (rest (inputs "expr_object_3_val" [v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val] h.2))))))), (first (rest (rest (rest (inputs "expr_object_3_val" [v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val] h.2)))))⟩
  · rintro ⟨av0, av4, av6, av8⟩
    exact safe (@F.expr_object_3_val_4 v3 v4 (@F.ret_2 .t_value v0 v6) v8) (@total_expr_object_3_val_4 v3 v4 (@F.ret_2 .t_value v0 v6) v8 (Witness.total v3 rfl) av4 (@total_ret_2 .t_value v0 v6 av0 av6).2 av8).2

end JsProof.JSCert.Typed.Total.Site.Arguments
