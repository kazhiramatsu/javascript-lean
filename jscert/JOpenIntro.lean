import JComposition
namespace JsProof.JSCert.Typed.Execution.Open
variable {need : Needs}
open Concrete
set_option maxHeartbeats 0
set_option maxRecDepth 6000

variable {cfg : Input} {g x y : Judgment}
theorem leaf (r : Applies cfg g []) : Open cfg need g :=
  .infer r (by simp)
theorem one (r : Applies cfg g [x]) (a : Open cfg need x) : Open cfg need g :=
  .infer r (by simpa using a)
theorem two (r : Applies cfg g [x,y]) (a : Open cfg need x) (b : Open cfg need y) : Open cfg need g :=
  .infer r (by simpa using And.intro a b)
theorem red_javascript_intro (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_prog) (v3 : E .t_prog) (v4 : E .t_out) (v5 : E .t_out)
    (h0 : (v0 = (F.state_initial_0))) (h1 : (v3 = (F.add_infos_prog_2 (F.strictness_false_0) v2))) (h2 : (v1 = (F.execution_ctx_initial_1 (F.prog_intro_strictness_1 v3)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_binding_inst_4 (F.codetype_global_0) (F.None_0) v3 (F.nil_0)) v5)) (d1 : Open cfg need (.prog v0 v1 (F.javascript_1_2 v5 v3) v4)) :
    Open cfg need (.javascript v2 v4) :=
  two (Applies.useFamily00 (Family00.red_javascript_intro v0 v1 v2 v3 v4 v5 h0 h1 h2)) d0 d1
theorem red_prog_abort (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_ext_prog) (v3 : E .t_out)
    (h0 : ((F.out_of_ext_prog_1 v2) = (F.Some_1 v3))) (h1 : (holds (F.abort_1 v3))) (h2 : (¬ (holds (F.abort_intercepted_prog_1 v2)))) :
    Open cfg need (.prog v0 v1 v2 v3) :=
  leaf (Applies.useFamily00 (Family00.red_prog_abort v0 v1 v2 v3 h0 h1 h2))
theorem red_javascript_intro_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_prog) (v4 : E .t_out)
    (d0 : Open cfg need (.prog v1 v2 v3 v4)) :
    Open cfg need (.prog v0 v2 (F.javascript_1_2 (F.out_void_1 v1) v3) v4) :=
  one (Applies.useFamily00 (Family00.red_javascript_intro_1 v0 v1 v2 v3 v4)) d0
theorem red_prog_nil (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_bool)
     :
    Open cfg need (.prog v0 v1 (F.prog_intro_2 v2 (F.nil_0)) (F.out_ter_2 v0 (F.resvalue_empty_0))) :=
  leaf (Applies.useFamily00 (Family00.red_prog_nil v0 v1 v2))
theorem red_prog_cons (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_bool) (v3 : E .t_element) (v4 : E (.seq .t_element)) (v5 : E .t_out) (v6 : E .t_out)
    (d0 : Open cfg need (.prog v0 v1 (F.prog_intro_2 v2 v4) v5)) (d1 : Open cfg need (.prog v0 v1 (F.prog_1_2 v5 v3) v6)) :
    Open cfg need (.prog v0 v1 (F.prog_intro_2 v2 (F.sym38 v4 v3)) v6) :=
  two (Applies.useFamily00 (Family00.red_prog_cons v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_prog_1_funcdecl (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue) (v4 : E .t_string) (v5 : E (.seq .t_string)) (v6 : E .t_funcbody)
     :
    Open cfg need (.prog v0 v2 (F.prog_1_2 (F.out_ter_2 v1 v3) (F.element_func_decl_3 v4 v5 v6)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily00 (Family00.red_prog_1_funcdecl v0 v1 v2 v3 v4 v5 v6))
theorem red_prog_1_stat (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_stat) (v4 : E .t_resvalue) (v5 : E .t_out) (v6 : E .t_out)
    (d0 : Open cfg need (.stat v1 v2 v3 v5)) (d1 : Open cfg need (.prog v1 v2 (F.prog_2_2 v4 v5) v6)) :
    Open cfg need (.prog v0 v2 (F.prog_1_2 (F.out_ter_2 v1 v4) (F.element_stat_1 v3)) v6) :=
  two (Applies.useFamily00 (Family00.red_prog_1_stat v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_prog_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_res) (v4 : E .t_res) (v5 : E .t_resvalue)
    (h0 : (v4 = (F.res_overwrite_value_if_empty_2 v5 v3))) :
    Open cfg need (.prog v0 v2 (F.prog_2_2 v5 (F.out_ter_2 v1 v3)) (F.out_ter_2 v1 v4)) :=
  leaf (Applies.useFamily00 (Family00.red_prog_2 v0 v1 v2 v3 v4 v5 h0))
theorem red_stat_abort (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_ext_stat) (v3 : E .t_out)
    (h0 : ((F.out_of_ext_stat_1 v2) = (F.Some_1 v3))) (h1 : (holds (F.abort_1 v3))) (h2 : (¬ (holds (F.abort_intercepted_stat_1 v2)))) (h3 : (canPropagate v2)) :
    Open cfg need (.stat v0 v1 v2 v3) :=
  leaf (Applies.useFamily00 (Family00.red_stat_abort v0 v1 v2 v3 h0 h1 h2 h3))
theorem red_stat_block_nil (v0 : E .t_state) (v1 : E .t_execution_ctx)
     :
    Open cfg need (.stat v0 v1 (F.stat_block_1 (F.nil_0)) (F.out_ter_2 v0 (F.resvalue_empty_0))) :=
  leaf (Applies.useFamily00 (Family00.red_stat_block_nil v0 v1))
theorem red_stat_block_cons (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_stat) (v3 : E (.seq .t_stat)) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_block_1 v3) v4)) (d1 : Open cfg need (.stat v0 v1 (F.stat_block_1_2 v4 v2) v5)) :
    Open cfg need (.stat v0 v1 (F.stat_block_1 (F.sym41 v3 (F.sym47 v2 (F.nil_0)))) v5) :=
  two (Applies.useFamily00 (Family00.red_stat_block_cons v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_stat_block_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_stat) (v4 : E .t_resvalue) (v5 : E .t_out) (v6 : E .t_out)
    (d0 : Open cfg need (.stat v1 v2 v3 v6)) (d1 : Open cfg need (.stat v1 v2 (F.stat_block_2_2 v4 v6) v5)) :
    Open cfg need (.stat v0 v2 (F.stat_block_1_2 (F.out_ter_2 v1 v4) v3) v5) :=
  two (Applies.useFamily00 (Family00.red_stat_block_1 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_stat_block_2_throw (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_res) (v4 : E .t_resvalue)
    (h0 : ((F.res_type_1 v3) = (F.restype_throw_0))) :
    Open cfg need (.stat v0 v2 (F.stat_block_2_2 v4 (F.out_ter_2 v1 v3)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily00 (Family00.red_stat_block_2_throw v0 v1 v2 v3 v4 h0))
theorem red_stat_block_2_not_throw (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_res) (v4 : E .t_res) (v5 : E .t_resvalue)
    (h0 : ((F.res_type_1 v3) ≠ (F.restype_throw_0))) (h1 : (v4 = (F.res_overwrite_value_if_empty_2 v5 v3))) :
    Open cfg need (.stat v0 v2 (F.stat_block_2_2 v5 (F.out_ter_2 v1 v3)) (F.out_ter_2 v1 v4)) :=
  leaf (Applies.useFamily00 (Family00.red_stat_block_2_not_throw v0 v1 v2 v3 v4 v5 h0 h1))
theorem red_stat_var_decl_nil (v0 : E .t_state) (v1 : E .t_execution_ctx)
     :
    Open cfg need (.stat v0 v1 (F.stat_var_decl_1 (F.nil_0)) (F.out_ter_2 v0 (F.res_empty_0))) :=
  leaf (Applies.useFamily00 (Family00.red_stat_var_decl_nil v0 v1))
theorem red_stat_var_decl_cons (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_out) (v3 : E .t_out) (v4 : E (.pair .t_string (.opt .t_expr))) (v5 : E (.seq (.pair .t_string (.opt .t_expr))))
    (d0 : Open cfg need (.stat v0 v1 (F.stat_var_decl_item_1 v4) v3)) (d1 : Open cfg need (.stat v0 v1 (F.stat_var_decl_1_2 v3 v5) v2)) :
    Open cfg need (.stat v0 v1 (F.stat_var_decl_1 (F.sym47 v4 v5)) v2) :=
  two (Applies.useFamily00 (Family00.red_stat_var_decl_cons v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_stat_var_decl_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E (.seq (.pair .t_string (.opt .t_expr)))) (v4 : E .t_out) (v5 : E .t_resvalue)
    (d0 : Open cfg need (.stat v0 v2 (F.stat_var_decl_1 v3) v4)) :
    Open cfg need (.stat v1 v2 (F.stat_var_decl_1_2 (F.out_ter_2 v0 v5) v3) v4) :=
  one (Applies.useFamily00 (Family00.red_stat_var_decl_1 v0 v1 v2 v3 v4 v5)) d0
theorem red_stat_var_decl_item_none (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_string)
     :
    Open cfg need (.stat v0 v1 (F.stat_var_decl_item_1 (F.sym42 v2 (F.None_0))) (F.out_ter_2 v0 v2)) :=
  leaf (Applies.useFamily00 (Family00.red_stat_var_decl_item_none v0 v1 v2))
theorem red_stat_var_decl_item_some (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_string) (v3 : E .t_expr) (v4 : E (.reply .t_ref)) (v5 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_identifier_resolution_2 v1 v2) v4)) (d1 : Open cfg need (.stat v0 v1 (F.stat_var_decl_item_1_3 v2 v4 v3) v5)) :
    Open cfg need (.stat v0 v1 (F.stat_var_decl_item_1 (F.sym42 v2 (F.Some_1 v3))) v5) :=
  two (Applies.useFamily00 (Family00.red_stat_var_decl_item_some v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_stat_var_decl_item_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_string) (v4 : E .t_expr) (v5 : E .t_ref) (v6 : E (.reply .t_value)) (v7 : E .t_out)
    (d0 : Open cfg need (.spec v0 v2 (F.spec_expr_get_value_1 v4) v6)) (d1 : Open cfg need (.stat v0 v2 (F.stat_var_decl_item_2_3 v3 v5 v6) v7)) :
    Open cfg need (.stat v1 v2 (F.stat_var_decl_item_1_3 v3 (F.ret_2 v0 v5) v4) v7) :=
  two (Applies.useFamily00 (Family00.red_stat_var_decl_item_1 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_stat_var_decl_item_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_ref) (v4 : E .t_value) (v5 : E .t_out) (v6 : E .t_out) (v7 : E .t_string)
    (d0 : Open cfg need (.expr v0 v2 (F.spec_put_value_2 v3 v4) v6)) (d1 : Open cfg need (.stat v0 v2 (F.stat_var_decl_item_3_2 v7 v6) v5)) :
    Open cfg need (.stat v1 v2 (F.stat_var_decl_item_2_3 v7 v3 (F.ret_2 v0 v4)) v5) :=
  two (Applies.useFamily00 (Family00.red_stat_var_decl_item_2 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_stat_var_decl_item_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_string)
     :
    Open cfg need (.stat v1 v2 (F.stat_var_decl_item_3_2 v3 (F.out_void_1 v0)) (F.out_ter_2 v0 v3)) :=
  leaf (Applies.useFamily00 (Family00.red_stat_var_decl_item_3 v0 v1 v2 v3))
theorem red_stat_expr (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_expr) (v3 : E .t_out) (v4 : E (.reply .t_value))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4)) (d1 : Open cfg need (.stat v0 v1 (F.stat_expr_1_1 v4) v3)) :
    Open cfg need (.stat v0 v1 (F.stat_expr_1 v2) v3) :=
  two (Applies.useFamily00 (Family00.red_stat_expr v0 v1 v2 v3 v4)) d0 d1
theorem red_stat_expr_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value)
     :
    Open cfg need (.stat v0 v2 (F.stat_expr_1_1 (F.ret_2 v1 v3)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily00 (Family00.red_stat_expr_1 v0 v1 v2 v3))
theorem red_stat_if (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_expr) (v3 : E .t_stat) (v4 : E (.opt .t_stat)) (v5 : E (.reply .t_value)) (v6 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v2) v5)) (d1 : Open cfg need (.stat v0 v1 (F.stat_if_1_3 v5 v3 v4) v6)) :
    Open cfg need (.stat v0 v1 (F.stat_if_3 v2 v3 v4) v6) :=
  two (Applies.useFamily01 (Family01.red_stat_if v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_stat_if_1_true (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_stat) (v4 : E (.opt .t_stat)) (v5 : E .t_out)
    (d0 : Open cfg need (.stat v1 v2 v3 v5)) :
    Open cfg need (.stat v0 v2 (F.stat_if_1_3 (F.vret_2 v1 (F.true_0)) v3 v4) v5) :=
  one (Applies.useFamily01 (Family01.red_stat_if_1_true v0 v1 v2 v3 v4 v5)) d0
theorem red_stat_if_1_false (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_stat) (v4 : E .t_stat) (v5 : E .t_out)
    (d0 : Open cfg need (.stat v1 v2 v4 v5)) :
    Open cfg need (.stat v0 v2 (F.stat_if_1_3 (F.vret_2 v1 (F.false_0)) v3 (F.Some_1 v4)) v5) :=
  one (Applies.useFamily01 (Family01.red_stat_if_1_false v0 v1 v2 v3 v4 v5)) d0
theorem red_stat_if_1_false_implicit (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_stat)
     :
    Open cfg need (.stat v0 v2 (F.stat_if_1_3 (F.vret_2 v1 (F.false_0)) v3 (F.None_0)) (F.out_ter_2 v1 (F.resvalue_empty_0))) :=
  leaf (Applies.useFamily01 (Family01.red_stat_if_1_false_implicit v0 v1 v2 v3))
theorem red_stat_do_while (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_stat) (v4 : E .t_expr) (v5 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_do_while_1_4 v2 v3 v4 (F.resvalue_empty_0)) v5)) :
    Open cfg need (.stat v0 v1 (F.stat_do_while_3 v2 v3 v4) v5) :=
  one (Applies.useFamily01 (Family01.red_stat_do_while v0 v1 v2 v3 v4 v5)) d0
theorem red_stat_do_while_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_stat) (v4 : E .t_expr) (v5 : E .t_resvalue) (v6 : E .t_out) (v7 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 v3 v6)) (d1 : Open cfg need (.stat v0 v1 (F.stat_do_while_2_5 v2 v3 v4 v5 v6) v7)) :
    Open cfg need (.stat v0 v1 (F.stat_do_while_1_4 v2 v3 v4 v5) v7) :=
  two (Applies.useFamily01 (Family01.red_stat_do_while_1 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_stat_do_while_2 (v0 : E .t_resvalue) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E (.seq .t_label)) (v5 : E .t_stat) (v6 : E .t_expr) (v7 : E .t_resvalue) (v8 : E .t_res) (v9 : E .t_out)
    (h0 : (v0 = (choose ((F.res_value_1 v8) = (F.resvalue_empty_0)) v7 (F.res_value_1 v8)))) (d0 : Open cfg need (.stat v2 v3 (F.stat_do_while_3_5 v4 v5 v6 v0 v8) v9)) :
    Open cfg need (.stat v1 v3 (F.stat_do_while_2_5 v4 v5 v6 v7 (F.out_ter_2 v2 v8)) v9) :=
  one (Applies.useFamily01 (Family01.red_stat_do_while_2 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0)) d0
theorem red_stat_do_while_3_continue (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_stat) (v4 : E .t_expr) (v5 : E .t_resvalue) (v6 : E .t_res) (v7 : E .t_out)
    (h0 : (((F.res_type_1 v6) = (F.restype_continue_0)) ∧ (holds (F.res_label_in_2 v6 v2)))) (d0 : Open cfg need (.stat v0 v1 (F.stat_do_while_6_4 v2 v3 v4 v5) v7)) :
    Open cfg need (.stat v0 v1 (F.stat_do_while_3_5 v2 v3 v4 v5 v6) v7) :=
  one (Applies.useFamily01 (Family01.red_stat_do_while_3_continue v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_stat_do_while_3_not_continue (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_stat) (v4 : E .t_expr) (v5 : E .t_resvalue) (v6 : E .t_res) (v7 : E .t_out)
    (h0 : (¬ (((F.res_type_1 v6) = (F.restype_continue_0)) ∧ (holds (F.res_label_in_2 v6 v2))))) (d0 : Open cfg need (.stat v0 v1 (F.stat_do_while_4_5 v2 v3 v4 v5 v6) v7)) :
    Open cfg need (.stat v0 v1 (F.stat_do_while_3_5 v2 v3 v4 v5 v6) v7) :=
  one (Applies.useFamily01 (Family01.red_stat_do_while_3_not_continue v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_stat_do_while_4_break (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_stat) (v4 : E .t_expr) (v5 : E .t_resvalue) (v6 : E .t_res)
    (h0 : (((F.res_type_1 v6) = (F.restype_break_0)) ∧ (holds (F.res_label_in_2 v6 v2)))) :
    Open cfg need (.stat v0 v1 (F.stat_do_while_4_5 v2 v3 v4 v5 v6) (F.out_ter_2 v0 v5)) :=
  leaf (Applies.useFamily01 (Family01.red_stat_do_while_4_break v0 v1 v2 v3 v4 v5 v6 h0))
theorem red_stat_do_while_4_not_break (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_stat) (v4 : E .t_expr) (v5 : E .t_resvalue) (v6 : E .t_res) (v7 : E .t_out)
    (h0 : (¬ (((F.res_type_1 v6) = (F.restype_break_0)) ∧ (holds (F.res_label_in_2 v6 v2))))) (d0 : Open cfg need (.stat v0 v1 (F.stat_do_while_5_5 v2 v3 v4 v5 v6) v7)) :
    Open cfg need (.stat v0 v1 (F.stat_do_while_4_5 v2 v3 v4 v5 v6) v7) :=
  one (Applies.useFamily01 (Family01.red_stat_do_while_4_not_break v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_stat_do_while_5_abort (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_stat) (v4 : E .t_expr) (v5 : E .t_resvalue) (v6 : E .t_res)
    (h0 : ((F.res_type_1 v6) ≠ (F.restype_normal_0))) :
    Open cfg need (.stat v0 v1 (F.stat_do_while_5_5 v2 v3 v4 v5 v6) (F.out_ter_2 v0 v6)) :=
  leaf (Applies.useFamily01 (Family01.red_stat_do_while_5_abort v0 v1 v2 v3 v4 v5 v6 h0))
theorem red_stat_do_while_5_normal (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_stat) (v4 : E .t_expr) (v5 : E .t_resvalue) (v6 : E .t_res) (v7 : E .t_out)
    (h0 : ((F.res_type_1 v6) = (F.restype_normal_0))) (d0 : Open cfg need (.stat v0 v1 (F.stat_do_while_6_4 v2 v3 v4 v5) v7)) :
    Open cfg need (.stat v0 v1 (F.stat_do_while_5_5 v2 v3 v4 v5 v6) v7) :=
  one (Applies.useFamily01 (Family01.red_stat_do_while_5_normal v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_stat_do_while_6 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_stat) (v4 : E .t_expr) (v5 : E .t_resvalue) (v6 : E (.reply .t_value)) (v7 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v4) v6)) (d1 : Open cfg need (.stat v0 v1 (F.stat_do_while_7_5 v2 v3 v4 v5 v6) v7)) :
    Open cfg need (.stat v0 v1 (F.stat_do_while_6_4 v2 v3 v4 v5) v7) :=
  two (Applies.useFamily01 (Family01.red_stat_do_while_6 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_stat_do_while_7_false (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E (.seq .t_label)) (v4 : E .t_stat) (v5 : E .t_expr) (v6 : E .t_resvalue)
     :
    Open cfg need (.stat v0 v2 (F.stat_do_while_7_5 v3 v4 v5 v6 (F.vret_2 v1 (F.false_0))) (F.out_ter_2 v1 v6)) :=
  leaf (Applies.useFamily01 (Family01.red_stat_do_while_7_false v0 v1 v2 v3 v4 v5 v6))
theorem red_stat_do_while_7_true (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E (.seq .t_label)) (v4 : E .t_stat) (v5 : E .t_expr) (v6 : E .t_resvalue) (v7 : E .t_out)
    (d0 : Open cfg need (.stat v1 v2 (F.stat_do_while_1_4 v3 v4 v5 v6) v7)) :
    Open cfg need (.stat v0 v2 (F.stat_do_while_7_5 v3 v4 v5 v6 (F.vret_2 v1 (F.true_0))) v7) :=
  one (Applies.useFamily01 (Family01.red_stat_do_while_7_true v0 v1 v2 v3 v4 v5 v6 v7)) d0
theorem red_stat_while (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_expr) (v4 : E .t_stat) (v5 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_while_1_4 v2 v3 v4 (F.resvalue_empty_0)) v5)) :
    Open cfg need (.stat v0 v1 (F.stat_while_3 v2 v3 v4) v5) :=
  one (Applies.useFamily01 (Family01.red_stat_while v0 v1 v2 v3 v4 v5)) d0
theorem red_stat_while_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_expr) (v4 : E .t_stat) (v5 : E .t_resvalue) (v6 : E (.reply .t_value)) (v7 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v3) v6)) (d1 : Open cfg need (.stat v0 v1 (F.stat_while_2_5 v2 v3 v4 v5 v6) v7)) :
    Open cfg need (.stat v0 v1 (F.stat_while_1_4 v2 v3 v4 v5) v7) :=
  two (Applies.useFamily01 (Family01.red_stat_while_1 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_stat_while_2_false (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E (.seq .t_label)) (v4 : E .t_expr) (v5 : E .t_stat) (v6 : E .t_resvalue)
     :
    Open cfg need (.stat v0 v2 (F.stat_while_2_5 v3 v4 v5 v6 (F.vret_2 v1 (F.false_0))) (F.out_ter_2 v1 v6)) :=
  leaf (Applies.useFamily01 (Family01.red_stat_while_2_false v0 v1 v2 v3 v4 v5 v6))
theorem red_stat_while_2_true (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E (.seq .t_label)) (v4 : E .t_expr) (v5 : E .t_stat) (v6 : E .t_resvalue) (v7 : E .t_out) (v8 : E .t_out)
    (d0 : Open cfg need (.stat v1 v2 v5 v7)) (d1 : Open cfg need (.stat v1 v2 (F.stat_while_3_5 v3 v4 v5 v6 v7) v8)) :
    Open cfg need (.stat v0 v2 (F.stat_while_2_5 v3 v4 v5 v6 (F.vret_2 v1 (F.true_0))) v8) :=
  two (Applies.useFamily01 (Family01.red_stat_while_2_true v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_stat_while_3 (v0 : E .t_resvalue) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E (.seq .t_label)) (v5 : E .t_expr) (v6 : E .t_stat) (v7 : E .t_resvalue) (v8 : E .t_res) (v9 : E .t_out)
    (h0 : (v7 = (choose ((F.res_value_1 v8) ≠ (F.resvalue_empty_0)) (F.res_value_1 v8) v0))) (d0 : Open cfg need (.stat v2 v3 (F.stat_while_4_5 v4 v5 v6 v7 v8) v9)) :
    Open cfg need (.stat v1 v3 (F.stat_while_3_5 v4 v5 v6 v0 (F.out_ter_2 v2 v8)) v9) :=
  one (Applies.useFamily01 (Family01.red_stat_while_3 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0)) d0
theorem red_stat_while_4_continue (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_expr) (v4 : E .t_stat) (v5 : E .t_resvalue) (v6 : E .t_res) (v7 : E .t_out)
    (h0 : (((F.res_type_1 v6) = (F.restype_continue_0)) ∧ (holds (F.res_label_in_2 v6 v2)))) (d0 : Open cfg need (.stat v0 v1 (F.stat_while_1_4 v2 v3 v4 v5) v7)) :
    Open cfg need (.stat v0 v1 (F.stat_while_4_5 v2 v3 v4 v5 v6) v7) :=
  one (Applies.useFamily01 (Family01.red_stat_while_4_continue v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_stat_while_4_not_continue (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_expr) (v4 : E .t_stat) (v5 : E .t_resvalue) (v6 : E .t_res) (v7 : E .t_out)
    (h0 : (¬ (((F.res_type_1 v6) = (F.restype_continue_0)) ∧ (holds (F.res_label_in_2 v6 v2))))) (d0 : Open cfg need (.stat v0 v1 (F.stat_while_5_5 v2 v3 v4 v5 v6) v7)) :
    Open cfg need (.stat v0 v1 (F.stat_while_4_5 v2 v3 v4 v5 v6) v7) :=
  one (Applies.useFamily01 (Family01.red_stat_while_4_not_continue v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_stat_while_5_break (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_expr) (v4 : E .t_stat) (v5 : E .t_resvalue) (v6 : E .t_res)
    (h0 : (((F.res_type_1 v6) = (F.restype_break_0)) ∧ (holds (F.res_label_in_2 v6 v2)))) :
    Open cfg need (.stat v0 v1 (F.stat_while_5_5 v2 v3 v4 v5 v6) (F.out_ter_2 v0 v5)) :=
  leaf (Applies.useFamily01 (Family01.red_stat_while_5_break v0 v1 v2 v3 v4 v5 v6 h0))
theorem red_stat_while_5_not_break (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_expr) (v4 : E .t_stat) (v5 : E .t_resvalue) (v6 : E .t_res) (v7 : E .t_out)
    (h0 : (¬ (((F.res_type_1 v6) = (F.restype_break_0)) ∧ (holds (F.res_label_in_2 v6 v2))))) (d0 : Open cfg need (.stat v0 v1 (F.stat_while_6_5 v2 v3 v4 v5 v6) v7)) :
    Open cfg need (.stat v0 v1 (F.stat_while_5_5 v2 v3 v4 v5 v6) v7) :=
  one (Applies.useFamily02 (Family02.red_stat_while_5_not_break v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_stat_while_6_abort (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_expr) (v4 : E .t_stat) (v5 : E .t_resvalue) (v6 : E .t_res)
    (h0 : ((F.res_type_1 v6) ≠ (F.restype_normal_0))) :
    Open cfg need (.stat v0 v1 (F.stat_while_6_5 v2 v3 v4 v5 v6) (F.out_ter_2 v0 v6)) :=
  leaf (Applies.useFamily02 (Family02.red_stat_while_6_abort v0 v1 v2 v3 v4 v5 v6 h0))
theorem red_stat_while_6_normal (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_expr) (v4 : E .t_stat) (v5 : E .t_resvalue) (v6 : E .t_res) (v7 : E .t_out)
    (h0 : ((F.res_type_1 v6) = (F.restype_normal_0))) (d0 : Open cfg need (.stat v0 v1 (F.stat_while_1_4 v2 v3 v4 v5) v7)) :
    Open cfg need (.stat v0 v1 (F.stat_while_6_5 v2 v3 v4 v5 v6) v7) :=
  one (Applies.useFamily02 (Family02.red_stat_while_6_normal v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_stat_for_none (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E (.opt .t_expr)) (v4 : E (.opt .t_expr)) (v5 : E .t_stat) (v6 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_for_2_5 v2 (F.resvalue_empty_0) v3 v4 v5) v6)) :
    Open cfg need (.stat v0 v1 (F.stat_for_5 v2 (F.None_0) v3 v4 v5) v6) :=
  one (Applies.useFamily02 (Family02.red_stat_for_none v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_stat_for_some (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_expr) (v4 : E (.opt .t_expr)) (v5 : E (.opt .t_expr)) (v6 : E .t_stat) (v7 : E .t_out) (v8 : E (.reply .t_value))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1 v3) v8)) (d1 : Open cfg need (.stat v0 v1 (F.stat_for_1_5 v2 v8 v4 v5 v6) v7)) :
    Open cfg need (.stat v0 v1 (F.stat_for_5 v2 (F.Some_1 v3) v4 v5 v6) v7) :=
  two (Applies.useFamily02 (Family02.red_stat_for_some v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_stat_for_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E (.seq .t_label)) (v4 : E .t_value) (v5 : E (.opt .t_expr)) (v6 : E (.opt .t_expr)) (v7 : E .t_stat) (v8 : E .t_out)
    (d0 : Open cfg need (.stat v1 v2 (F.stat_for_2_5 v3 (F.resvalue_empty_0) v5 v6 v7) v8)) :
    Open cfg need (.stat v0 v2 (F.stat_for_1_5 v3 (F.ret_2 v1 v4) v5 v6 v7) v8) :=
  one (Applies.useFamily02 (Family02.red_stat_for_1 v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0
theorem red_stat_for_2_none (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_resvalue) (v4 : E (.opt .t_expr)) (v5 : E .t_stat) (v6 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_for_4_5 v2 v3 (F.None_0) v4 v5) v6)) :
    Open cfg need (.stat v0 v1 (F.stat_for_2_5 v2 v3 (F.None_0) v4 v5) v6) :=
  one (Applies.useFamily02 (Family02.red_stat_for_2_none v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_stat_for_2_some (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_resvalue) (v4 : E .t_expr) (v5 : E (.opt .t_expr)) (v6 : E .t_stat) (v7 : E .t_out) (v8 : E (.reply .t_value))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v4) v8)) (d1 : Open cfg need (.stat v0 v1 (F.stat_for_3_6 v2 v3 v4 v8 v5 v6) v7)) :
    Open cfg need (.stat v0 v1 (F.stat_for_2_5 v2 v3 (F.Some_1 v4) v5 v6) v7) :=
  two (Applies.useFamily02 (Family02.red_stat_for_2_some v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_stat_for_3_false (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E (.seq .t_label)) (v4 : E .t_resvalue) (v5 : E .t_expr) (v6 : E (.opt .t_expr)) (v7 : E .t_stat)
     :
    Open cfg need (.stat v0 v2 (F.stat_for_3_6 v3 v4 v5 (F.vret_2 v1 (F.false_0)) v6 v7) (F.out_ter_2 v1 v4)) :=
  leaf (Applies.useFamily02 (Family02.red_stat_for_3_false v0 v1 v2 v3 v4 v5 v6 v7))
theorem red_stat_for_3_not_false (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E (.seq .t_label)) (v4 : E .t_resvalue) (v5 : E .t_expr) (v6 : E .t_value) (v7 : E (.opt .t_expr)) (v8 : E .t_stat) (v9 : E .t_out)
    (h0 : (v6 ≠ (F.false_0))) (d0 : Open cfg need (.stat v1 v2 (F.stat_for_4_5 v3 v4 (F.Some_1 v5) v7 v8) v9)) :
    Open cfg need (.stat v0 v2 (F.stat_for_3_6 v3 v4 v5 (F.vret_2 v1 v6) v7 v8) v9) :=
  one (Applies.useFamily02 (Family02.red_stat_for_3_not_false v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0)) d0
theorem red_stat_for_4 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_resvalue) (v4 : E (.opt .t_expr)) (v5 : E (.opt .t_expr)) (v6 : E .t_stat) (v7 : E .t_out) (v8 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 v6 v8)) (d1 : Open cfg need (.stat v0 v1 (F.stat_for_5_6 v2 v3 v4 v8 v5 v6) v7)) :
    Open cfg need (.stat v0 v1 (F.stat_for_4_5 v2 v3 v4 v5 v6) v7) :=
  two (Applies.useFamily02 (Family02.red_stat_for_4 v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_stat_for_5 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E (.seq .t_label)) (v4 : E .t_resvalue) (v5 : E .t_resvalue) (v6 : E .t_res) (v7 : E (.opt .t_expr)) (v8 : E (.opt .t_expr)) (v9 : E .t_stat) (v10 : E .t_out)
    (h0 : (v5 = (choose ((F.res_value_1 v6) ≠ (F.resvalue_empty_0)) (F.res_value_1 v6) v4))) (d0 : Open cfg need (.stat v1 v2 (F.stat_for_6_6 v3 v5 v7 v8 v9 v6) v10)) :
    Open cfg need (.stat v0 v2 (F.stat_for_5_6 v3 v4 v7 (F.out_ter_2 v1 v6) v8 v9) v10) :=
  one (Applies.useFamily02 (Family02.red_stat_for_5 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 h0)) d0
theorem red_stat_for_6_break (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_resvalue) (v4 : E .t_res) (v5 : E (.opt .t_expr)) (v6 : E (.opt .t_expr)) (v7 : E .t_stat)
    (h0 : (((F.res_type_1 v4) = (F.restype_break_0)) ∧ (holds (F.res_label_in_2 v4 v2)))) :
    Open cfg need (.stat v0 v1 (F.stat_for_6_6 v2 v3 v5 v6 v7 v4) (F.out_ter_2 v0 v3)) :=
  leaf (Applies.useFamily02 (Family02.red_stat_for_6_break v0 v1 v2 v3 v4 v5 v6 v7 h0))
theorem red_stat_for_6_not_break (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_resvalue) (v4 : E .t_res) (v5 : E (.opt .t_expr)) (v6 : E (.opt .t_expr)) (v7 : E .t_stat) (v8 : E .t_out)
    (h0 : (((F.res_type_1 v4) ≠ (F.restype_break_0)) ∨ (¬ (holds (F.res_label_in_2 v4 v2))))) (d0 : Open cfg need (.stat v0 v1 (F.stat_for_7_6 v2 v3 v5 v6 v7 v4) v8)) :
    Open cfg need (.stat v0 v1 (F.stat_for_6_6 v2 v3 v5 v6 v7 v4) v8) :=
  one (Applies.useFamily02 (Family02.red_stat_for_6_not_break v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0
theorem red_stat_for_7_abort (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_resvalue) (v4 : E .t_res) (v5 : E (.opt .t_expr)) (v6 : E (.opt .t_expr)) (v7 : E .t_stat)
    (h0 : ((F.res_type_1 v4) ≠ (F.restype_normal_0))) (h1 : (((F.res_type_1 v4) ≠ (F.restype_continue_0)) ∨ (¬ (holds (F.res_label_in_2 v4 v2))))) :
    Open cfg need (.stat v0 v1 (F.stat_for_7_6 v2 v3 v5 v6 v7 v4) (F.out_ter_2 v0 v4)) :=
  leaf (Applies.useFamily02 (Family02.red_stat_for_7_abort v0 v1 v2 v3 v4 v5 v6 v7 h0 h1))
theorem red_stat_for_7_continue (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_resvalue) (v4 : E .t_res) (v5 : E (.opt .t_expr)) (v6 : E (.opt .t_expr)) (v7 : E .t_stat) (v8 : E .t_out)
    (h0 : (((F.res_type_1 v4) = (F.restype_normal_0)) ∨ (((F.res_type_1 v4) = (F.restype_continue_0)) ∧ (holds (F.res_label_in_2 v4 v2))))) (d0 : Open cfg need (.stat v0 v1 (F.stat_for_8_5 v2 v3 v5 v6 v7) v8)) :
    Open cfg need (.stat v0 v1 (F.stat_for_7_6 v2 v3 v5 v6 v7 v4) v8) :=
  one (Applies.useFamily02 (Family02.red_stat_for_7_continue v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0
theorem red_stat_for_8_none (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_resvalue) (v4 : E (.opt .t_expr)) (v5 : E .t_stat) (v6 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_for_2_5 v2 v3 v4 (F.None_0) v5) v6)) :
    Open cfg need (.stat v0 v1 (F.stat_for_8_5 v2 v3 v4 (F.None_0) v5) v6) :=
  one (Applies.useFamily02 (Family02.red_stat_for_8_none v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_stat_for_8_some (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E .t_resvalue) (v4 : E (.opt .t_expr)) (v5 : E .t_expr) (v6 : E .t_stat) (v7 : E .t_out) (v8 : E (.reply .t_value))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1 v5) v8)) (d1 : Open cfg need (.stat v0 v1 (F.stat_for_9_6 v2 v3 v4 v5 v8 v6) v7)) :
    Open cfg need (.stat v0 v1 (F.stat_for_8_5 v2 v3 v4 (F.Some_1 v5) v6) v7) :=
  two (Applies.useFamily02 (Family02.red_stat_for_8_some v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_stat_for_9 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E (.seq .t_label)) (v4 : E .t_resvalue) (v5 : E .t_value) (v6 : E (.opt .t_expr)) (v7 : E .t_expr) (v8 : E .t_stat) (v9 : E .t_out)
    (d0 : Open cfg need (.stat v1 v2 (F.stat_for_2_5 v3 v4 v6 (F.Some_1 v7) v8) v9)) :
    Open cfg need (.stat v0 v2 (F.stat_for_9_6 v3 v4 v6 v7 (F.vret_2 v1 v5) v8) v9) :=
  one (Applies.useFamily02 (Family02.red_stat_for_9 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0
theorem red_stat_for_var (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_label)) (v3 : E (.seq (.pair .t_string (.opt .t_expr)))) (v4 : E (.opt .t_expr)) (v5 : E (.opt .t_expr)) (v6 : E .t_stat) (v7 : E .t_out) (v8 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_var_decl_1 v3) v8)) (d1 : Open cfg need (.stat v0 v1 (F.stat_for_var_1_5 v8 v2 v4 v5 v6) v7)) :
    Open cfg need (.stat v0 v1 (F.stat_for_var_5 v2 v3 v4 v5 v6) v7) :=
  two (Applies.useFamily02 (Family02.red_stat_for_var v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_stat_for_var_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_res) (v4 : E (.seq .t_label)) (v5 : E (.opt .t_expr)) (v6 : E (.opt .t_expr)) (v7 : E .t_stat) (v8 : E .t_out)
    (h0 : (normalCompletion v3)) (d0 : Open cfg need (.stat v1 v2 (F.stat_for_2_5 v4 (F.resvalue_empty_0) v5 v6 v7) v8)) :
    Open cfg need (.stat v0 v2 (F.stat_for_var_1_5 (F.out_ter_2 v1 v3) v4 v5 v6 v7) v8) :=
  one (Applies.useFamily02 (Family02.red_stat_for_var_1 v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0
theorem red_stat_continue (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_label)
     :
    Open cfg need (.stat v0 v1 (F.stat_continue_1 v2) (F.out_ter_2 v0 (F.res_continue_1 v2))) :=
  leaf (Applies.useFamily02 (Family02.red_stat_continue v0 v1 v2))
theorem red_stat_break (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_label)
     :
    Open cfg need (.stat v0 v1 (F.stat_break_1 v2) (F.out_ter_2 v0 (F.res_break_1 v2))) :=
  leaf (Applies.useFamily02 (Family02.red_stat_break v0 v1 v2))
theorem red_stat_return_none (v0 : E .t_state) (v1 : E .t_execution_ctx)
     :
    Open cfg need (.stat v0 v1 (F.stat_return_1 (F.None_0)) (F.out_ter_2 v0 (F.res_return_1 (F.undef_0)))) :=
  leaf (Applies.useFamily02 (Family02.red_stat_return_none v0 v1))
theorem red_stat_return_some (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_expr) (v3 : E .t_out) (v4 : E (.reply .t_value))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4)) (d1 : Open cfg need (.stat v0 v1 (F.stat_return_1_1 v4) v3)) :
    Open cfg need (.stat v0 v1 (F.stat_return_1 (F.Some_1 v2)) v3) :=
  two (Applies.useFamily03 (Family03.red_stat_return_some v0 v1 v2 v3 v4)) d0 d1
theorem red_stat_return_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value)
     :
    Open cfg need (.stat v0 v2 (F.stat_return_1_1 (F.ret_2 v1 v3)) (F.out_ter_2 v1 (F.res_return_1 v3))) :=
  leaf (Applies.useFamily03 (Family03.red_stat_return_1 v0 v1 v2 v3))
theorem red_stat_with (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_expr) (v3 : E .t_stat) (v4 : E (.reply .t_value)) (v5 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_object_0) v2) v4)) (d1 : Open cfg need (.stat v0 v1 (F.stat_with_1_2 v3 v4) v5)) :
    Open cfg need (.stat v0 v1 (F.stat_with_2 v2 v3) v5) :=
  two (Applies.useFamily03 (Family03.red_stat_with v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_stat_with_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_stat) (v5 : E .t_object_loc) (v6 : E .t_out) (v7 : E (.seq .t_env_loc)) (v8 : E (.seq .t_env_loc)) (v9 : E .t_execution_ctx)
    (h0 : (v7 = (F.execution_ctx_lexical_env_1 v3))) (h1 : ((F.sym42 v8 v2) = (F.lexical_env_alloc_object_4 v1 v7 v5 (F.provide_this_true_0)))) (h2 : (v9 = (F.execution_ctx_with_lex_2 v3 v8))) (d0 : Open cfg need (.stat v2 v9 v4 v6)) :
    Open cfg need (.stat v0 v3 (F.stat_with_1_2 v4 (F.vret_2 v1 v5)) v6) :=
  one (Applies.useFamily03 (Family03.red_stat_with_1 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0 h1 h2)) d0
theorem red_stat_switch (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_expr) (v3 : E .t_out) (v4 : E .t_switchbody) (v5 : E (.seq .t_label)) (v6 : E (.reply .t_value))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1 v2) v6)) (d1 : Open cfg need (.stat v0 v1 (F.stat_switch_1_3 v6 v5 v4) v3)) :
    Open cfg need (.stat v0 v1 (F.stat_switch_3 v5 v2 v4) v3) :=
  two (Applies.useFamily03 (Family03.red_stat_switch v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_stat_switch_1_nodefault (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_out) (v5 : E .t_out) (v6 : E (.seq .t_switchclause)) (v7 : E (.seq .t_label))
    (d0 : Open cfg need (.stat v0 v2 (F.stat_switch_nodefault_1_3 v3 (F.resvalue_empty_0) v6) v5)) (d1 : Open cfg need (.stat v0 v2 (F.stat_switch_2_2 v5 v7) v4)) :
    Open cfg need (.stat v1 v2 (F.stat_switch_1_3 (F.ret_2 v0 v3) v7 (F.switchbody_nodefault_1 v6)) v4) :=
  two (Applies.useFamily03 (Family03.red_stat_switch_1_nodefault v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_stat_switch_1_default (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_out) (v4 : E .t_out) (v5 : E .t_value) (v6 : E (.seq .t_switchclause)) (v7 : E (.seq .t_switchclause)) (v8 : E (.seq .t_stat)) (v9 : E (.seq .t_label))
    (d0 : Open cfg need (.stat v0 v2 (F.stat_switch_default_A_1_6 (F.false_0) v5 (F.resvalue_empty_0) v6 v8 v7) v4)) (d1 : Open cfg need (.stat v0 v2 (F.stat_switch_2_2 v4 v9) v3)) :
    Open cfg need (.stat v1 v2 (F.stat_switch_1_3 (F.ret_2 v0 v5) v9 (F.switchbody_withdefault_3 v6 v8 v7)) v3) :=
  two (Applies.useFamily03 (Family03.red_stat_switch_1_default v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0 d1
theorem red_stat_switch_2_break (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_res) (v4 : E .t_resvalue) (v5 : E .t_label) (v6 : E (.seq .t_label))
    (h0 : (v3 = (F.res_intro_3 (F.restype_break_0) v4 v5))) (h1 : (holds (F.res_label_in_2 v3 v6))) :
    Open cfg need (.stat v1 v2 (F.stat_switch_2_2 (F.out_ter_2 v0 v3) v6) (F.out_ter_2 v0 (F.res_normal_1 v4))) :=
  leaf (Applies.useFamily03 (Family03.red_stat_switch_2_break v0 v1 v2 v3 v4 v5 v6 h0 h1))
theorem red_stat_switch_2_normal (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue) (v4 : E (.seq .t_label))
     :
    Open cfg need (.stat v0 v2 (F.stat_switch_2_2 (F.out_ter_2 v1 v3) v4) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily03 (Family03.red_stat_switch_2_normal v0 v1 v2 v3 v4))
theorem red_stat_switch_nodefault_1_nil (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_resvalue) (v4 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_switch_nodefault_5_2 v3 (F.nil_0)) v4)) :
    Open cfg need (.stat v0 v1 (F.stat_switch_nodefault_1_3 v2 v3 (F.nil_0)) v4) :=
  one (Applies.useFamily03 (Family03.red_stat_switch_nodefault_1_nil v0 v1 v2 v3 v4)) d0
theorem red_stat_switch_nodefault_1_cons (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_expr) (v3 : E .t_value) (v4 : E .t_resvalue) (v5 : E (.seq .t_stat)) (v6 : E (.seq .t_switchclause)) (v7 : E .t_out) (v8 : E (.reply .t_value))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1 v2) v8)) (d1 : Open cfg need (.stat v0 v1 (F.stat_switch_nodefault_2_5 v8 v3 v4 v5 v6) v7)) :
    Open cfg need (.stat v0 v1 (F.stat_switch_nodefault_1_3 v3 v4 (F.sym47 (F.switchclause_intro_2 v2 v5) v6)) v7) :=
  two (Applies.useFamily03 (Family03.red_stat_switch_nodefault_1_cons v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_stat_switch_nodefault_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_bool) (v4 : E .t_value) (v5 : E .t_value) (v6 : E .t_resvalue) (v7 : E (.seq .t_stat)) (v8 : E (.seq .t_switchclause)) (v9 : E .t_out)
    (h0 : (v3 = (F.strict_equality_test_2 v5 v4))) (d0 : Open cfg need (.stat v1 v2 (F.stat_switch_nodefault_3_5 v3 v4 v6 v7 v8) v9)) :
    Open cfg need (.stat v0 v2 (F.stat_switch_nodefault_2_5 (F.ret_2 v1 v5) v4 v6 v7 v8) v9) :=
  one (Applies.useFamily03 (Family03.red_stat_switch_nodefault_2 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0)) d0
theorem red_stat_switch_nodefault_3_false (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_resvalue) (v4 : E (.seq .t_switchclause)) (v5 : E (.seq .t_stat)) (v6 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_switch_nodefault_1_3 v2 v3 v4) v6)) :
    Open cfg need (.stat v0 v1 (F.stat_switch_nodefault_3_5 (F.false_0) v2 v3 v5 v4) v6) :=
  one (Applies.useFamily03 (Family03.red_stat_switch_nodefault_3_false v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_stat_switch_nodefault_3_true (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_stat)) (v3 : E .t_out) (v4 : E .t_out) (v5 : E (.seq .t_switchclause)) (v6 : E .t_value) (v7 : E .t_resvalue)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_block_1 v2) v4)) (d1 : Open cfg need (.stat v0 v1 (F.stat_switch_nodefault_4_2 v4 v5) v3)) :
    Open cfg need (.stat v0 v1 (F.stat_switch_nodefault_3_5 (F.true_0) v6 v7 v2 v5) v3) :=
  two (Applies.useFamily03 (Family03.red_stat_switch_nodefault_3_true v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_stat_switch_nodefault_4 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue) (v4 : E (.seq .t_switchclause)) (v5 : E .t_out)
    (d0 : Open cfg need (.stat v1 v2 (F.stat_switch_nodefault_5_2 v3 v4) v5)) :
    Open cfg need (.stat v0 v2 (F.stat_switch_nodefault_4_2 (F.out_ter_2 v1 v3) v4) v5) :=
  one (Applies.useFamily03 (Family03.red_stat_switch_nodefault_4 v0 v1 v2 v3 v4 v5)) d0
theorem red_stat_switch_nodefault_5_nil (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_resvalue)
     :
    Open cfg need (.stat v0 v1 (F.stat_switch_nodefault_5_2 v2 (F.nil_0)) (F.out_ter_2 v0 v2)) :=
  leaf (Applies.useFamily03 (Family03.red_stat_switch_nodefault_5_nil v0 v1 v2))
theorem red_stat_switch_nodefault_5_cons (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_stat)) (v3 : E .t_out) (v4 : E .t_out) (v5 : E (.seq .t_switchclause)) (v6 : E .t_resvalue) (v7 : E .t_expr)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_block_1 v2) v4)) (d1 : Open cfg need (.stat v0 v1 (F.stat_switch_nodefault_6_3 v6 v4 v5) v3)) :
    Open cfg need (.stat v0 v1 (F.stat_switch_nodefault_5_2 v6 (F.sym47 (F.switchclause_intro_2 v7 v2) v5)) v3) :=
  two (Applies.useFamily03 (Family03.red_stat_switch_nodefault_5_cons v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_stat_switch_nodefault_6_normal (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_res) (v4 : E .t_resvalue) (v5 : E .t_resvalue) (v6 : E (.seq .t_switchclause)) (v7 : E .t_out)
    (h0 : ((F.res_type_1 v3) = (F.restype_normal_0))) (h1 : (v5 = (choose ((F.res_value_1 v3) ≠ (F.resvalue_empty_0)) (F.res_value_1 v3) v4))) (d0 : Open cfg need (.stat v1 v2 (F.stat_switch_nodefault_5_2 v5 v6) v7)) :
    Open cfg need (.stat v0 v2 (F.stat_switch_nodefault_6_3 v4 (F.out_ter_2 v1 v3) v6) v7) :=
  one (Applies.useFamily03 (Family03.red_stat_switch_nodefault_6_normal v0 v1 v2 v3 v4 v5 v6 v7 h0 h1)) d0
theorem red_stat_switch_nodefault_6_abrupt (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_res) (v4 : E .t_res) (v5 : E (.seq .t_switchclause)) (v6 : E .t_resvalue)
    (h0 : (holds (F.abrupt_res_1 v3))) (h1 : ((F.res_type_1 v3) ≠ (F.restype_throw_0))) (h2 : (v4 = (F.res_overwrite_value_if_empty_2 v6 v3))) :
    Open cfg need (.stat v1 v2 (F.stat_switch_nodefault_6_3 v6 (F.out_ter_2 v0 v3) v5) (F.out_ter_2 v0 v4)) :=
  leaf (Applies.useFamily03 (Family03.red_stat_switch_nodefault_6_abrupt v0 v1 v2 v3 v4 v5 v6 h0 h1 h2))
theorem red_stat_switch_default_A_1_nil_true (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_resvalue) (v4 : E (.seq .t_stat)) (v5 : E (.seq .t_switchclause)) (v6 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_switch_default_5_4 v2 v3 v4 v5) v6)) :
    Open cfg need (.stat v0 v1 (F.stat_switch_default_A_1_6 (F.true_0) v2 v3 (F.nil_0) v4 v5) v6) :=
  one (Applies.useFamily03 (Family03.red_stat_switch_default_A_1_nil_true v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_stat_switch_default_A_1_nil_false (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_resvalue) (v4 : E (.seq .t_stat)) (v5 : E (.seq .t_switchclause)) (v6 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_switch_default_B_1_4 v2 v3 v4 v5) v6)) :
    Open cfg need (.stat v0 v1 (F.stat_switch_default_A_1_6 (F.false_0) v2 v3 (F.nil_0) v4 v5) v6) :=
  one (Applies.useFamily03 (Family03.red_stat_switch_default_A_1_nil_false v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_stat_switch_default_A_1_cons_true (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_expr) (v3 : E .t_out) (v4 : E .t_value) (v5 : E .t_resvalue) (v6 : E (.seq .t_stat)) (v7 : E (.seq .t_stat)) (v8 : E (.seq .t_switchclause)) (v9 : E (.seq .t_switchclause))
    (d0 : Open cfg need (.stat v0 v1 (F.stat_switch_default_A_4_6 v5 v4 v6 v8 v7 v9) v3)) :
    Open cfg need (.stat v0 v1 (F.stat_switch_default_A_1_6 (F.true_0) v4 v5 (F.sym47 (F.switchclause_intro_2 v2 v6) v8) v7 v9) v3) :=
  one (Applies.useFamily03 (Family03.red_stat_switch_default_A_1_cons_true v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0
theorem red_stat_switch_default_A_1_cons_false (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_expr) (v3 : E .t_value) (v4 : E .t_resvalue) (v5 : E (.seq .t_stat)) (v6 : E (.seq .t_stat)) (v7 : E (.seq .t_switchclause)) (v8 : E (.seq .t_switchclause)) (v9 : E (.reply .t_value)) (v10 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1 v2) v9)) (d1 : Open cfg need (.stat v0 v1 (F.stat_switch_default_A_2_7 v9 v3 v4 v5 v7 v6 v8) v10)) :
    Open cfg need (.stat v0 v1 (F.stat_switch_default_A_1_6 (F.false_0) v3 v4 (F.sym47 (F.switchclause_intro_2 v2 v5) v7) v6 v8) v10) :=
  two (Applies.useFamily03 (Family03.red_stat_switch_default_A_1_cons_false v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10)) d0 d1
theorem red_stat_switch_default_A_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_bool) (v4 : E .t_value) (v5 : E .t_value) (v6 : E .t_resvalue) (v7 : E (.seq .t_stat)) (v8 : E (.seq .t_switchclause)) (v9 : E (.seq .t_stat)) (v10 : E (.seq .t_switchclause)) (v11 : E .t_out)
    (h0 : (v3 = (F.strict_equality_test_2 v5 v4))) (d0 : Open cfg need (.stat v1 v2 (F.stat_switch_default_A_3_7 v3 v4 v6 v7 v8 v9 v10) v11)) :
    Open cfg need (.stat v0 v2 (F.stat_switch_default_A_2_7 (F.ret_2 v1 v5) v4 v6 v7 v8 v9 v10) v11) :=
  one (Applies.useFamily03 (Family03.red_stat_switch_default_A_2 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 h0)) d0
theorem red_stat_switch_default_A_3_false (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_resvalue) (v4 : E (.seq .t_switchclause)) (v5 : E (.seq .t_stat)) (v6 : E (.seq .t_stat)) (v7 : E (.seq .t_switchclause)) (v8 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_switch_default_A_1_6 (F.false_0) v2 v3 v4 v6 v7) v8)) :
    Open cfg need (.stat v0 v1 (F.stat_switch_default_A_3_7 (F.false_0) v2 v3 v5 v4 v6 v7) v8) :=
  one (Applies.useFamily04 (Family04.red_stat_switch_default_A_3_false v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0
theorem red_stat_switch_default_A_3_true (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_resvalue) (v4 : E (.seq .t_switchclause)) (v5 : E (.seq .t_stat)) (v6 : E (.seq .t_stat)) (v7 : E (.seq .t_switchclause)) (v8 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_switch_default_A_4_6 v3 v2 v5 v4 v6 v7) v8)) :
    Open cfg need (.stat v0 v1 (F.stat_switch_default_A_3_7 (F.true_0) v2 v3 v5 v4 v6 v7) v8) :=
  one (Applies.useFamily04 (Family04.red_stat_switch_default_A_3_true v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0
theorem red_stat_switch_default_A_4 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_out) (v3 : E .t_resvalue) (v4 : E (.seq .t_stat)) (v5 : E (.seq .t_switchclause)) (v6 : E (.seq .t_stat)) (v7 : E (.seq .t_switchclause)) (v8 : E .t_out) (v9 : E .t_value)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_block_1 v4) v2)) (d1 : Open cfg need (.stat v0 v1 (F.stat_switch_default_A_5_6 v3 v2 v9 v5 v6 v7) v8)) :
    Open cfg need (.stat v0 v1 (F.stat_switch_default_A_4_6 v3 v9 v4 v5 v6 v7) v8) :=
  two (Applies.useFamily04 (Family04.red_stat_switch_default_A_4 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0 d1
theorem red_stat_switch_default_A_5 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_resvalue) (v5 : E .t_resvalue) (v6 : E .t_resvalue) (v7 : E (.seq .t_switchclause)) (v8 : E (.seq .t_switchclause)) (v9 : E (.seq .t_stat)) (v10 : E .t_out)
    (h0 : (v6 = (choose (v5 ≠ (F.resvalue_empty_0)) v5 v4))) (d0 : Open cfg need (.stat v0 v2 (F.stat_switch_default_A_1_6 (F.true_0) v3 v6 v7 v9 v8) v10)) :
    Open cfg need (.stat v1 v2 (F.stat_switch_default_A_5_6 v4 (F.out_ter_2 v0 v5) v3 v7 v9 v8) v10) :=
  one (Applies.useFamily04 (Family04.red_stat_switch_default_A_5 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 h0)) d0
theorem red_stat_switch_default_A_5_abrupt (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_resvalue) (v5 : E .t_res) (v6 : E (.seq .t_switchclause)) (v7 : E (.seq .t_switchclause)) (v8 : E (.seq .t_stat))
    (h0 : (holds (F.abrupt_res_1 v5))) (h1 : ((F.res_type_1 v5) ≠ (F.restype_throw_0))) :
    Open cfg need (.stat v1 v2 (F.stat_switch_default_A_5_6 v4 (F.out_ter_2 v0 v5) v3 v6 v8 v7) (F.out_ter_2 v0 (F.res_overwrite_value_if_empty_2 v4 v5))) :=
  leaf (Applies.useFamily04 (Family04.red_stat_switch_default_A_5_abrupt v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1))
theorem red_stat_switch_default_B_1_nil (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_resvalue) (v4 : E (.seq .t_stat)) (v5 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_switch_default_5_4 v2 v3 v4 (F.nil_0)) v5)) :
    Open cfg need (.stat v0 v1 (F.stat_switch_default_B_1_4 v2 v3 v4 (F.nil_0)) v5) :=
  one (Applies.useFamily04 (Family04.red_stat_switch_default_B_1_nil v0 v1 v2 v3 v4 v5)) d0
theorem red_stat_switch_default_B_1_cons (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_expr) (v3 : E .t_out) (v4 : E .t_value) (v5 : E .t_resvalue) (v6 : E (.seq .t_stat)) (v7 : E (.seq .t_stat)) (v8 : E (.seq .t_switchclause)) (v9 : E (.reply .t_value))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1 v2) v9)) (d1 : Open cfg need (.stat v0 v1 (F.stat_switch_default_B_2_6 v9 v4 v5 v6 v7 v8) v3)) :
    Open cfg need (.stat v0 v1 (F.stat_switch_default_B_1_4 v4 v5 v7 (F.sym47 (F.switchclause_intro_2 v2 v6) v8)) v3) :=
  two (Applies.useFamily04 (Family04.red_stat_switch_default_B_1_cons v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0 d1
theorem red_stat_switch_default_B_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_bool) (v4 : E .t_value) (v5 : E .t_value) (v6 : E .t_resvalue) (v7 : E (.seq .t_stat)) (v8 : E (.seq .t_switchclause)) (v9 : E (.seq .t_stat)) (v10 : E .t_out)
    (h0 : (v3 = (F.strict_equality_test_2 v5 v4))) (d0 : Open cfg need (.stat v0 v2 (F.stat_switch_default_B_3_6 v3 v4 v6 v7 v9 v8) v10)) :
    Open cfg need (.stat v1 v2 (F.stat_switch_default_B_2_6 (F.ret_2 v0 v5) v4 v6 v7 v9 v8) v10) :=
  one (Applies.useFamily04 (Family04.red_stat_switch_default_B_2 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 h0)) d0
theorem red_stat_switch_default_B_3_false (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_resvalue) (v4 : E (.seq .t_switchclause)) (v5 : E (.seq .t_stat)) (v6 : E (.seq .t_stat)) (v7 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_switch_default_B_1_4 v2 v3 v6 v4) v7)) :
    Open cfg need (.stat v0 v1 (F.stat_switch_default_B_3_6 (F.false_0) v2 v3 v5 v6 v4) v7) :=
  one (Applies.useFamily04 (Family04.red_stat_switch_default_B_3_false v0 v1 v2 v3 v4 v5 v6 v7)) d0
theorem red_stat_switch_default_B_3_true (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_out) (v3 : E .t_resvalue) (v4 : E (.seq .t_stat)) (v5 : E (.seq .t_switchclause)) (v6 : E (.seq .t_stat)) (v7 : E .t_out) (v8 : E .t_value)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_block_1 v4) v2)) (d1 : Open cfg need (.stat v0 v1 (F.stat_switch_default_B_4_3 v2 v6 v5) v7)) :
    Open cfg need (.stat v0 v1 (F.stat_switch_default_B_3_6 (F.true_0) v8 v3 v4 v6 v5) v7) :=
  two (Applies.useFamily04 (Family04.red_stat_switch_default_B_3_true v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_stat_switch_default_B_4 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue) (v4 : E (.seq .t_switchclause)) (v5 : E (.seq .t_stat)) (v6 : E .t_out)
    (d0 : Open cfg need (.stat v0 v2 (F.stat_switch_default_7_2 v3 v4) v6)) :
    Open cfg need (.stat v1 v2 (F.stat_switch_default_B_4_3 (F.out_ter_2 v0 v3) v5 v4) v6) :=
  one (Applies.useFamily04 (Family04.red_stat_switch_default_B_4 v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_stat_switch_default_5 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_out) (v3 : E .t_out) (v4 : E (.seq .t_stat)) (v5 : E .t_value) (v6 : E .t_resvalue) (v7 : E (.seq .t_switchclause))
    (d0 : Open cfg need (.stat v0 v1 (F.stat_block_1 v4) v3)) (d1 : Open cfg need (.stat v0 v1 (F.stat_switch_default_6_2 v3 v7) v2)) :
    Open cfg need (.stat v0 v1 (F.stat_switch_default_5_4 v5 v6 v4 v7) v2) :=
  two (Applies.useFamily04 (Family04.red_stat_switch_default_5 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_stat_switch_default_6 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_out) (v4 : E .t_resvalue) (v5 : E (.seq .t_switchclause))
    (d0 : Open cfg need (.stat v0 v2 (F.stat_switch_default_7_2 v4 v5) v3)) :
    Open cfg need (.stat v1 v2 (F.stat_switch_default_6_2 (F.out_ter_2 v0 v4) v5) v3) :=
  one (Applies.useFamily04 (Family04.red_stat_switch_default_6 v0 v1 v2 v3 v4 v5)) d0
theorem red_stat_switch_default_7_nil (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_resvalue)
     :
    Open cfg need (.stat v0 v1 (F.stat_switch_default_7_2 v2 (F.nil_0)) (F.out_ter_2 v0 v2)) :=
  leaf (Applies.useFamily04 (Family04.red_stat_switch_default_7_nil v0 v1 v2))
theorem red_stat_switch_default_7_cons (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_stat)) (v3 : E .t_resvalue) (v4 : E .t_out) (v5 : E .t_out) (v6 : E (.seq .t_switchclause)) (v7 : E .t_expr)
    (d0 : Open cfg need (.stat v0 v1 (F.stat_block_1 v2) v5)) (d1 : Open cfg need (.stat v0 v1 (F.stat_switch_default_8_3 v3 v5 v6) v4)) :
    Open cfg need (.stat v0 v1 (F.stat_switch_default_7_2 v3 (F.sym47 (F.switchclause_intro_2 v7 v2) v6)) v4) :=
  two (Applies.useFamily04 (Family04.red_stat_switch_default_7_cons v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_stat_switch_default_8_normal (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue) (v4 : E .t_resvalue) (v5 : E .t_resvalue) (v6 : E (.seq .t_switchclause)) (v7 : E .t_out)
    (h0 : (v5 = (choose (v4 ≠ (F.resvalue_empty_0)) v4 v3))) (d0 : Open cfg need (.stat v0 v2 (F.stat_switch_default_7_2 v5 v6) v7)) :
    Open cfg need (.stat v1 v2 (F.stat_switch_default_8_3 v3 (F.out_ter_2 v0 v4) v6) v7) :=
  one (Applies.useFamily04 (Family04.red_stat_switch_default_8_normal v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_stat_switch_default_8_abrupt (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_res) (v4 : E (.seq .t_switchclause)) (v5 : E .t_resvalue)
    (h0 : (holds (F.abrupt_res_1 v3))) (h1 : ((F.res_type_1 v3) ≠ (F.restype_throw_0))) :
    Open cfg need (.stat v1 v2 (F.stat_switch_default_8_3 v5 (F.out_ter_2 v0 v3) v4) (F.out_ter_2 v0 (F.res_overwrite_value_if_empty_2 v5 v3))) :=
  leaf (Applies.useFamily04 (Family04.red_stat_switch_default_8_abrupt v0 v1 v2 v3 v4 v5 h0 h1))
theorem red_stat_label (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_string) (v3 : E .t_stat) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 v3 v4)) (d1 : Open cfg need (.stat v0 v1 (F.stat_label_1_2 (F.label_string_1 v2) v4) v5)) :
    Open cfg need (.stat v0 v1 (F.stat_label_2 v2 v3) v5) :=
  two (Applies.useFamily04 (Family04.red_stat_label v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_stat_label_1_normal (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_label) (v3 : E .t_execution_ctx) (v4 : E .t_res)
    (h0 : ((F.res_type_1 v4) = (F.restype_normal_0))) :
    Open cfg need (.stat v0 v3 (F.stat_label_1_2 v2 (F.out_ter_2 v1 v4)) (F.out_ter_2 v1 v4)) :=
  leaf (Applies.useFamily04 (Family04.red_stat_label_1_normal v0 v1 v2 v3 v4 h0))
theorem red_stat_label_1_break_eq (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_res) (v4 : E .t_resvalue) (v5 : E .t_label)
    (h0 : (v3 = (F.res_intro_3 (F.restype_break_0) v4 v5))) :
    Open cfg need (.stat v0 v2 (F.stat_label_1_2 v5 (F.out_ter_2 v1 v3)) (F.out_ter_2 v1 (F.res_normal_1 v4))) :=
  leaf (Applies.useFamily04 (Family04.red_stat_label_1_break_eq v0 v1 v2 v3 v4 v5 h0))
theorem red_stat_throw (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_expr) (v3 : E .t_out) (v4 : E (.reply .t_value))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4)) (d1 : Open cfg need (.stat v0 v1 (F.stat_throw_1_1 v4) v3)) :
    Open cfg need (.stat v0 v1 (F.stat_throw_1 v2) v3) :=
  two (Applies.useFamily04 (Family04.red_stat_throw v0 v1 v2 v3 v4)) d0 d1
theorem red_stat_throw_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value)
     :
    Open cfg need (.stat v0 v2 (F.stat_throw_1_1 (F.ret_2 v1 v3)) (F.out_ter_2 v1 (F.res_throw_1 v3))) :=
  leaf (Applies.useFamily04 (Family04.red_stat_throw_1 v0 v1 v2 v3))
theorem red_stat_try (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_stat) (v3 : E (.opt (.pair .t_string .t_stat))) (v4 : E (.opt .t_stat)) (v5 : E .t_out) (v6 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 v2 v6)) (d1 : Open cfg need (.stat v0 v1 (F.stat_try_1_3 v6 v3 v4) v5)) :
    Open cfg need (.stat v0 v1 (F.stat_try_3 v2 v3 v4) v5) :=
  two (Applies.useFamily04 (Family04.red_stat_try v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_stat_try_1_no_throw (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_res) (v4 : E (.opt (.pair .t_string .t_stat))) (v5 : E (.opt .t_stat)) (v6 : E .t_out)
    (h0 : ((F.res_type_1 v3) ≠ (F.restype_throw_0))) (d0 : Open cfg need (.stat v1 v2 (F.stat_try_4_2 v3 v5) v6)) :
    Open cfg need (.stat v0 v2 (F.stat_try_1_3 (F.out_ter_2 v1 v3) v4 v5) v6) :=
  one (Applies.useFamily04 (Family04.red_stat_try_1_no_throw v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_stat_try_1_throw_no_catch (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_res) (v4 : E (.opt .t_stat)) (v5 : E .t_out)
    (h0 : ((F.res_type_1 v3) = (F.restype_throw_0))) (d0 : Open cfg need (.stat v1 v2 (F.stat_try_4_2 v3 v4) v5)) :
    Open cfg need (.stat v0 v2 (F.stat_try_1_3 (F.out_ter_2 v1 v3) (F.None_0) v4) v5) :=
  one (Applies.useFamily05 (Family05.red_stat_try_1_throw_no_catch v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_stat_try_1_throw_catch (v0 : E .t_value) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_state) (v4 : E .t_execution_ctx) (v5 : E (.seq .t_env_loc)) (v6 : E (.seq .t_env_loc)) (v7 : E (.seq .t_env_loc)) (v8 : E .t_env_loc) (v9 : E .t_string) (v10 : E .t_res) (v11 : E .t_stat) (v12 : E (.opt .t_stat)) (v13 : E .t_out) (v14 : E .t_out)
    (h0 : ((F.res_type_1 v10) = (F.restype_throw_0))) (h1 : (v5 = (F.execution_ctx_lexical_env_1 v4))) (h2 : ((F.sym42 v6 v3) = (F.lexical_env_alloc_decl_2 v2 v5))) (h3 : (v6 = (F.sym47 v8 v7))) (h4 : ((F.res_value_1 v10) = (F.resvalue_value_1 v0))) (d0 : Open cfg need (.expr v3 v4 (F.spec_env_record_create_set_mutable_binding_5 v8 v9 (F.None_0) v0 (F.throw_irrelevant_0)) v13)) (d1 : Open cfg need (.stat v3 v4 (F.stat_try_2_4 v13 v6 v11 v12) v14)) :
    Open cfg need (.stat v1 v4 (F.stat_try_1_3 (F.out_ter_2 v2 v10) (F.Some_1 (F.sym42 v9 v11)) v12) v14) :=
  two (Applies.useFamily05 (Family05.red_stat_try_1_throw_catch v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 h0 h1 h2 h3 h4)) d0 d1
theorem red_stat_try_2_catch (v0 : E .t_execution_ctx) (v1 : E .t_state) (v2 : E .t_state) (v3 : E (.seq .t_env_loc)) (v4 : E .t_stat) (v5 : E (.opt .t_stat)) (v6 : E .t_out) (v7 : E .t_out)
    (d0 : Open cfg need (.stat v2 (F.execution_ctx_with_lex_2 v0 v3) v4 v7)) (d1 : Open cfg need (.stat v2 v0 (F.stat_try_3_2 v7 v5) v6)) :
    Open cfg need (.stat v1 v0 (F.stat_try_2_4 (F.out_void_1 v2) v3 v4 v5) v6) :=
  two (Applies.useFamily05 (Family05.red_stat_try_2_catch v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_stat_try_3_catch_result (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_res) (v4 : E (.opt .t_stat)) (v5 : E .t_out)
    (d0 : Open cfg need (.stat v1 v2 (F.stat_try_4_2 v3 v4) v5)) :
    Open cfg need (.stat v0 v2 (F.stat_try_3_2 (F.out_ter_2 v1 v3) v4) v5) :=
  one (Applies.useFamily05 (Family05.red_stat_try_3_catch_result v0 v1 v2 v3 v4 v5)) d0
theorem red_stat_try_4_no_finally (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_res)
     :
    Open cfg need (.stat v0 v1 (F.stat_try_4_2 v2 (F.None_0)) (F.out_ter_2 v0 v2)) :=
  leaf (Applies.useFamily05 (Family05.red_stat_try_4_no_finally v0 v1 v2))
theorem red_stat_try_4_finally (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_res) (v3 : E .t_stat) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.stat v0 v1 v3 v5)) (d1 : Open cfg need (.stat v0 v1 (F.stat_try_5_2 v2 v5) v4)) :
    Open cfg need (.stat v0 v1 (F.stat_try_4_2 v2 (F.Some_1 v3)) v4) :=
  two (Applies.useFamily05 (Family05.red_stat_try_4_finally v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_stat_try_5_finally_result (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_res) (v4 : E .t_resvalue)
     :
    Open cfg need (.stat v0 v2 (F.stat_try_5_2 v3 (F.out_ter_2 v1 v4)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily05 (Family05.red_stat_try_5_finally_result v0 v1 v2 v3 v4))
theorem red_stat_debugger (v0 : E .t_state) (v1 : E .t_execution_ctx)
     :
    Open cfg need (.stat v0 v1 (F.stat_debugger_0) (F.out_ter_2 v0 (F.res_empty_0))) :=
  leaf (Applies.useFamily05 (Family05.red_stat_debugger v0 v1))
theorem red_expr_abort (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_ext_expr) (v3 : E .t_out)
    (h0 : ((F.out_of_ext_expr_1 v2) = (F.Some_1 v3))) (h1 : (holds (F.abort_1 v3))) (h2 : (¬ (holds (F.abort_intercepted_expr_1 v2)))) :
    Open cfg need (.expr v0 v1 v2 v3) :=
  leaf (Applies.useFamily05 (Family05.red_expr_abort v0 v1 v2 v3 h0 h1 h2))
theorem red_expr_this (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value)
    (h0 : (v2 = (F.execution_ctx_this_binding_1 v1))) :
    Open cfg need (.expr v0 v1 (F.expr_this_0) (F.out_ter_2 v0 v2)) :=
  leaf (Applies.useFamily05 (Family05.red_expr_this v0 v1 v2 h0))
theorem red_expr_identifier (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_string) (v3 : E (.reply .t_ref)) (v4 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_identifier_resolution_2 v1 v2) v3)) (d1 : Open cfg need (.expr v0 v1 (F.expr_identifier_1_1 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.expr_identifier_1 v2) v4) :=
  two (Applies.useFamily05 (Family05.red_expr_identifier v0 v1 v2 v3 v4)) d0 d1
theorem red_expr_identifier_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_ref)
     :
    Open cfg need (.expr v0 v2 (F.expr_identifier_1_1 (F.ret_2 v1 v3)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily05 (Family05.red_expr_identifier_1 v0 v1 v2 v3))
theorem red_expr_literal (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_literal) (v3 : E .t_value)
    (h0 : (v3 = (F.convert_literal_to_prim_1 v2))) :
    Open cfg need (.expr v0 v1 (F.expr_literal_1 v2) (F.out_ter_2 v0 v3)) :=
  leaf (Applies.useFamily05 (Family05.red_expr_literal v0 v1 v2 v3 h0))
theorem red_expr_array (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq (.opt .t_expr))) (v3 : E .t_out) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_array_0) (F.nil_0)) v3)) (d1 : Open cfg need (.expr v0 v1 (F.expr_array_0_2 v3 v2) v4)) :
    Open cfg need (.expr v0 v1 (F.expr_array_1 v2) v4) :=
  two (Applies.useFamily05 (Family05.red_expr_array v0 v1 v2 v3 v4)) d0 d1
theorem red_expr_array_0 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.seq (.opt .t_expr))) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.expr_array_1_2 v3 v4) v5)) :
    Open cfg need (.expr v0 v2 (F.expr_array_0_2 (F.out_ter_2 v1 v3) v4) v5) :=
  one (Applies.useFamily05 (Family05.red_expr_array_0 v0 v1 v2 v3 v4 v5)) d0
theorem red_expr_array_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq (.opt .t_expr))) (v4 : E .t_out) (v5 : E (.seq (.opt .t_expr))) (v6 : E (.seq (.opt .t_expr))) (v7 : E .t_int)
    (h0 : (v3 = (F.LibList_append_2 v5 v6))) (h1 : ((v5 = (F.nil_0)) ∨ (∃ (local0 : E .t_expr) (local1 : E (.seq (.opt .t_expr))), (v5 = (F.sym38 local1 (F.Some_1 local0)))))) (h2 : (holds (F.Forall_2 (F.eqSection_1 (F.None_0)) v6))) (h3 : (v7 = (F.length_1 v6))) (d0 : Open cfg need (.expr v0 v1 (F.expr_array_2_3 v2 v5 v7) v4)) :
    Open cfg need (.expr v0 v1 (F.expr_array_1_2 v2 v3) v4) :=
  one (Applies.useFamily05 (Family05.red_expr_array_1 v0 v1 v2 v3 v4 v5 v6 v7 h0 h1 h2 h3)) d0
theorem red_expr_array_2 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq (.opt .t_expr))) (v4 : E .t_int) (v5 : E .t_out) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.expr_array_3_3 v2 v3 (F.sym44)) v5)) (d1 : Open cfg need (.expr v0 v1 (F.expr_array_add_length_3 v2 v4 v5) v6)) :
    Open cfg need (.expr v0 v1 (F.expr_array_2_3 v2 v3 v4) v6) :=
  two (Applies.useFamily05 (Family05.red_expr_array_2 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_expr_array_3_nil (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int)
     :
    Open cfg need (.expr v0 v1 (F.expr_array_3_3 v2 (F.nil_0) v3) (F.out_ter_2 v0 v2)) :=
  leaf (Applies.useFamily05 (Family05.red_expr_array_3_nil v0 v1 v2 v3))
theorem red_expr_array_3_none (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq (.opt .t_expr))) (v4 : E .t_out) (v5 : E (.seq (.opt .t_expr))) (v6 : E (.seq (.opt .t_expr))) (v7 : E .t_int) (v8 : E .t_int)
    (h0 : ((F.sym47 (F.None_0) v3) = (F.LibList_append_2 v5 v6))) (h1 : ((v6 = (F.nil_0)) ∨ (∃ (local0 : E .t_expr) (local1 : E (.seq (.opt .t_expr))), (v6 = (F.sym47 (F.Some_1 local0) local1))))) (h2 : (holds (F.Forall_2 (F.eqSection_1 (F.None_0)) v5))) (h3 : (v7 = (F.length_1 v5))) (d0 : Open cfg need (.expr v0 v1 (F.expr_array_3_3 v2 v6 v7) v4)) :
    Open cfg need (.expr v0 v1 (F.expr_array_3_3 v2 (F.sym47 (F.None_0) v3) v8) v4) :=
  one (Applies.useFamily05 (Family05.red_expr_array_3_none v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1 h2 h3)) d0
theorem red_expr_array_3_some_val (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.reply .t_value)) (v4 : E .t_out) (v5 : E (.seq (.opt .t_expr))) (v6 : E .t_expr) (v7 : E .t_int)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1 v6) v3)) (d1 : Open cfg need (.expr v0 v1 (F.expr_array_3_1_4 v2 v3 v5 v7) v4)) :
    Open cfg need (.expr v0 v1 (F.expr_array_3_3 v2 (F.sym47 (F.Some_1 v6) v5) v7) v4) :=
  two (Applies.useFamily05 (Family05.red_expr_array_3_some_val v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_expr_array_3_get_len (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_out) (v6 : E .t_out) (v7 : E (.seq (.opt .t_expr))) (v8 : E .t_int)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v5)) (d1 : Open cfg need (.expr v1 v2 (F.expr_array_3_2_5 v3 v4 v5 v7 v8) v6)) :
    Open cfg need (.expr v0 v2 (F.expr_array_3_1_4 v3 (F.ret_2 v1 v4) v7 v8) v6) :=
  two (Applies.useFamily05 (Family05.red_expr_array_3_get_len v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_expr_array_3_convert_len (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_value) (v6 : E (.reply .t_int)) (v7 : E (.seq (.opt .t_expr))) (v8 : E .t_int) (v9 : E .t_out)
    (d0 : Open cfg need (.spec v0 v2 (F.spec_to_uint32_1 v4) v6)) (d1 : Open cfg need (.expr v0 v2 (F.expr_array_3_3_5 v3 v5 v6 v7 v8) v9)) :
    Open cfg need (.expr v1 v2 (F.expr_array_3_2_5 v3 v5 (F.out_ter_2 v0 v4) v7 v8) v9) :=
  two (Applies.useFamily05 (Family05.red_expr_array_3_convert_len v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0 d1
theorem red_expr_array_3_add_len (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_int) (v6 : E (.seq (.opt .t_expr))) (v7 : E .t_int) (v8 : E .t_out) (v9 : E .t_out)
    (d0 : Open cfg need (.expr v0 v2 (F.spec_to_string_1 (F.JsNumber_of_int_1 (F.sym40 v5 v7))) v8)) (d1 : Open cfg need (.expr v0 v2 (F.expr_array_3_4_4 v3 v4 v8 v6) v9)) :
    Open cfg need (.expr v1 v2 (F.expr_array_3_3_5 v3 v4 (F.ret_2 v0 v5) v6 v7) v9) :=
  two (Applies.useFamily05 (Family05.red_expr_array_3_add_len v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0 d1
theorem red_expr_array_3_def_own_prop (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_string) (v6 : E (.seq (.opt .t_expr))) (v7 : E .t_out) (v8 : E .t_out) (v9 : E .t_descriptor)
    (h0 : (v9 = (F.descriptor_intro_data_4 v4 (F.true_0) (F.true_0) (F.true_0)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 v5 v9 (F.false_0)) v7)) (d1 : Open cfg need (.expr v1 v2 (F.expr_array_3_5_3 v3 v7 v6) v8)) :
    Open cfg need (.expr v0 v2 (F.expr_array_3_4_4 v3 v4 (F.out_ter_2 v1 v5) v6) v8) :=
  two (Applies.useFamily05 (Family05.red_expr_array_3_def_own_prop v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0)) d0 d1
theorem red_expr_array_3_next (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.seq (.opt .t_expr))) (v5 : E .t_out) (v6 : E .t_out) (v7 : E .t_bool)
    (d0 : Open cfg need (.expr v1 v2 (F.expr_array_3_3 v3 v4 (F.sym44)) v6)) :
    Open cfg need (.expr v0 v2 (F.expr_array_3_5_3 v3 (F.out_ter_2 v1 v7) v4) v6) :=
  one (Applies.useFamily06 (Family06.red_expr_array_3_next v0 v1 v2 v3 v4 v5 v6 v7)) d0
theorem red_expr_array_add_length (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_out) (v5 : E .t_int)
    (d0 : Open cfg need (.expr v0 v2 (F.expr_array_add_length_0_2 v3 v5) v4)) :
    Open cfg need (.expr v1 v2 (F.expr_array_add_length_3 v3 v5 (F.out_ter_2 v0 v3)) v4) :=
  one (Applies.useFamily06 (Family06.red_expr_array_add_length v0 v1 v2 v3 v4 v5)) d0
theorem red_expr_array_add_length_0 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_out) (v4 : E .t_out) (v5 : E .t_int)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit27)) v3)) (d1 : Open cfg need (.expr v0 v1 (F.expr_array_add_length_1_3 v2 v5 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.expr_array_add_length_0_2 v2 v5) v4) :=
  two (Applies.useFamily06 (Family06.red_expr_array_add_length_0 v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_expr_array_add_length_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E (.reply .t_int)) (v6 : E .t_out) (v7 : E .t_int)
    (d0 : Open cfg need (.spec v1 v2 (F.spec_to_uint32_1 v4) v5)) (d1 : Open cfg need (.expr v1 v2 (F.expr_array_add_length_2_3 v3 v5 v7) v6)) :
    Open cfg need (.expr v0 v2 (F.expr_array_add_length_1_3 v3 v7 (F.out_ter_2 v1 v4)) v6) :=
  two (Applies.useFamily06 (Family06.red_expr_array_add_length_1 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_expr_array_add_length_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.reply .t_int)) (v5 : E .t_int) (v6 : E .t_out) (v7 : E .t_int)
    (d0 : Open cfg need (.spec v1 v2 (F.spec_to_uint32_1 (F.JsNumber_of_int_1 (F.sym40 v5 v7))) v4)) (d1 : Open cfg need (.expr v1 v2 (F.expr_array_add_length_3_2 v3 v4) v6)) :
    Open cfg need (.expr v0 v2 (F.expr_array_add_length_2_3 v3 (F.ret_2 v1 v5) v7) v6) :=
  two (Applies.useFamily06 (Family06.red_expr_array_add_length_2 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_expr_array_add_length_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_out) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v0 v2 (F.spec_object_put_4 v3 (F.lit27) v4 (F.throw_false_0)) v6)) (d1 : Open cfg need (.expr v0 v2 (F.expr_array_add_length_4_2 v3 v6) v5)) :
    Open cfg need (.expr v1 v2 (F.expr_array_add_length_3_2 v3 (F.ret_2 v0 v4)) v5) :=
  two (Applies.useFamily06 (Family06.red_expr_array_add_length_3 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_expr_array_add_length_4 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_res)
    (h0 : (normalCompletion v4)) :
    Open cfg need (.expr v0 v2 (F.expr_array_add_length_4_2 v3 (F.out_ter_2 v1 v4)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily06 (Family06.red_expr_array_add_length_4 v0 v1 v2 v3 v4 h0))
theorem red_expr_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq (.pair .t_propname .t_propbody))) (v3 : E .t_out) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v3)) (d1 : Open cfg need (.expr v0 v1 (F.expr_object_0_2 v3 v2) v4)) :
    Open cfg need (.expr v0 v1 (F.expr_object_1 v2) v4) :=
  two (Applies.useFamily06 (Family06.red_expr_object v0 v1 v2 v3 v4)) d0 d1
theorem red_expr_object_0 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.seq (.pair .t_propname .t_propbody))) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.expr_object_1_2 v3 v4) v5)) :
    Open cfg need (.expr v0 v2 (F.expr_object_0_2 (F.out_ter_2 v1 v3) v4) v5) :=
  one (Applies.useFamily06 (Family06.red_expr_object_0 v0 v1 v2 v3 v4 v5)) d0
theorem red_expr_object_1_nil (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc)
     :
    Open cfg need (.expr v0 v1 (F.expr_object_1_2 v2 (F.nil_0)) (F.out_ter_2 v0 v2)) :=
  leaf (Applies.useFamily06 (Family06.red_expr_object_1_nil v0 v1 v2))
theorem red_expr_object_1_cons (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_string) (v3 : E .t_object_loc) (v4 : E .t_propname) (v5 : E .t_propbody) (v6 : E (.seq (.pair .t_propname .t_propbody))) (v7 : E .t_out)
    (h0 : (v2 = (F.string_of_propname_1 v4))) (d0 : Open cfg need (.expr v0 v1 (F.expr_object_2_4 v3 v2 v5 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.expr_object_1_2 v3 (F.sym47 (F.sym42 v4 v5) v6)) v7) :=
  one (Applies.useFamily06 (Family06.red_expr_object_1_cons v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_expr_object_2_val (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_expr) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E (.seq (.pair .t_propname .t_propbody))) (v6 : E (.reply .t_value)) (v7 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1 v2) v6)) (d1 : Open cfg need (.expr v0 v1 (F.expr_object_3_val_4 v3 v4 v6 v5) v7)) :
    Open cfg need (.expr v0 v1 (F.expr_object_2_4 v3 v4 (F.propbody_val_1 v2) v5) v7) :=
  two (Applies.useFamily06 (Family06.red_expr_object_2_val v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_expr_object_3_val (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_attributes) (v6 : E .t_value) (v7 : E .t_out) (v8 : E (.seq (.pair .t_propname .t_propbody)))
    (h0 : (v5 = (F.attributes_data_intro_4 v6 (F.true_0) (F.true_0) (F.true_0)))) (d0 : Open cfg need (.expr v0 v2 (F.expr_object_4_4 v3 v4 v5 v8) v7)) :
    Open cfg need (.expr v1 v2 (F.expr_object_3_val_4 v3 v4 (F.ret_2 v0 v6) v8) v7) :=
  one (Applies.useFamily06 (Family06.red_expr_object_3_val v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0
theorem red_expr_object_2_get (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_funcbody) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_out) (v6 : E .t_out) (v7 : E (.seq (.pair .t_propname .t_propbody)))
    (d0 : Open cfg need (.expr v0 v1 (F.spec_create_new_function_in_3 v1 (F.nil_0) v2) v6)) (d1 : Open cfg need (.expr v0 v1 (F.expr_object_3_get_4 v3 v4 v6 v7) v5)) :
    Open cfg need (.expr v0 v1 (F.expr_object_2_4 v3 v4 (F.propbody_get_1 v2) v7) v5) :=
  two (Applies.useFamily06 (Family06.red_expr_object_2_get v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_expr_object_3_get (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_descriptor) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_value) (v7 : E (.seq (.pair .t_propname .t_propbody))) (v8 : E .t_out)
    (h0 : (∃ i, v6.val = Concrete.loc i)) (h1 : (v3 = (F.descriptor_intro_6 (F.None_0) (F.None_0) (F.Some_1 v6) (F.None_0) (F.Some_1 (F.true_0)) (F.Some_1 (F.true_0))))) (d0 : Open cfg need (.expr v0 v2 (F.expr_object_4_4 v4 v5 v3 v7) v8)) :
    Open cfg need (.expr v1 v2 (F.expr_object_3_get_4 v4 v5 (F.out_ter_2 v0 v6) v7) v8) :=
  one (Applies.useFamily06 (Family06.red_expr_object_3_get v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1)) d0
theorem red_expr_object_2_set (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E (.seq (.pair .t_propname .t_propbody))) (v5 : E .t_out) (v6 : E .t_out) (v7 : E .t_funcbody) (v8 : E (.seq .t_string))
    (d0 : Open cfg need (.expr v0 v1 (F.spec_create_new_function_in_3 v1 v8 v7) v6)) (d1 : Open cfg need (.expr v0 v1 (F.expr_object_3_set_4 v2 v3 v6 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.expr_object_2_4 v2 v3 (F.propbody_set_2 v8 v7) v4) v5) :=
  two (Applies.useFamily06 (Family06.red_expr_object_2_set v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_expr_object_3_set (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_descriptor) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_value) (v7 : E (.seq (.pair .t_propname .t_propbody))) (v8 : E .t_out)
    (h0 : (∃ i, v6.val = Concrete.loc i)) (h1 : (v3 = (F.descriptor_intro_6 (F.None_0) (F.None_0) (F.None_0) (F.Some_1 v6) (F.Some_1 (F.true_0)) (F.Some_1 (F.true_0))))) (d0 : Open cfg need (.expr v0 v2 (F.expr_object_4_4 v4 v5 v3 v7) v8)) :
    Open cfg need (.expr v1 v2 (F.expr_object_3_set_4 v4 v5 (F.out_ter_2 v0 v6) v7) v8) :=
  one (Applies.useFamily06 (Family06.red_expr_object_3_set v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1)) d0
theorem red_expr_object_4 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_descriptor) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E (.seq (.pair .t_propname .t_propbody))) (v6 : E .t_out) (v7 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_4 v3 v4 v2 (F.false_0)) v7)) (d1 : Open cfg need (.expr v0 v1 (F.expr_object_5_3 v3 v5 v7) v6)) :
    Open cfg need (.expr v0 v1 (F.expr_object_4_4 v3 v4 v2 v5) v6) :=
  two (Applies.useFamily06 (Family06.red_expr_object_4 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_expr_object_5 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue) (v4 : E .t_object_loc) (v5 : E (.seq (.pair .t_propname .t_propbody))) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v0 v2 (F.expr_object_1_2 v4 v5) v6)) :
    Open cfg need (.expr v1 v2 (F.expr_object_5_3 v4 v5 (F.out_ter_2 v0 v3)) v6) :=
  one (Applies.useFamily06 (Family06.red_expr_object_5 v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_expr_member (v0 : E .t_string) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_expr) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.expr_access_2 v3 (F.expr_literal_1 (F.literal_string_1 v0))) v4)) :
    Open cfg need (.expr v1 v2 (F.expr_member_2 v3 v0) v4) :=
  one (Applies.useFamily06 (Family06.red_expr_member v0 v1 v2 v3 v4)) d0
theorem red_expr_access (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_expr) (v3 : E .t_expr) (v4 : E (.reply .t_value)) (v5 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4)) (d1 : Open cfg need (.expr v0 v1 (F.expr_access_1_2 v4 v3) v5)) :
    Open cfg need (.expr v0 v1 (F.expr_access_2 v2 v3) v5) :=
  two (Applies.useFamily06 (Family06.red_expr_access v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_expr_access_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_expr) (v5 : E (.reply .t_value)) (v6 : E .t_out)
    (d0 : Open cfg need (.spec v1 v2 (F.spec_expr_get_value_1 v4) v5)) (d1 : Open cfg need (.expr v1 v2 (F.expr_access_2_2 v3 v5) v6)) :
    Open cfg need (.expr v0 v2 (F.expr_access_1_2 (F.ret_2 v1 v3) v4) v6) :=
  two (Applies.useFamily06 (Family06.red_expr_access_1 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_expr_access_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_value) (v5 : E .t_out) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_check_object_coercible_1 v3) v5)) (d1 : Open cfg need (.expr v1 v2 (F.expr_access_3_3 v3 v5 v4) v6)) :
    Open cfg need (.expr v0 v2 (F.expr_access_2_2 v3 (F.ret_2 v1 v4)) v6) :=
  two (Applies.useFamily06 (Family06.red_expr_access_2 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_expr_access_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_value) (v5 : E .t_out) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_to_string_1 v4) v5)) (d1 : Open cfg need (.expr v1 v2 (F.expr_access_4_2 v3 v5) v6)) :
    Open cfg need (.expr v0 v2 (F.expr_access_3_3 v3 (F.out_void_1 v1) v4) v6) :=
  two (Applies.useFamily06 (Family06.red_expr_access_3 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_expr_access_4 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_string) (v5 : E .t_ref)
    (h0 : (v5 = (F.ref_create_value_3 v3 v4 (F.execution_ctx_strict_1 v2)))) :
    Open cfg need (.expr v0 v2 (F.expr_access_4_2 v3 (F.out_ter_2 v1 v4)) (F.out_ter_2 v1 v5)) :=
  leaf (Applies.useFamily07 (Family07.red_expr_access_4 v0 v1 v2 v3 v4 v5 h0))
theorem red_expr_new (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_expr) (v3 : E (.seq .t_expr)) (v4 : E (.reply .t_value)) (v5 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4)) (d1 : Open cfg need (.expr v0 v1 (F.expr_new_1_2 v4 v3) v5)) :
    Open cfg need (.expr v0 v1 (F.expr_new_2 v2 v3) v5) :=
  two (Applies.useFamily07 (Family07.red_expr_new v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_expr_new_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E (.seq .t_expr)) (v4 : E .t_value) (v5 : E (.reply (.seq .t_value))) (v6 : E .t_out)
    (d0 : Open cfg need (.spec v1 v2 (F.spec_list_expr_1 v3) v5)) (d1 : Open cfg need (.expr v1 v2 (F.expr_new_2_2 v4 v5) v6)) :
    Open cfg need (.expr v0 v2 (F.expr_new_1_2 (F.ret_2 v1 v4) v3) v6) :=
  two (Applies.useFamily07 (Family07.red_expr_new_1 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_expr_new_2_type_error_not_object (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_out) (v4 : E .t_value) (v5 : E (.seq .t_value))
    (h0 : ((F.type_of_1 v4) ≠ (F.type_object_0))) (d0 : Open cfg need (.expr v0 v2 (F.spec_error_1 (F.native_error_type_0)) v3)) :
    Open cfg need (.expr v1 v2 (F.expr_new_2_2 v4 (F.ret_2 v0 v5)) v3) :=
  one (Applies.useFamily07 (Family07.red_expr_new_2_type_error_not_object v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_expr_new_2_type_error_no_construct (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_out) (v4 : E .t_object_loc) (v5 : E (.seq .t_value))
    (h0 : (holds (F.object_method_4 (F.object_construct__0) v0 v4 (F.None_0)))) (d0 : Open cfg need (.expr v0 v2 (F.spec_error_1 (F.native_error_type_0)) v3)) :
    Open cfg need (.expr v1 v2 (F.expr_new_2_2 (F.value_object_1 v4) (F.ret_2 v0 v5)) v3) :=
  one (Applies.useFamily07 (Family07.red_expr_new_2_type_error_no_construct v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_expr_new_2_construct (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.seq .t_value)) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v2 (F.spec_construct_2 v3 v4) v5)) :
    Open cfg need (.expr v1 v2 (F.expr_new_2_2 (F.value_object_1 v3) (F.ret_2 v0 v4)) v5) :=
  one (Applies.useFamily07 (Family07.red_expr_new_2_construct v0 v1 v2 v3 v4 v5)) d0
theorem red_expr_call (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_expr) (v3 : E (.seq .t_expr)) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 v2 v4)) (d1 : Open cfg need (.expr v0 v1 (F.expr_call_1_3 v4 (F.is_syntactic_eval_1 v2) v3) v5)) :
    Open cfg need (.expr v0 v1 (F.expr_call_2 v2 v3) v5) :=
  two (Applies.useFamily07 (Family07.red_expr_call v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_expr_call_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue) (v4 : E .t_bool) (v5 : E (.seq .t_expr)) (v6 : E (.reply .t_value)) (v7 : E .t_out)
    (d0 : Open cfg need (.spec v1 v2 (F.spec_get_value_1 v3) v6)) (d1 : Open cfg need (.expr v1 v2 (F.expr_call_2_4 v3 v4 v5 v6) v7)) :
    Open cfg need (.expr v0 v2 (F.expr_call_1_3 (F.out_ter_2 v1 v3) v4 v5) v7) :=
  two (Applies.useFamily07 (Family07.red_expr_call_1 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_expr_call_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue) (v4 : E .t_value) (v5 : E (.seq .t_expr)) (v6 : E .t_bool) (v7 : E (.reply (.seq .t_value))) (v8 : E .t_out)
    (d0 : Open cfg need (.spec v1 v2 (F.spec_list_expr_1 v5) v7)) (d1 : Open cfg need (.expr v1 v2 (F.expr_call_3_4 v3 v4 v6 v7) v8)) :
    Open cfg need (.expr v0 v2 (F.expr_call_2_4 v3 v6 v5 (F.ret_2 v1 v4)) v8) :=
  two (Applies.useFamily07 (Family07.red_expr_call_2 v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_expr_call_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_out) (v4 : E .t_resvalue) (v5 : E .t_value) (v6 : E .t_bool) (v7 : E (.seq .t_value))
    (h0 : (((F.type_of_1 v5) ≠ (F.type_object_0)) ∨ (∃ (local0 : E .t_object_loc), ((v5 = (F.value_object_1 local0)) ∧ (¬ (holds (F.is_callable_2 v1 local0))))))) (d0 : Open cfg need (.expr v1 v2 (F.spec_error_1 (F.native_error_type_0)) v3)) :
    Open cfg need (.expr v0 v2 (F.expr_call_3_4 v4 v5 v6 (F.ret_2 v1 v7)) v3) :=
  one (Applies.useFamily07 (Family07.red_expr_call_3 v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_expr_call_3_callable (v0 : E .t_object_loc) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_out) (v5 : E .t_resvalue) (v6 : E .t_bool) (v7 : E (.seq .t_value))
    (h0 : (holds (F.is_callable_2 v2 v0))) (d0 : Open cfg need (.expr v2 v3 (F.expr_call_4_4 v5 v0 v6 v7) v4)) :
    Open cfg need (.expr v1 v3 (F.expr_call_3_4 v5 (F.value_object_1 v0) v6 (F.ret_2 v2 v7)) v4) :=
  one (Applies.useFamily07 (Family07.red_expr_call_3_callable v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_expr_call_4_prop (v0 : E .t_value) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_out) (v4 : E .t_ref) (v5 : E .t_object_loc) (v6 : E .t_bool) (v7 : E (.seq .t_value))
    (h0 : (holds (F.ref_is_property_1 v4))) (h1 : (holds (F.ref_is_value_2 v4 v0))) (d0 : Open cfg need (.expr v1 v2 (F.expr_call_5_4 v5 v6 v7 (F.out_ter_2 v1 v0)) v3)) :
    Open cfg need (.expr v1 v2 (F.expr_call_4_4 (F.resvalue_ref_1 v4) v5 v6 v7) v3) :=
  one (Applies.useFamily07 (Family07.red_expr_call_4_prop v0 v1 v2 v3 v4 v5 v6 v7 h0 h1)) d0
theorem red_expr_call_4_env (v0 : E .t_env_loc) (v1 : E .t_out) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_out) (v5 : E .t_ref) (v6 : E .t_object_loc) (v7 : E .t_bool) (v8 : E (.seq .t_value))
    (h0 : (holds (F.ref_is_env_record_2 v5 v0))) (d0 : Open cfg need (.expr v2 v3 (F.spec_env_record_implicit_this_value_1 v0) v1)) (d1 : Open cfg need (.expr v2 v3 (F.expr_call_5_4 v6 v7 v8 v1) v4)) :
    Open cfg need (.expr v2 v3 (F.expr_call_4_4 (F.resvalue_ref_1 v5) v6 v7 v8) v4) :=
  two (Applies.useFamily07 (Family07.red_expr_call_4_env v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0 d1
theorem red_expr_call_4_not_ref (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_object_loc) (v4 : E .t_bool) (v5 : E (.seq .t_value)) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.expr_call_5_4 v3 v4 v5 (F.out_ter_2 v0 (F.undef_0))) v6)) :
    Open cfg need (.expr v0 v1 (F.expr_call_4_4 (F.resvalue_value_1 v2) v3 v4 v5) v6) :=
  one (Applies.useFamily07 (Family07.red_expr_call_4_not_ref v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_expr_call_5_eval (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_bool) (v4 : E (.seq .t_value)) (v5 : E .t_value) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_call_global_eval_2 v3 v4) v6)) :
    Open cfg need (.expr v0 v2 (F.expr_call_5_4 (F.prealloc_global_eval_0) v3 v4 (F.out_ter_2 v1 v5)) v6) :=
  one (Applies.useFamily07 (Family07.red_expr_call_5_eval v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_expr_call_5_not_eval (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_bool) (v5 : E (.seq .t_value)) (v6 : E .t_value) (v7 : E .t_out)
    (h0 : (v3 ≠ (F.prealloc_global_eval_0))) (d0 : Open cfg need (.expr v1 v2 (F.spec_call_3 v3 v6 v5) v7)) :
    Open cfg need (.expr v0 v2 (F.expr_call_5_4 v3 v4 v5 (F.out_ter_2 v1 v6)) v7) :=
  one (Applies.useFamily07 (Family07.red_expr_call_5_not_eval v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_expr_function_unnamed (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_string)) (v3 : E .t_funcbody) (v4 : E (.seq .t_env_loc)) (v5 : E .t_out)
    (h0 : (v4 = (F.execution_ctx_lexical_env_1 v1))) (d0 : Open cfg need (.expr v0 v1 (F.spec_creating_function_object_4 v2 v3 v4 (F.funcbody_is_strict_1 v3)) v5)) :
    Open cfg need (.expr v0 v1 (F.expr_function_3 (F.None_0) v2 v3) v5) :=
  one (Applies.useFamily07 (Family07.red_expr_function_unnamed v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_expr_function_named (v0 : E (.seq .t_env_loc)) (v1 : E .t_state) (v2 : E .t_env_loc) (v3 : E (.seq .t_env_loc)) (v4 : E .t_env_record) (v5 : E .t_out) (v6 : E .t_state) (v7 : E .t_execution_ctx) (v8 : E .t_string) (v9 : E (.seq .t_string)) (v10 : E .t_funcbody) (v11 : E .t_out)
    (h0 : ((F.sym42 v0 v1) = (F.lexical_env_alloc_decl_2 v6 (F.execution_ctx_lexical_env_1 v7)))) (h1 : (v0 = (F.sym47 v2 v3))) (h2 : (holds (F.env_record_binds_3 v1 v2 v4))) (d0 : Open cfg need (.expr v1 v7 (F.spec_env_record_create_immutable_binding_2 v2 v8) v5)) (d1 : Open cfg need (.expr v1 v7 (F.expr_function_1_6 v8 v9 v10 v2 v0 v5) v11)) :
    Open cfg need (.expr v6 v7 (F.expr_function_3 (F.Some_1 v8) v9 v10) v11) :=
  two (Applies.useFamily07 (Family07.red_expr_function_named v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 h0 h1 h2)) d0 d1
theorem red_expr_function_named_1 (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_string) (v5 : E (.seq .t_string)) (v6 : E .t_funcbody) (v7 : E .t_env_loc) (v8 : E (.seq .t_env_loc)) (v9 : E .t_out)
    (d0 : Open cfg need (.expr v2 v3 (F.spec_creating_function_object_4 v5 v6 v8 (F.funcbody_is_strict_1 v6)) v0)) (d1 : Open cfg need (.expr v2 v3 (F.expr_function_2_3 v4 v7 v0) v9)) :
    Open cfg need (.expr v1 v3 (F.expr_function_1_6 v4 v5 v6 v7 v8 (F.out_void_1 v2)) v9) :=
  two (Applies.useFamily07 (Family07.red_expr_function_named_1 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0 d1
theorem red_expr_function_named_2 (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_string) (v5 : E .t_env_loc) (v6 : E .t_object_loc) (v7 : E .t_out)
    (d0 : Open cfg need (.expr v2 v3 (F.spec_env_record_initialize_immutable_binding_3 v5 v4 v6) v0)) (d1 : Open cfg need (.expr v2 v3 (F.expr_function_3_2 v6 v0) v7)) :
    Open cfg need (.expr v1 v3 (F.expr_function_2_3 v4 v5 (F.out_ter_2 v2 v6)) v7) :=
  two (Applies.useFamily07 (Family07.red_expr_function_named_2 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_expr_function_named_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc)
     :
    Open cfg need (.expr v0 v2 (F.expr_function_3_2 v3 (F.out_void_1 v1)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily07 (Family07.red_expr_function_named_3 v0 v1 v2 v3))
theorem red_expr_prepost (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_unary_op) (v3 : E .t_expr) (v4 : E .t_out) (v5 : E .t_out)
    (h0 : (holds (F.prepost_unary_op_1 v2))) (d0 : Open cfg need (.expr v0 v1 v3 v4)) (d1 : Open cfg need (.expr v0 v1 (F.expr_prepost_1_2 v2 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.expr_unary_op_2 v2 v3) v5) :=
  two (Applies.useFamily07 (Family07.red_expr_prepost v0 v1 v2 v3 v4 v5 h0)) d0 d1
theorem red_expr_prepost_1_valid (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue) (v4 : E .t_unary_op) (v5 : E (.reply .t_value)) (v6 : E .t_out)
    (d0 : Open cfg need (.spec v1 v2 (F.spec_get_value_1 v3) v5)) (d1 : Open cfg need (.expr v1 v2 (F.expr_prepost_2_3 v4 v3 v5) v6)) :
    Open cfg need (.expr v0 v2 (F.expr_prepost_1_2 v4 (F.out_ter_2 v1 v3)) v6) :=
  two (Applies.useFamily07 (Family07.red_expr_prepost_1_valid v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_expr_prepost_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue) (v4 : E .t_unary_op) (v5 : E .t_value) (v6 : E .t_out) (v7 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_to_number_1 v5) v6)) (d1 : Open cfg need (.expr v1 v2 (F.expr_prepost_3_3 v4 v3 v6) v7)) :
    Open cfg need (.expr v0 v2 (F.expr_prepost_2_3 v4 v3 (F.ret_2 v1 v5)) v7) :=
  two (Applies.useFamily07 (Family07.red_expr_prepost_2 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_expr_prepost_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue) (v4 : E .t_unary_op) (v5 : E .t_unary) (v6 : E .t_bool) (v7 : E .t_value) (v8 : E .t_number) (v9 : E .t_number) (v10 : E .t_out) (v11 : E .t_out)
    (h0 : (holds (F.prepost_op_3 v4 v5 v6))) (h1 : (v9 = (F.apply_2 v5 v8))) (h2 : (v7 = (F.prim_number_1 (choose (holds v6) v9 v8)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_put_value_2 v3 v9) v10)) (d1 : Open cfg need (.expr v1 v2 (F.expr_prepost_4_2 v7 v10) v11)) :
    Open cfg need (.expr v0 v2 (F.expr_prepost_3_3 v4 v3 (F.out_ter_2 v1 v8)) v11) :=
  two (Applies.useFamily08 (Family08.red_expr_prepost_3 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 h0 h1 h2)) d0 d1
theorem red_expr_prepost_4 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value)
     :
    Open cfg need (.expr v0 v2 (F.expr_prepost_4_2 v3 (F.out_void_1 v1)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily08 (Family08.red_expr_prepost_4 v0 v1 v2 v3))
theorem red_expr_unary_op (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_unary_op) (v3 : E .t_expr) (v4 : E (.reply .t_value)) (v5 : E .t_out)
    (h0 : (holds (F.regular_unary_op_1 v2))) (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1 v3) v4)) (d1 : Open cfg need (.expr v0 v1 (F.expr_unary_op_1_2 v2 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.expr_unary_op_2 v2 v3) v5) :=
  two (Applies.useFamily08 (Family08.red_expr_unary_op v0 v1 v2 v3 v4 v5 h0)) d0 d1
theorem red_expr_unary_op_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_unary_op) (v4 : E .t_value) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.expr_unary_op_2_2 v3 v4) v5)) :
    Open cfg need (.expr v0 v2 (F.expr_unary_op_1_2 v3 (F.ret_2 v1 v4)) v5) :=
  one (Applies.useFamily08 (Family08.red_expr_unary_op_1 v0 v1 v2 v3 v4 v5)) d0
theorem red_expr_delete (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_expr) (v3 : E .t_out) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 v2 v3)) (d1 : Open cfg need (.expr v0 v1 (F.expr_delete_1_1 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.expr_unary_op_2 (F.unary_op_delete_0) v2) v4) :=
  two (Applies.useFamily08 (Family08.red_expr_delete v0 v1 v2 v3 v4)) d0 d1
theorem red_expr_delete_1_not_ref (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue)
    (h0 : (¬ (holds (F.resvalue_is_ref_1 v3)))) :
    Open cfg need (.expr v0 v2 (F.expr_delete_1_1 (F.out_ter_2 v1 v3)) (F.out_ter_2 v1 (F.true_0))) :=
  leaf (Applies.useFamily08 (Family08.red_expr_delete_1_not_ref v0 v1 v2 v3 h0))
theorem red_expr_delete_1_ref_unresolvable (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_ref) (v4 : E .t_out)
    (h0 : (holds (F.ref_is_unresolvable_1 v3))) (d0 : Open cfg need (.expr v1 v2 (F.expr_delete_2_1 v3) v4)) :
    Open cfg need (.expr v0 v2 (F.expr_delete_1_1 (F.out_ter_2 v1 v3)) v4) :=
  one (Applies.useFamily08 (Family08.red_expr_delete_1_ref_unresolvable v0 v1 v2 v3 v4 h0)) d0
theorem red_expr_delete_2_strict (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_ref) (v3 : E .t_out)
    (h0 : ((F.ref_strict_1 v2) = (F.true_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_syntax_0)) v3)) :
    Open cfg need (.expr v0 v1 (F.expr_delete_2_1 v2) v3) :=
  one (Applies.useFamily08 (Family08.red_expr_delete_2_strict v0 v1 v2 v3 h0)) d0
theorem red_expr_delete_2_not_strict (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_ref)
    (h0 : ((F.ref_strict_1 v2) = (F.false_0))) :
    Open cfg need (.expr v0 v1 (F.expr_delete_2_1 v2) (F.out_ter_2 v0 (F.true_0))) :=
  leaf (Applies.useFamily08 (Family08.red_expr_delete_2_not_strict v0 v1 v2 h0))
theorem red_expr_delete_1_ref_property (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_ref) (v4 : E .t_value) (v5 : E .t_out) (v6 : E .t_out)
    (h0 : (holds (F.ref_is_property_1 v3))) (h1 : ((F.ref_base_1 v3) = (F.ref_base_type_value_1 v4))) (d0 : Open cfg need (.expr v1 v2 (F.spec_to_object_1 v4) v5)) (d1 : Open cfg need (.expr v1 v2 (F.expr_delete_3_2 v3 v5) v6)) :
    Open cfg need (.expr v0 v2 (F.expr_delete_1_1 (F.out_ter_2 v1 v3)) v6) :=
  two (Applies.useFamily08 (Family08.red_expr_delete_1_ref_property v0 v1 v2 v3 v4 v5 v6 h0 h1)) d0 d1
theorem red_expr_delete_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_ref) (v4 : E .t_object_loc) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_delete_3 v4 (F.ref_name_1 v3) (F.ref_strict_1 v3)) v5)) :
    Open cfg need (.expr v0 v2 (F.expr_delete_3_2 v3 (F.out_ter_2 v1 v4)) v5) :=
  one (Applies.useFamily08 (Family08.red_expr_delete_3 v0 v1 v2 v3 v4 v5)) d0
theorem red_expr_delete_1_ref_env_record (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_ref) (v4 : E .t_env_loc) (v5 : E .t_out)
    (h0 : (holds (F.ref_is_env_record_2 v3 v4))) (d0 : Open cfg need (.expr v1 v2 (F.expr_delete_4_2 v3 v4) v5)) :
    Open cfg need (.expr v0 v2 (F.expr_delete_1_1 (F.out_ter_2 v1 v3)) v5) :=
  one (Applies.useFamily08 (Family08.red_expr_delete_1_ref_env_record v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_expr_delete_4_strict (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_ref) (v3 : E .t_env_loc) (v4 : E .t_out)
    (h0 : ((F.ref_strict_1 v2) = (F.true_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_syntax_0)) v4)) :
    Open cfg need (.expr v0 v1 (F.expr_delete_4_2 v2 v3) v4) :=
  one (Applies.useFamily08 (Family08.red_expr_delete_4_strict v0 v1 v2 v3 v4 h0)) d0
theorem red_expr_delete_4_not_strict (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_ref) (v3 : E .t_env_loc) (v4 : E .t_out)
    (h0 : ((F.ref_strict_1 v2) = (F.false_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_env_record_delete_binding_2 v3 (F.ref_name_1 v2)) v4)) :
    Open cfg need (.expr v0 v1 (F.expr_delete_4_2 v2 v3) v4) :=
  one (Applies.useFamily08 (Family08.red_expr_delete_4_not_strict v0 v1 v2 v3 v4 h0)) d0
theorem red_expr_unary_op_void (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value)
     :
    Open cfg need (.expr v0 v1 (F.expr_unary_op_2_2 (F.unary_op_void_0) v2) (F.out_ter_2 v0 (F.undef_0))) :=
  leaf (Applies.useFamily08 (Family08.red_expr_unary_op_void v0 v1 v2))
theorem red_expr_typeof (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_expr) (v3 : E .t_out) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 v2 v3)) (d1 : Open cfg need (.expr v0 v1 (F.expr_typeof_1_1 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.expr_unary_op_2 (F.unary_op_typeof_0) v2) v4) :=
  two (Applies.useFamily08 (Family08.red_expr_typeof v0 v1 v2 v3 v4)) d0 d1
theorem red_expr_typeof_1_value (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.expr_typeof_2_1 (F.ret_2 v1 v3)) v4)) :
    Open cfg need (.expr v0 v2 (F.expr_typeof_1_1 (F.out_ter_2 v1 v3)) v4) :=
  one (Applies.useFamily08 (Family08.red_expr_typeof_1_value v0 v1 v2 v3 v4)) d0
theorem red_expr_typeof_1_ref_unresolvable (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_ref) (v3 : E .t_execution_ctx)
    (h0 : (holds (F.ref_is_unresolvable_1 v2))) :
    Open cfg need (.expr v0 v3 (F.expr_typeof_1_1 (F.out_ter_2 v1 v2)) (F.out_ter_2 v1 (F.lit33))) :=
  leaf (Applies.useFamily08 (Family08.red_expr_typeof_1_ref_unresolvable v0 v1 v2 v3 h0))
theorem red_expr_typeof_1_ref_resolvable (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_ref) (v4 : E (.reply .t_value)) (v5 : E .t_out)
    (h0 : (¬ (holds (F.ref_is_unresolvable_1 v3)))) (d0 : Open cfg need (.spec v1 v2 (F.spec_get_value_1 v3) v4)) (d1 : Open cfg need (.expr v1 v2 (F.expr_typeof_2_1 v4) v5)) :
    Open cfg need (.expr v0 v2 (F.expr_typeof_1_1 (F.out_ter_2 v1 v3)) v5) :=
  two (Applies.useFamily08 (Family08.red_expr_typeof_1_ref_resolvable v0 v1 v2 v3 v4 v5 h0)) d0 d1
theorem red_expr_typeof_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_string) (v3 : E .t_execution_ctx) (v4 : E .t_value)
    (h0 : (v2 = (F.typeof_value_2 v1 v4))) :
    Open cfg need (.expr v0 v3 (F.expr_typeof_2_1 (F.ret_2 v1 v4)) (F.out_ter_2 v1 v2)) :=
  leaf (Applies.useFamily08 (Family08.red_expr_typeof_2 v0 v1 v2 v3 v4 h0))
theorem red_expr_unary_op_add (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_number_1 v2) v3)) :
    Open cfg need (.expr v0 v1 (F.expr_unary_op_2_2 (F.unary_op_add_0) v2) v3) :=
  one (Applies.useFamily08 (Family08.red_expr_unary_op_add v0 v1 v2 v3)) d0
theorem red_expr_unary_op_neg (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_number_1 v2) v3)) (d1 : Open cfg need (.expr v0 v1 (F.expr_unary_op_neg_1_1 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.expr_unary_op_2_2 (F.unary_op_neg_0) v2) v4) :=
  two (Applies.useFamily08 (Family08.red_expr_unary_op_neg v0 v1 v2 v3 v4)) d0 d1
theorem red_expr_unary_op_neg_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_number)
     :
    Open cfg need (.expr v0 v2 (F.expr_unary_op_neg_1_1 (F.out_ter_2 v1 v3)) (F.out_ter_2 v1 (F.JsNumber_neg_1 v3))) :=
  leaf (Applies.useFamily08 (Family08.red_expr_unary_op_neg_1 v0 v1 v2 v3))
theorem red_expr_unary_op_bitwise_not (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.reply .t_int)) (v4 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_to_int32_1 v2) v3)) (d1 : Open cfg need (.expr v0 v1 (F.expr_unary_op_bitwise_not_1_1 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.expr_unary_op_2_2 (F.unary_op_bitwise_not_0) v2) v4) :=
  two (Applies.useFamily08 (Family08.red_expr_unary_op_bitwise_not v0 v1 v2 v3 v4)) d0 d1
theorem red_expr_unary_op_bitwise_not_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_int) (v4 : E .t_number)
    (h0 : (v4 = (F.JsNumber_of_int_1 (F.JsNumber_int32_bitwise_not_1 v3)))) :
    Open cfg need (.expr v0 v2 (F.expr_unary_op_bitwise_not_1_1 (F.ret_2 v1 v3)) (F.out_ter_2 v1 v4)) :=
  leaf (Applies.useFamily09 (Family09.red_expr_unary_op_bitwise_not_1 v0 v1 v2 v3 v4 h0))
theorem red_expr_unary_op_not (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_boolean_1 v2) v3)) (d1 : Open cfg need (.expr v0 v1 (F.expr_unary_op_not_1_1 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.expr_unary_op_2_2 (F.unary_op_not_0) v2) v4) :=
  two (Applies.useFamily09 (Family09.red_expr_unary_op_not v0 v1 v2 v3 v4)) d0 d1
theorem red_expr_unary_op_not_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_bool)
     :
    Open cfg need (.expr v0 v2 (F.expr_unary_op_not_1_1 (F.out_ter_2 v1 v3)) (F.out_ter_2 v1 (F.neg_1 v3))) :=
  leaf (Applies.useFamily09 (Family09.red_expr_unary_op_not_1 v0 v1 v2 v3))
theorem red_expr_binary_op (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_binary_op) (v3 : E .t_expr) (v4 : E .t_expr) (v5 : E (.reply .t_value)) (v6 : E .t_out)
    (h0 : (holds (F.regular_binary_op_1 v2))) (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1 v3) v5)) (d1 : Open cfg need (.expr v0 v1 (F.expr_binary_op_1_3 v2 v5 v4) v6)) :
    Open cfg need (.expr v0 v1 (F.expr_binary_op_3 v3 v2 v4) v6) :=
  two (Applies.useFamily09 (Family09.red_expr_binary_op v0 v1 v2 v3 v4 v5 v6 h0)) d0 d1
theorem red_expr_binary_op_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_binary_op) (v4 : E .t_value) (v5 : E .t_expr) (v6 : E (.reply .t_value)) (v7 : E .t_out)
    (d0 : Open cfg need (.spec v1 v2 (F.spec_expr_get_value_1 v5) v6)) (d1 : Open cfg need (.expr v1 v2 (F.expr_binary_op_2_3 v3 v4 v6) v7)) :
    Open cfg need (.expr v0 v2 (F.expr_binary_op_1_3 v3 (F.ret_2 v1 v4) v5) v7) :=
  two (Applies.useFamily09 (Family09.red_expr_binary_op_1 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_expr_binary_op_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_binary_op) (v4 : E .t_value) (v5 : E .t_value) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.expr_binary_op_3_3 v3 v4 v5) v6)) :
    Open cfg need (.expr v0 v2 (F.expr_binary_op_2_3 v3 v4 (F.ret_2 v1 v5)) v6) :=
  one (Applies.useFamily09 (Family09.red_expr_binary_op_2 v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_expr_binary_op_add (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E (.reply (.pair .t_value .t_value))) (v5 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_convert_twice_2 (F.spec_to_primitive_auto_1 v2) (F.spec_to_primitive_auto_1 v3)) v4)) (d1 : Open cfg need (.expr v0 v1 (F.expr_binary_op_add_1_1 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.expr_binary_op_3_3 (F.binary_op_add_0) v2 v3) v5) :=
  two (Applies.useFamily09 (Family09.red_expr_binary_op_add v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_expr_binary_op_add_1_string (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_value) (v5 : E (.reply (.pair .t_value .t_value))) (v6 : E .t_out)
    (h0 : (((F.type_of_1 v3) = (F.type_string_0)) ∨ ((F.type_of_1 v4) = (F.type_string_0)))) (d0 : Open cfg need (.spec v1 v2 (F.spec_convert_twice_2 (F.spec_to_string_1 v3) (F.spec_to_string_1 v4)) v5)) (d1 : Open cfg need (.expr v1 v2 (F.expr_binary_op_add_string_1_1 v5) v6)) :
    Open cfg need (.expr v0 v2 (F.expr_binary_op_add_1_1 (F.ret_2 v1 (F.sym42 v3 v4))) v6) :=
  two (Applies.useFamily09 (Family09.red_expr_binary_op_add_1_string v0 v1 v2 v3 v4 v5 v6 h0)) d0 d1
theorem red_expr_binary_op_add_string_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_string) (v4 : E .t_string) (v5 : E .t_string)
    (h0 : (v5 = (F.String_append_2 v3 v4))) :
    Open cfg need (.expr v0 v2 (F.expr_binary_op_add_string_1_1 (F.ret_2 v1 (F.sym42 (F.value_prim_1 v3) (F.value_prim_1 v4)))) (F.out_ter_2 v1 v5)) :=
  leaf (Applies.useFamily09 (Family09.red_expr_binary_op_add_string_1 v0 v1 v2 v3 v4 v5 h0))
theorem red_expr_binary_op_add_1_number (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_value) (v5 : E (.reply (.pair .t_value .t_value))) (v6 : E .t_out)
    (h0 : (¬ (((F.type_of_1 v3) = (F.type_string_0)) ∨ ((F.type_of_1 v4) = (F.type_string_0))))) (d0 : Open cfg need (.spec v1 v2 (F.spec_convert_twice_2 (F.spec_to_number_1 v3) (F.spec_to_number_1 v4)) v5)) (d1 : Open cfg need (.expr v1 v2 (F.expr_puremath_op_1_2 (F.JsNumber_add_0) v5) v6)) :
    Open cfg need (.expr v0 v2 (F.expr_binary_op_add_1_1 (F.ret_2 v1 (F.sym42 v3 v4))) v6) :=
  two (Applies.useFamily09 (Family09.red_expr_binary_op_add_1_number v0 v1 v2 v3 v4 v5 v6 h0)) d0 d1
theorem red_expr_puremath_op (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_binary_op) (v3 : E .t_math) (v4 : E .t_value) (v5 : E .t_value) (v6 : E (.reply (.pair .t_value .t_value))) (v7 : E .t_out)
    (h0 : (holds (F.puremath_op_2 v2 v3))) (d0 : Open cfg need (.spec v0 v1 (F.spec_convert_twice_2 (F.spec_to_number_1 v4) (F.spec_to_number_1 v5)) v6)) (d1 : Open cfg need (.expr v0 v1 (F.expr_puremath_op_1_2 v3 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.expr_binary_op_3_3 v2 v4 v5) v7) :=
  two (Applies.useFamily09 (Family09.red_expr_puremath_op v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0 d1
theorem red_expr_puremath_op_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_math) (v4 : E .t_number) (v5 : E .t_number) (v6 : E .t_number)
    (h0 : (v4 = (F.apply_3 v3 v5 v6))) :
    Open cfg need (.expr v0 v2 (F.expr_puremath_op_1_2 v3 (F.ret_2 v1 (F.sym42 (F.value_prim_1 v5) (F.value_prim_1 v6)))) (F.out_ter_2 v1 v4)) :=
  leaf (Applies.useFamily09 (Family09.red_expr_puremath_op_1 v0 v1 v2 v3 v4 v5 v6 h0))
theorem red_expr_shift_op (v0 : E .t_bool) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_binary_op) (v4 : E .t_bits) (v5 : E .t_specfn) (v6 : E .t_value) (v7 : E .t_value) (v8 : E (.reply .t_int)) (v9 : E .t_out)
    (h0 : (holds (F.shift_op_3 v3 v0 v4))) (h1 : (v5 = (choose (holds v0) (F.spec_to_uint32_0) (F.spec_to_int32_0)))) (d0 : Open cfg need (.spec v1 v2 (F.alt1 v5 v6) v8)) (d1 : Open cfg need (.expr v1 v2 (F.expr_shift_op_1_3 v4 v8 v7) v9)) :
    Open cfg need (.expr v1 v2 (F.expr_binary_op_3_3 v3 v6 v7) v9) :=
  two (Applies.useFamily09 (Family09.red_expr_shift_op v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0 h1)) d0 d1
theorem red_expr_shift_op_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_bits) (v4 : E .t_int) (v5 : E .t_value) (v6 : E (.reply .t_int)) (v7 : E .t_out)
    (d0 : Open cfg need (.spec v1 v2 (F.spec_to_uint32_1 v5) v6)) (d1 : Open cfg need (.expr v1 v2 (F.expr_shift_op_2_3 v3 v4 v6) v7)) :
    Open cfg need (.expr v0 v2 (F.expr_shift_op_1_3 v3 (F.ret_2 v1 v4) v5) v7) :=
  two (Applies.useFamily09 (Family09.red_expr_shift_op_1 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_expr_shift_op_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_int) (v4 : E .t_int) (v5 : E .t_bits) (v6 : E .t_number)
    (h0 : (v6 = (F.JsNumber_of_int_1 (F.alt2 v5 v3 (F.JsNumber_modulo_32_1 v4))))) :
    Open cfg need (.expr v0 v2 (F.expr_shift_op_2_3 v5 v3 (F.ret_2 v1 v4)) (F.out_ter_2 v1 v6)) :=
  leaf (Applies.useFamily09 (Family09.red_expr_shift_op_2 v0 v1 v2 v3 v4 v5 v6 h0))
theorem red_expr_inequality_op (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_binary_op) (v5 : E .t_bool) (v6 : E .t_bool) (v7 : E .t_out)
    (h0 : (holds (F.inequality_op_3 v4 v5 v6))) (d0 : Open cfg need (.expr v0 v1 (F.expr_inequality_op_1_4 v5 v6 v2 v3) v7)) :
    Open cfg need (.expr v0 v1 (F.expr_binary_op_3_3 v4 v2 v3) v7) :=
  one (Applies.useFamily09 (Family09.red_expr_inequality_op v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_expr_inequality_op_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_bool) (v5 : E .t_bool) (v6 : E (.reply (.pair .t_value .t_value))) (v7 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_convert_twice_2 (F.spec_to_primitive_auto_1 v2) (F.spec_to_primitive_auto_1 v3)) v6)) (d1 : Open cfg need (.expr v0 v1 (F.expr_inequality_op_2_3 v4 v5 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.expr_inequality_op_1_4 v4 v5 v2 v3) v7) :=
  two (Applies.useFamily09 (Family09.red_expr_inequality_op_1 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_expr_inequality_op_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_prim) (v4 : E .t_prim) (v5 : E .t_prim) (v6 : E .t_prim) (v7 : E .t_prim) (v8 : E .t_prim) (v9 : E .t_bool) (v10 : E .t_bool)
    (h0 : ((F.sym42 v5 v6) = (choose (holds v9) (F.sym42 v4 v3) (F.sym42 v3 v4)))) (h1 : (v7 = (F.inequality_test_primitive_2 v5 v6))) (h2 : (v8 = (choose (α := E .t_prim) (v7 = (F.prim_undef_0)) (F.false_0) (choose (α := E .t_prim) ((v10 = (F.true_0)) ∧ (v7 = (F.true_0))) (F.false_0) (choose (α := E .t_prim) ((v10 = (F.true_0)) ∧ (v7 = (F.false_0))) (F.true_0) v7))))) :
    Open cfg need (.expr v0 v2 (F.expr_inequality_op_2_3 v9 v10 (F.ret_2 v1 (F.sym42 (F.value_prim_1 v3) (F.value_prim_1 v4)))) (F.out_ter_2 v1 v8)) :=
  leaf (Applies.useFamily09 (Family09.red_expr_inequality_op_2 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 h0 h1 h2))
theorem red_expr_binary_op_instanceof_non_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_out)
    (h0 : ((F.type_of_1 v3) ≠ (F.type_object_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4)) :
    Open cfg need (.expr v0 v1 (F.expr_binary_op_3_3 (F.binary_op_instanceof_0) v2 v3) v4) :=
  one (Applies.useFamily09 (Family09.red_expr_binary_op_instanceof_non_object v0 v1 v2 v3 v4 h0)) d0
theorem red_expr_binary_op_instanceof_non_instance (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_object_loc) (v4 : E .t_out)
    (h0 : (holds (F.object_method_4 (F.object_has_instance__0) v0 v3 (F.None_0)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4)) :
    Open cfg need (.expr v0 v1 (F.expr_binary_op_3_3 (F.binary_op_instanceof_0) v2 (F.value_object_1 v3)) v4) :=
  one (Applies.useFamily09 (Family09.red_expr_binary_op_instanceof_non_instance v0 v1 v2 v3 v4 h0)) d0
theorem red_expr_binary_op_instanceof_normal (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_object_loc) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_has_instance_2 v3 v2) v4)) :
    Open cfg need (.expr v0 v1 (F.expr_binary_op_3_3 (F.binary_op_instanceof_0) v2 (F.value_object_1 v3)) v4) :=
  one (Applies.useFamily09 (Family09.red_expr_binary_op_instanceof_normal v0 v1 v2 v3 v4)) d0
theorem red_expr_binary_op_in_non_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_out)
    (h0 : ((F.type_of_1 v3) ≠ (F.type_object_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4)) :
    Open cfg need (.expr v0 v1 (F.expr_binary_op_3_3 (F.binary_op_in_0) v2 v3) v4) :=
  one (Applies.useFamily09 (Family09.red_expr_binary_op_in_non_object v0 v1 v2 v3 v4 h0)) d0
theorem red_expr_binary_op_in_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_object_loc) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_string_1 v2) v4)) (d1 : Open cfg need (.expr v0 v1 (F.expr_binary_op_in_1_2 v3 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.expr_binary_op_3_3 (F.binary_op_in_0) v2 (F.value_object_1 v3)) v5) :=
  two (Applies.useFamily09 (Family09.red_expr_binary_op_in_object v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_expr_binary_op_in_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_has_prop_2 v3 v4) v5)) :
    Open cfg need (.expr v0 v2 (F.expr_binary_op_in_1_2 v3 (F.out_ter_2 v1 v4)) v5) :=
  one (Applies.useFamily09 (Family09.red_expr_binary_op_in_1 v0 v1 v2 v3 v4 v5)) d0
theorem red_expr_binary_op_equal (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_equal_2 v2 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.expr_binary_op_3_3 (F.binary_op_equal_0) v2 v3) v4) :=
  one (Applies.useFamily10 (Family10.red_expr_binary_op_equal v0 v1 v2 v3 v4)) d0
theorem red_expr_binary_op_disequal (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_equal_2 v2 v3) v4)) (d1 : Open cfg need (.expr v0 v1 (F.expr_binary_op_disequal_1_1 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.expr_binary_op_3_3 (F.binary_op_disequal_0) v2 v3) v5) :=
  two (Applies.useFamily10 (Family10.red_expr_binary_op_disequal v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_expr_binary_op_disequal_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_bool)
     :
    Open cfg need (.expr v0 v2 (F.expr_binary_op_disequal_1_1 (F.out_ter_2 v1 v3)) (F.out_ter_2 v1 (F.negb_1 v3))) :=
  leaf (Applies.useFamily10 (Family10.red_expr_binary_op_disequal_1 v0 v1 v2 v3))
theorem red_spec_equal (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_type) (v5 : E .t_type) (v6 : E .t_out)
    (h0 : (v4 = (F.type_of_1 v2))) (h1 : (v5 = (F.type_of_1 v3))) (d0 : Open cfg need (.expr v0 v1 (F.spec_equal_1_4 v4 v5 v2 v3) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_equal_2 v2 v3) v6) :=
  one (Applies.useFamily10 (Family10.red_spec_equal v0 v1 v2 v3 v4 v5 v6 h0 h1)) d0
theorem red_spec_equal_1_same_type (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_type) (v5 : E .t_bool)
    (h0 : (v5 = (F.equality_test_for_same_type_3 v4 v2 v3))) :
    Open cfg need (.expr v0 v1 (F.spec_equal_1_4 v4 v4 v2 v3) (F.out_ter_2 v0 v5)) :=
  leaf (Applies.useFamily10 (Family10.red_spec_equal_1_same_type v0 v1 v2 v3 v4 v5 h0))
theorem red_spec_equal_1_diff_type (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_type) (v5 : E .t_type) (v6 : E .t_ext_expr) (v7 : E .t_out)
    (h0 : (v6 = (choose ((v4 = (F.type_null_0)) ∧ (v5 = (F.type_undef_0))) (F.spec_equal_2_1 (F.true_0)) (choose ((v4 = (F.type_undef_0)) ∧ (v5 = (F.type_null_0))) (F.spec_equal_2_1 (F.true_0)) (choose ((v4 = (F.type_number_0)) ∧ (v5 = (F.type_string_0))) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0)))))))))))) (h1 : (v4 ≠ v5)) (d0 : Open cfg need (.expr v0 v1 v6 v7)) :
    Open cfg need (.expr v0 v1 (F.spec_equal_1_4 v4 v5 v2 v3) v7) :=
  one (Applies.useFamily10 (Family10.red_spec_equal_1_diff_type v0 v1 v2 v3 v4 v5 v6 v7 h0 h1)) d0
theorem red_spec_equal_2_return (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_bool)
     :
    Open cfg need (.expr v0 v1 (F.spec_equal_2_1 v2) (F.out_ter_2 v0 v2)) :=
  leaf (Applies.useFamily10 (Family10.red_spec_equal_2_return v0 v1 v2))
theorem red_spec_equal_3_convert_and_recurse (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_conv) (v5 : E .t_out) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.alt0 v4 v3) v5)) (d1 : Open cfg need (.expr v0 v1 (F.spec_equal_4_2 v2 v5) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_equal_3_3 v2 v4 v3) v6) :=
  two (Applies.useFamily10 (Family10.red_spec_equal_3_convert_and_recurse v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_equal_4_recurse (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_value) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_equal_2 v3 v4) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_equal_4_2 v3 (F.out_ter_2 v1 v4)) v5) :=
  one (Applies.useFamily10 (Family10.red_spec_equal_4_recurse v0 v1 v2 v3 v4 v5)) d0
theorem red_expr_binary_op_strict_equal (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_bool)
    (h0 : (v4 = (F.strict_equality_test_2 v2 v3))) :
    Open cfg need (.expr v0 v1 (F.expr_binary_op_3_3 (F.binary_op_strict_equal_0) v2 v3) (F.out_ter_2 v0 v4)) :=
  leaf (Applies.useFamily10 (Family10.red_expr_binary_op_strict_equal v0 v1 v2 v3 v4 h0))
theorem red_expr_binary_op_strict_disequal (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_bool)
    (h0 : (v4 = (F.negb_1 (F.strict_equality_test_2 v2 v3)))) :
    Open cfg need (.expr v0 v1 (F.expr_binary_op_3_3 (F.binary_op_strict_disequal_0) v2 v3) (F.out_ter_2 v0 v4)) :=
  leaf (Applies.useFamily10 (Family10.red_expr_binary_op_strict_disequal v0 v1 v2 v3 v4 h0))
theorem red_expr_bitwise_op (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_binary_op) (v3 : E .t_bits) (v4 : E .t_value) (v5 : E .t_value) (v6 : E (.reply .t_int)) (v7 : E .t_out)
    (h0 : (holds (F.bitwise_op_2 v2 v3))) (d0 : Open cfg need (.spec v0 v1 (F.spec_to_int32_1 v4) v6)) (d1 : Open cfg need (.expr v0 v1 (F.expr_bitwise_op_1_3 v3 v6 v5) v7)) :
    Open cfg need (.expr v0 v1 (F.expr_binary_op_3_3 v2 v4 v5) v7) :=
  two (Applies.useFamily10 (Family10.red_expr_bitwise_op v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0 d1
theorem red_expr_bitwise_op_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_bits) (v4 : E .t_int) (v5 : E .t_value) (v6 : E (.reply .t_int)) (v7 : E .t_out)
    (d0 : Open cfg need (.spec v1 v2 (F.spec_to_int32_1 v5) v6)) (d1 : Open cfg need (.expr v1 v2 (F.expr_bitwise_op_2_3 v3 v4 v6) v7)) :
    Open cfg need (.expr v0 v2 (F.expr_bitwise_op_1_3 v3 (F.ret_2 v1 v4) v5) v7) :=
  two (Applies.useFamily10 (Family10.red_expr_bitwise_op_1 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_expr_bitwise_op_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_bits) (v4 : E .t_int) (v5 : E .t_int) (v6 : E .t_number)
    (h0 : (v6 = (F.JsNumber_of_int_1 (F.alt2 v3 v4 v5)))) :
    Open cfg need (.expr v0 v2 (F.expr_bitwise_op_2_3 v3 v4 (F.ret_2 v1 v5)) (F.out_ter_2 v1 v6)) :=
  leaf (Applies.useFamily10 (Family10.red_expr_bitwise_op_2 v0 v1 v2 v3 v4 v5 v6 h0))
theorem red_expr_binary_op_lazy (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_binary_op) (v3 : E .t_bool) (v4 : E .t_expr) (v5 : E .t_expr) (v6 : E (.reply .t_value)) (v7 : E .t_out)
    (h0 : (holds (F.lazy_op_2 v2 v3))) (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1 v4) v6)) (d1 : Open cfg need (.expr v0 v1 (F.expr_lazy_op_1_3 v3 v6 v5) v7)) :
    Open cfg need (.expr v0 v1 (F.expr_binary_op_3 v4 v2 v5) v7) :=
  two (Applies.useFamily10 (Family10.red_expr_binary_op_lazy v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0 d1
theorem red_expr_lazy_op_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_bool) (v4 : E .t_expr) (v5 : E .t_value) (v6 : E .t_out) (v7 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_to_boolean_1 v5) v6)) (d1 : Open cfg need (.expr v1 v2 (F.expr_lazy_op_2_4 v3 v5 v6 v4) v7)) :
    Open cfg need (.expr v0 v2 (F.expr_lazy_op_1_3 v3 (F.ret_2 v1 v5) v4) v7) :=
  two (Applies.useFamily10 (Family10.red_expr_lazy_op_1 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_expr_lazy_op_2_first (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_bool) (v4 : E .t_bool) (v5 : E .t_expr) (v6 : E .t_value)
    (h0 : (v4 = v3)) :
    Open cfg need (.expr v0 v2 (F.expr_lazy_op_2_4 v3 v6 (F.out_ter_2 v1 v4) v5) (F.out_ter_2 v1 v6)) :=
  leaf (Applies.useFamily10 (Family10.red_expr_lazy_op_2_first v0 v1 v2 v3 v4 v5 v6 h0))
theorem red_expr_lazy_op_2_second (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_bool) (v5 : E .t_bool) (v6 : E .t_expr) (v7 : E (.reply .t_value)) (v8 : E .t_out)
    (h0 : (v5 ≠ v4)) (d0 : Open cfg need (.spec v1 v2 (F.spec_expr_get_value_1 v6) v7)) (d1 : Open cfg need (.expr v1 v2 (F.expr_lazy_op_2_1_1 v7) v8)) :
    Open cfg need (.expr v0 v2 (F.expr_lazy_op_2_4 v4 v3 (F.out_ter_2 v1 v5) v6) v8) :=
  two (Applies.useFamily10 (Family10.red_expr_lazy_op_2_second v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0 d1
theorem red_expr_lazy_op_2_second_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value)
     :
    Open cfg need (.expr v0 v2 (F.expr_lazy_op_2_1_1 (F.ret_2 v1 v3)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily10 (Family10.red_expr_lazy_op_2_second_1 v0 v1 v2 v3))
theorem red_expr_conditional (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_expr) (v3 : E .t_expr) (v4 : E .t_expr) (v5 : E (.reply .t_value)) (v6 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v2) v5)) (d1 : Open cfg need (.expr v0 v1 (F.expr_conditional_1_3 v5 v3 v4) v6)) :
    Open cfg need (.expr v0 v1 (F.expr_conditional_3 v2 v3 v4) v6) :=
  two (Applies.useFamily10 (Family10.red_expr_conditional v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_expr_conditional_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_expr) (v4 : E .t_bool) (v5 : E .t_expr) (v6 : E .t_expr) (v7 : E (.reply .t_value)) (v8 : E .t_out)
    (h0 : (v3 = (choose (v4 = (F.true_0)) v5 v6))) (d0 : Open cfg need (.spec v1 v2 (F.spec_expr_get_value_1 v3) v7)) (d1 : Open cfg need (.expr v1 v2 (F.expr_conditional_2_1 v7) v8)) :
    Open cfg need (.expr v0 v2 (F.expr_conditional_1_3 (F.vret_2 v1 v4) v5 v6) v8) :=
  two (Applies.useFamily10 (Family10.red_expr_conditional_1 v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0 d1
theorem red_expr_conditional_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value)
     :
    Open cfg need (.expr v0 v2 (F.expr_conditional_2_1 (F.ret_2 v1 v3)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily10 (Family10.red_expr_conditional_2 v0 v1 v2 v3))
theorem red_expr_assign (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.opt .t_binary_op)) (v3 : E .t_expr) (v4 : E .t_expr) (v5 : E .t_out) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 v3 v6)) (d1 : Open cfg need (.expr v0 v1 (F.expr_assign_1_3 v6 v2 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.expr_assign_3 v3 v2 v4) v5) :=
  two (Applies.useFamily10 (Family10.red_expr_assign v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_expr_assign_1_simple (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue) (v4 : E .t_expr) (v5 : E (.reply .t_value)) (v6 : E .t_out)
    (d0 : Open cfg need (.spec v1 v2 (F.spec_expr_get_value_1 v4) v5)) (d1 : Open cfg need (.expr v1 v2 (F.expr_assign_4_2 v3 v5) v6)) :
    Open cfg need (.expr v0 v2 (F.expr_assign_1_3 (F.out_ter_2 v1 v3) (F.None_0) v4) v6) :=
  two (Applies.useFamily10 (Family10.red_expr_assign_1_simple v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_expr_assign_1_compound (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue) (v4 : E .t_binary_op) (v5 : E .t_expr) (v6 : E (.reply .t_value)) (v7 : E .t_out)
    (d0 : Open cfg need (.spec v1 v2 (F.spec_get_value_1 v3) v6)) (d1 : Open cfg need (.expr v1 v2 (F.expr_assign_2_4 v3 v6 v4 v5) v7)) :
    Open cfg need (.expr v0 v2 (F.expr_assign_1_3 (F.out_ter_2 v1 v3) (F.Some_1 v4) v5) v7) :=
  two (Applies.useFamily11 (Family11.red_expr_assign_1_compound v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_expr_assign_2_compound_get_value (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue) (v4 : E .t_binary_op) (v5 : E .t_value) (v6 : E .t_expr) (v7 : E (.reply .t_value)) (v8 : E .t_out)
    (d0 : Open cfg need (.spec v1 v2 (F.spec_expr_get_value_1 v6) v7)) (d1 : Open cfg need (.expr v1 v2 (F.expr_assign_3_4 v3 v5 v4 v7) v8)) :
    Open cfg need (.expr v0 v2 (F.expr_assign_2_4 v3 (F.ret_2 v1 v5) v4 v6) v8) :=
  two (Applies.useFamily11 (Family11.red_expr_assign_2_compound_get_value v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_expr_assign_3_compound_op (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue) (v4 : E .t_binary_op) (v5 : E .t_value) (v6 : E .t_value) (v7 : E .t_out) (v8 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.expr_binary_op_3_3 v4 v5 v6) v7)) (d1 : Open cfg need (.expr v1 v2 (F.expr_assign_3'_2 v3 v7) v8)) :
    Open cfg need (.expr v0 v2 (F.expr_assign_3_4 v3 v5 v4 (F.ret_2 v1 v6)) v8) :=
  two (Applies.useFamily11 (Family11.red_expr_assign_3_compound_op v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_expr_assign_3' (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_resvalue) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.expr_assign_4_2 v4 (F.ret_2 v1 v3)) v5)) :
    Open cfg need (.expr v0 v2 (F.expr_assign_3'_2 v4 (F.out_ter_2 v1 v3)) v5) :=
  one (Applies.useFamily11 (Family11.red_expr_assign_3' v0 v1 v2 v3 v4 v5)) d0
theorem red_expr_assign_4_put_value (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue) (v4 : E .t_value) (v5 : E .t_out) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_put_value_2 v3 v4) v5)) (d1 : Open cfg need (.expr v1 v2 (F.expr_assign_5_2 v4 v5) v6)) :
    Open cfg need (.expr v0 v2 (F.expr_assign_4_2 v3 (F.ret_2 v1 v4)) v6) :=
  two (Applies.useFamily11 (Family11.red_expr_assign_4_put_value v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_expr_assign_5_return (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue) (v4 : E .t_value)
     :
    Open cfg need (.expr v0 v2 (F.expr_assign_5_2 v4 (F.out_ter_2 v1 v3)) (F.out_ter_2 v1 v4)) :=
  leaf (Applies.useFamily11 (Family11.red_expr_assign_5_return v0 v1 v2 v3 v4))
theorem red_expr_binary_op_coma (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value)
     :
    Open cfg need (.expr v0 v1 (F.expr_binary_op_3_3 (F.binary_op_coma_0) v2 v3) (F.out_ter_2 v0 v3)) :=
  leaf (Applies.useFamily11 (Family11.red_expr_binary_op_coma v0 v1 v2 v3))
theorem red_spec_returns (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_out)
     :
    Open cfg need (.expr v0 v1 (F.spec_returns_1 v2) v2) :=
  leaf (Applies.useFamily11 (Family11.red_spec_returns v0 v1 v2))
theorem red_spec_prim_new_object_bool (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_bool) (v3 : E .t_state) (v4 : E .t_object_loc)
    (h0 : ((F.sym42 v4 v3) = (F.object_alloc_2 v0 (F.object_with_primitive_value_2 (F.object_new_2 (F.prealloc_bool_proto_0) (F.lit8)) v2)))) :
    Open cfg need (.expr v0 v1 (F.spec_prim_new_object_1 (F.prim_bool_1 v2)) (F.out_ter_2 v3 v4)) :=
  leaf (Applies.useFamily11 (Family11.red_spec_prim_new_object_bool v0 v1 v2 v3 v4 h0))
theorem red_spec_prim_new_object_number (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_number) (v3 : E .t_state) (v4 : E .t_object_loc)
    (h0 : ((F.sym42 v4 v3) = (F.object_alloc_2 v0 (F.object_with_primitive_value_2 (F.object_new_2 (F.prealloc_number_proto_0) (F.lit11)) v2)))) :
    Open cfg need (.expr v0 v1 (F.spec_prim_new_object_1 (F.prim_number_1 v2)) (F.out_ter_2 v3 v4)) :=
  leaf (Applies.useFamily11 (Family11.red_spec_prim_new_object_number v0 v1 v2 v3 v4 h0))
theorem red_spec_prim_new_object_string (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_string) (v3 : E .t_state) (v4 : E .t_state) (v5 : E .t_object_loc)
    (h0 : ((F.sym42 v5 v3) = (F.object_alloc_2 v0 (F.object_with_primitive_value_2 (F.object_with_get_own_property_2 (F.object_new_2 (F.prealloc_string_proto_0) (F.lit13)) (F.builtin_get_own_prop_string_0)) v2)))) (h1 : (holds (F.object_set_property_5 v3 v5 (F.lit27) (F.attributes_data_intro_constant_1 (F.JsNumber_of_int_1 (F.String_length_1 v2))) v4))) :
    Open cfg need (.expr v0 v1 (F.spec_prim_new_object_1 (F.prim_string_1 v2)) (F.out_ter_2 v4 v5)) :=
  leaf (Applies.useFamily11 (Family11.red_spec_prim_new_object_string v0 v1 v2 v3 v4 v5 h0 h1))
theorem red_spec_to_primitive_pref_prim (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_prim) (v3 : E (.opt .t_preftype))
     :
    Open cfg need (.expr v0 v1 (F.spec_to_primitive_2 (F.value_prim_1 v2) v3) (F.out_ter_2 v0 v2)) :=
  leaf (Applies.useFamily11 (Family11.red_spec_to_primitive_pref_prim v0 v1 v2 v3))
theorem red_spec_to_primitive_pref_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.opt .t_preftype)) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_default_value_2 v2 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_to_primitive_2 (F.value_object_1 v2) v3) v4) :=
  one (Applies.useFamily11 (Family11.red_spec_to_primitive_pref_object v0 v1 v2 v3 v4)) d0
theorem red_spec_to_boolean (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_bool)
    (h0 : (v3 = (F.convert_value_to_boolean_1 v2))) :
    Open cfg need (.expr v0 v1 (F.spec_to_boolean_1 v2) (F.out_ter_2 v0 v3)) :=
  leaf (Applies.useFamily11 (Family11.red_spec_to_boolean v0 v1 v2 v3 h0))
theorem red_spec_to_number_prim (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_prim) (v3 : E .t_number)
    (h0 : (v3 = (F.convert_prim_to_number_1 v2))) :
    Open cfg need (.expr v0 v1 (F.spec_to_number_1 (F.value_prim_1 v2)) (F.out_ter_2 v0 v3)) :=
  leaf (Applies.useFamily11 (Family11.red_spec_to_number_prim v0 v1 v2 v3 h0))
theorem red_spec_to_number_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_out) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_primitive_2 (F.value_object_1 v2) (F.Some_1 (F.preftype_number_0))) v3)) (d1 : Open cfg need (.expr v0 v1 (F.spec_to_number_1_1 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_to_number_1 (F.value_object_1 v2)) v4) :=
  two (Applies.useFamily11 (Family11.red_spec_to_number_object v0 v1 v2 v3 v4)) d0 d1
theorem red_spec_to_number_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_prim) (v4 : E .t_number)
    (h0 : (v4 = (F.convert_prim_to_number_1 v3))) :
    Open cfg need (.expr v0 v2 (F.spec_to_number_1_1 (F.out_ter_2 v1 v3)) (F.out_ter_2 v1 v4)) :=
  leaf (Applies.useFamily11 (Family11.red_spec_to_number_1 v0 v1 v2 v3 v4 h0))
theorem red_spec_to_integer (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_number_1 v2) v3)) (d1 : Open cfg need (.expr v0 v1 (F.spec_to_integer_1_1 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_to_integer_1 v2) v4) :=
  two (Applies.useFamily11 (Family11.red_spec_to_integer v0 v1 v2 v3 v4)) d0 d1
theorem red_spec_to_integer_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_number) (v4 : E .t_number)
    (h0 : (v4 = (F.convert_number_to_integer_1 v3))) :
    Open cfg need (.expr v0 v2 (F.spec_to_integer_1_1 (F.out_ter_2 v1 v3)) (F.out_ter_2 v1 v4)) :=
  leaf (Applies.useFamily11 (Family11.red_spec_to_integer_1 v0 v1 v2 v3 v4 h0))
theorem red_spec_to_string_prim (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_prim) (v3 : E .t_string)
    (h0 : (v3 = (F.convert_prim_to_string_1 v2))) :
    Open cfg need (.expr v0 v1 (F.spec_to_string_1 (F.value_prim_1 v2)) (F.out_ter_2 v0 v3)) :=
  leaf (Applies.useFamily11 (Family11.red_spec_to_string_prim v0 v1 v2 v3 h0))
theorem red_spec_to_string_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_out) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_primitive_2 (F.value_object_1 v2) (F.Some_1 (F.preftype_string_0))) v3)) (d1 : Open cfg need (.expr v0 v1 (F.spec_to_string_1_1 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_to_string_1 (F.value_object_1 v2)) v4) :=
  two (Applies.useFamily11 (Family11.red_spec_to_string_object v0 v1 v2 v3 v4)) d0 d1
theorem red_spec_to_string_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_prim) (v4 : E .t_string)
    (h0 : (v4 = (F.convert_prim_to_string_1 v3))) :
    Open cfg need (.expr v0 v2 (F.spec_to_string_1_1 (F.out_ter_2 v1 v3)) (F.out_ter_2 v1 v4)) :=
  leaf (Applies.useFamily11 (Family11.red_spec_to_string_1 v0 v1 v2 v3 v4 h0))
theorem red_spec_to_object_undef_or_null (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out)
    (h0 : ((v2 = (F.prim_undef_0)) ∨ (v2 = (F.prim_null_0)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_to_object_1 v2) v3) :=
  one (Applies.useFamily11 (Family11.red_spec_to_object_undef_or_null v0 v1 v2 v3 h0)) d0
theorem red_spec_to_object_prim (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_prim) (v3 : E .t_out)
    (h0 : (¬ ((v2 = (F.prim_undef_0)) ∨ (v2 = (F.prim_null_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_prim_new_object_1 v2) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_to_object_1 (F.value_prim_1 v2)) v3) :=
  one (Applies.useFamily11 (Family11.red_spec_to_object_prim v0 v1 v2 v3 h0)) d0
theorem red_spec_to_object_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc)
     :
    Open cfg need (.expr v0 v1 (F.spec_to_object_1 (F.value_object_1 v2)) (F.out_ter_2 v0 v2)) :=
  leaf (Applies.useFamily12 (Family12.red_spec_to_object_object v0 v1 v2))
theorem red_spec_check_object_coercible_undef_or_null (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out)
    (h0 : ((v2 = (F.prim_undef_0)) ∨ (v2 = (F.prim_null_0)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_check_object_coercible_1 v2) v3) :=
  one (Applies.useFamily12 (Family12.red_spec_check_object_coercible_undef_or_null v0 v1 v2 v3 h0)) d0
theorem red_spec_check_object_coercible_return (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value)
    (h0 : (¬ ((v2 = (F.prim_undef_0)) ∨ (v2 = (F.prim_null_0))))) :
    Open cfg need (.expr v0 v1 (F.spec_check_object_coercible_1 v2) (F.out_void_1 v0)) :=
  leaf (Applies.useFamily12 (Family12.red_spec_check_object_coercible_return v0 v1 v2 h0))
theorem red_spec_object_get (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_builtin_get) (v5 : E .t_out)
    (h0 : (holds (F.object_method_4 (F.object_get__0) v0 v2 v4))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_get_1_4 v4 v2 v2 v3) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_object_get_2 v2 v3) v5) :=
  one (Applies.useFamily12 (Family12.red_spec_object_get v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_object_put (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_value) (v5 : E .t_bool) (v6 : E .t_builtin_put) (v7 : E .t_out)
    (h0 : (holds (F.object_method_4 (F.object_put__0) v0 v2 v6))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_put_1_6 v6 v2 v2 v3 v4 v5) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_object_put_4 v2 v3 v4 v5) v7) :=
  one (Applies.useFamily12 (Family12.red_spec_object_put v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_object_can_put (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_builtin_can_put) (v5 : E .t_out)
    (h0 : (holds (F.object_method_4 (F.object_can_put__0) v0 v2 v4))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_can_put_1_3 v4 v2 v3) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_object_can_put_2 v2 v3) v5) :=
  one (Applies.useFamily12 (Family12.red_spec_object_can_put v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_object_has_prop (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_builtin_has_prop) (v5 : E .t_out)
    (h0 : (holds (F.object_method_4 (F.object_has_prop__0) v0 v2 v4))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_has_prop_1_3 v4 v2 v3) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_object_has_prop_2 v2 v3) v5) :=
  one (Applies.useFamily12 (Family12.red_spec_object_has_prop v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_object_delete (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_bool) (v5 : E .t_builtin_delete) (v6 : E .t_out)
    (h0 : (holds (F.object_method_4 (F.object_delete__0) v0 v2 v5))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_delete_1_4 v5 v2 v3 v4) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_object_delete_3 v2 v3 v4) v6) :=
  one (Applies.useFamily12 (Family12.red_spec_object_delete v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_object_default_value (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.opt .t_preftype)) (v4 : E .t_builtin_default_value) (v5 : E .t_out)
    (h0 : (holds (F.object_method_4 (F.object_default_value__0) v0 v2 v4))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_default_value_1_3 v4 v2 v3) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_object_default_value_2 v2 v3) v5) :=
  one (Applies.useFamily12 (Family12.red_spec_object_default_value v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_object_define_own_prop (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_descriptor) (v5 : E .t_bool) (v6 : E .t_builtin_define_own_prop) (v7 : E .t_out)
    (h0 : (holds (F.object_method_4 (F.object_define_own_prop__0) v0 v2 v6))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_1_5 v6 v2 v3 v4 v5) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_4 v2 v3 v4 v5) v7) :=
  one (Applies.useFamily12 (Family12.red_spec_object_define_own_prop v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_object_has_instance (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E .t_builtin_has_instance) (v5 : E .t_out)
    (h0 : (holds (F.object_method_4 (F.object_has_instance__0) v0 v2 (F.Some_1 v4)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_has_instance_1_3 v4 v2 v3) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_object_has_instance_2 v2 v3) v5) :=
  one (Applies.useFamily12 (Family12.red_spec_object_has_instance v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_call) (v4 : E .t_value) (v5 : E (.seq .t_value)) (v6 : E .t_out)
    (h0 : (holds (F.object_method_4 (F.object_call__0) v0 v2 (F.Some_1 v3)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_1_4 v3 v2 v4 v5) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_call_3 v2 v4 v5) v6) :=
  one (Applies.useFamily12 (Family12.red_spec_call v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_constructor (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_construct) (v4 : E (.seq .t_value)) (v5 : E .t_out)
    (h0 : (holds (F.object_method_4 (F.object_construct__0) v0 v2 (F.Some_1 v3)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_construct_1_3 v3 v2 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_construct_2 v2 v4) v5) :=
  one (Applies.useFamily12 (Family12.red_spec_constructor v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_1_prealloc (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_prealloc) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E (.seq .t_value)) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 v2 v4 v5) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_call_1_4 (F.call_prealloc_1 v2) v3 v4 v5) v6) :=
  one (Applies.useFamily12 (Family12.red_spec_call_1_prealloc v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_spec_construct_1_prealloc (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_prealloc) (v3 : E .t_object_loc) (v4 : E (.seq .t_value)) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_construct_prealloc_2 v2 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_construct_1_3 (F.construct_prealloc_1 v2) v3 v4) v5) :=
  one (Applies.useFamily12 (Family12.red_spec_construct_1_prealloc v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_object_get_1_default (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E (.reply .t_full_descriptor)) (v6 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_object_get_prop_2 v3 v4) v5)) (d1 : Open cfg need (.expr v0 v1 (F.spec_object_get_2_2 v2 v5) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_object_get_1_4 (F.builtin_get_default_0) v2 v3 v4) v6) :=
  two (Applies.useFamily12 (Family12.red_spec_object_get_1_default v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_object_get_2_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value)
     :
    Open cfg need (.expr v0 v2 (F.spec_object_get_2_2 v3 (F.dret_2 v1 (F.full_descriptor_undef_0))) (F.out_ter_2 v1 (F.undef_0))) :=
  leaf (Applies.useFamily12 (Family12.red_spec_object_get_2_undef v0 v1 v2 v3))
theorem red_spec_object_get_2_data (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_attributes_data) (v5 : E .t_value)
    (h0 : (v5 = (F.attributes_data_value_1 v4))) :
    Open cfg need (.expr v0 v2 (F.spec_object_get_2_2 v3 (F.dret_2 v1 (F.attributes_data_of_1 v4))) (F.out_ter_2 v1 v5)) :=
  leaf (Applies.useFamily12 (Family12.red_spec_object_get_2_data v0 v1 v2 v3 v4 v5 h0))
theorem red_spec_object_get_2_accessor (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_attributes_accessor) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_3_2 v3 (F.attributes_accessor_get_1 v4)) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_object_get_2_2 v3 (F.dret_2 v1 (F.attributes_accessor_of_1 v4))) v5) :=
  one (Applies.useFamily12 (Family12.red_spec_object_get_2_accessor v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_object_get_3_accessor_undef (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value)
     :
    Open cfg need (.expr v0 v1 (F.spec_object_get_3_2 v2 (F.undef_0)) (F.out_ter_2 v0 (F.undef_0))) :=
  leaf (Applies.useFamily12 (Family12.red_spec_object_get_3_accessor_undef v0 v1 v2))
theorem red_spec_object_get_3_accessor_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_object_loc) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_call_3 v3 v2 (F.nil_0)) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_object_get_3_2 v2 v3) v4) :=
  one (Applies.useFamily12 (Family12.red_spec_object_get_3_accessor_object v0 v1 v2 v3 v4)) d0
theorem red_spec_object_can_put_1_default (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_out) (v5 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v5)) (d1 : Open cfg need (.expr v0 v1 (F.spec_object_can_put_2_3 v2 v3 v5) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_object_can_put_1_3 (F.builtin_can_put_default_0) v2 v3) v4) :=
  two (Applies.useFamily12 (Family12.red_spec_object_can_put_1_default v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_object_can_put_2_accessor (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_attributes_accessor) (v6 : E .t_bool)
    (h0 : (v6 = (choose ((F.attributes_accessor_set_1 v5) = (F.undef_0)) (F.false_0) (F.true_0)))) :
    Open cfg need (.expr v1 v2 (F.spec_object_can_put_2_3 v3 v4 (F.dret_2 v0 (F.attributes_accessor_of_1 v5))) (F.out_ter_2 v0 v6)) :=
  leaf (Applies.useFamily12 (Family12.red_spec_object_can_put_2_accessor v0 v1 v2 v3 v4 v5 v6 h0))
theorem red_spec_object_can_put_2_data (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_attributes_data) (v6 : E .t_bool)
    (h0 : (v6 = (F.attributes_data_writable_1 v5))) :
    Open cfg need (.expr v1 v2 (F.spec_object_can_put_2_3 v3 v4 (F.dret_2 v0 (F.attributes_data_of_1 v5))) (F.out_ter_2 v0 v6)) :=
  leaf (Applies.useFamily12 (Family12.red_spec_object_can_put_2_data v0 v1 v2 v3 v4 v5 v6 h0))
theorem red_spec_object_can_put_2_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_out) (v6 : E .t_value)
    (h0 : (holds (F.object_proto_3 v1 v3 v6))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_can_put_4_3 v3 v4 v6) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_object_can_put_2_3 v3 v4 (F.ret_2 v1 (F.full_descriptor_undef_0))) v5) :=
  one (Applies.useFamily13 (Family13.red_spec_object_can_put_2_undef v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_object_can_put_4_null (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_bool)
    (h0 : (holds (F.object_extensible_3 v0 v2 v4))) :
    Open cfg need (.expr v0 v1 (F.spec_object_can_put_4_3 v2 v3 (F.null_0)) (F.out_ter_2 v0 v4)) :=
  leaf (Applies.useFamily13 (Family13.red_spec_object_can_put_4_null v0 v1 v2 v3 v4 h0))
theorem red_spec_object_can_put_4_not_null (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_object_loc) (v5 : E (.reply .t_full_descriptor)) (v6 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_object_get_prop_2 v4 v3) v5)) (d1 : Open cfg need (.expr v0 v1 (F.spec_object_can_put_5_2 v2 v5) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_object_can_put_4_3 v2 v3 v4) v6) :=
  two (Applies.useFamily13 (Family13.red_spec_object_can_put_4_not_null v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_object_can_put_5_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_bool)
    (h0 : (holds (F.object_extensible_3 v1 v3 v4))) :
    Open cfg need (.expr v0 v2 (F.spec_object_can_put_5_2 v3 (F.dret_2 v1 (F.full_descriptor_undef_0))) (F.out_ter_2 v1 v4)) :=
  leaf (Applies.useFamily13 (Family13.red_spec_object_can_put_5_undef v0 v1 v2 v3 v4 h0))
theorem red_spec_object_can_put_5_accessor (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_attributes_accessor) (v5 : E .t_bool)
    (h0 : (v5 = (choose ((F.attributes_accessor_set_1 v4) = (F.undef_0)) (F.false_0) (F.true_0)))) :
    Open cfg need (.expr v0 v2 (F.spec_object_can_put_5_2 v3 (F.dret_2 v1 (F.attributes_accessor_of_1 v4))) (F.out_ter_2 v1 v5)) :=
  leaf (Applies.useFamily13 (Family13.red_spec_object_can_put_5_accessor v0 v1 v2 v3 v4 v5 h0))
theorem red_spec_object_can_put_5_data (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_attributes_data) (v5 : E .t_bool) (v6 : E .t_out)
    (h0 : (holds (F.object_extensible_3 v1 v3 v5))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_can_put_6_2 v4 v5) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_object_can_put_5_2 v3 (F.dret_2 v1 (F.attributes_data_of_1 v4))) v6) :=
  one (Applies.useFamily13 (Family13.red_spec_object_can_put_5_data v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_object_can_put_6_extens_false (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_attributes_data)
     :
    Open cfg need (.expr v0 v1 (F.spec_object_can_put_6_2 v2 (F.false_0)) (F.out_ter_2 v0 (F.false_0))) :=
  leaf (Applies.useFamily13 (Family13.red_spec_object_can_put_6_extens_false v0 v1 v2))
theorem red_spec_object_can_put_6_extens_true (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_attributes_data) (v3 : E .t_bool)
    (h0 : (v3 = (F.attributes_data_writable_1 v2))) :
    Open cfg need (.expr v0 v1 (F.spec_object_can_put_6_2 v2 (F.true_0)) (F.out_ter_2 v0 v3)) :=
  leaf (Applies.useFamily13 (Family13.red_spec_object_can_put_6_extens_true v0 v1 v2 v3 h0))
theorem red_spec_object_put_1_default (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_value) (v6 : E .t_bool) (v7 : E .t_out) (v8 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_can_put_2 v3 v4) v7)) (d1 : Open cfg need (.expr v0 v1 (F.spec_object_put_2_6 v2 v3 v4 v5 v6 v7) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_object_put_1_6 (F.builtin_put_default_0) v2 v3 v4 v5 v6) v8) :=
  two (Applies.useFamily13 (Family13.red_spec_object_put_1_default v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_spec_object_put_2_false (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_value) (v7 : E .t_bool) (v8 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_error_or_void_2 v7 (F.native_error_type_0)) v8)) :
    Open cfg need (.expr v0 v2 (F.spec_object_put_2_6 v3 v4 v5 v6 v7 (F.out_ter_2 v1 (F.false_0))) v8) :=
  one (Applies.useFamily13 (Family13.red_spec_object_put_2_false v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0
theorem red_spec_object_put_2_true (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_value) (v7 : E .t_bool) (v8 : E .t_out) (v9 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v1 v2 (F.spec_object_get_own_prop_2 v4 v5) v9)) (d1 : Open cfg need (.expr v1 v2 (F.spec_object_put_3_6 v3 v4 v5 v6 v7 v9) v8)) :
    Open cfg need (.expr v0 v2 (F.spec_object_put_2_6 v3 v4 v5 v6 v7 (F.out_ter_2 v1 (F.true_0))) v8) :=
  two (Applies.useFamily13 (Family13.red_spec_object_put_2_true v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0 d1
theorem red_spec_object_put_3_data_object (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_value) (v7 : E .t_bool) (v8 : E .t_attributes_data) (v9 : E .t_descriptor) (v10 : E .t_out) (v11 : E .t_out)
    (h0 : (v9 = (F.descriptor_intro_6 (F.Some_1 v6) (F.None_0) (F.None_0) (F.None_0) (F.None_0) (F.None_0)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_4 v4 v5 v9 v7) v10)) (d1 : Open cfg need (.expr v1 v2 (F.spec_object_put_5_1 v10) v11)) :
    Open cfg need (.expr v0 v2 (F.spec_object_put_3_6 v3 v4 v5 v6 v7 (F.dret_2 v1 (F.attributes_data_of_1 v8))) v11) :=
  two (Applies.useFamily13 (Family13.red_spec_object_put_3_data_object v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 h0)) d0 d1
theorem red_spec_object_put_3_data_prim (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_prim) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_value) (v7 : E .t_bool) (v8 : E .t_attributes_data) (v9 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_error_or_void_2 v7 (F.native_error_type_0)) v9)) :
    Open cfg need (.expr v0 v2 (F.spec_object_put_3_6 v3 v4 v5 v6 v7 (F.dret_2 v1 (F.attributes_data_of_1 v8))) v9) :=
  one (Applies.useFamily13 (Family13.red_spec_object_put_3_data_prim v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0
theorem red_spec_object_put_3_not_data (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_value) (v7 : E .t_bool) (v8 : E .t_attributes_accessor) (v9 : E (.reply .t_full_descriptor)) (v10 : E .t_out) (v11 : E .t_full_descriptor)
    (h0 : ((v11 = (F.full_descriptor_undef_0)) ∨ (v11 = (F.attributes_accessor_of_1 v8)))) (d0 : Open cfg need (.spec v1 v2 (F.spec_object_get_prop_2 v4 v5) v9)) (d1 : Open cfg need (.expr v1 v2 (F.spec_object_put_4_6 v3 v4 v5 v6 v7 v9) v10)) :
    Open cfg need (.expr v0 v2 (F.spec_object_put_3_6 v3 v4 v5 v6 v7 (F.ret_2 v1 v11)) v10) :=
  two (Applies.useFamily13 (Family13.red_spec_object_put_3_not_data v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 h0)) d0 d1
theorem red_spec_object_put_4_accessor (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_object_loc) (v5 : E .t_value) (v6 : E .t_object_loc) (v7 : E .t_string) (v8 : E .t_value) (v9 : E .t_bool) (v10 : E .t_attributes_accessor) (v11 : E .t_out) (v12 : E .t_out)
    (h0 : (v3 = (F.attributes_accessor_set_1 v10))) (h1 : (v3 ≠ (F.undef_0))) (h2 : (v3 = (F.value_object_1 v4))) (d0 : Open cfg need (.expr v1 v2 (F.spec_call_3 v4 v5 (F.sym47 v8 (F.nil_0))) v11)) (d1 : Open cfg need (.expr v1 v2 (F.spec_object_put_5_1 v11) v12)) :
    Open cfg need (.expr v0 v2 (F.spec_object_put_4_6 v5 v6 v7 v8 v9 (F.dret_2 v1 (F.attributes_accessor_of_1 v10))) v12) :=
  two (Applies.useFamily13 (Family13.red_spec_object_put_4_accessor v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 h0 h1 h2)) d0 d1
theorem red_spec_object_put_4_not_accessor_object (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_full_descriptor) (v4 : E .t_object_loc) (v5 : E .t_object_loc) (v6 : E .t_string) (v7 : E .t_value) (v8 : E .t_bool) (v9 : E .t_attributes_data) (v10 : E .t_descriptor) (v11 : E .t_out) (v12 : E .t_out)
    (h0 : ((v3 = (F.full_descriptor_undef_0)) ∨ (v3 = (F.attributes_data_of_1 v9)))) (h1 : (v10 = (F.descriptor_intro_data_4 v7 (F.true_0) (F.true_0) (F.true_0)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 v6 v10 v8) v11)) (d1 : Open cfg need (.expr v1 v2 (F.spec_object_put_5_1 v11) v12)) :
    Open cfg need (.expr v0 v2 (F.spec_object_put_4_6 v4 v5 v6 v7 v8 (F.dret_2 v1 v3)) v12) :=
  two (Applies.useFamily13 (Family13.red_spec_object_put_4_not_accessor_object v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 h0 h1)) d0 d1
theorem red_spec_object_put_4_not_accessor_prim (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_prim) (v4 : E .t_full_descriptor) (v5 : E .t_object_loc) (v6 : E .t_string) (v7 : E .t_value) (v8 : E .t_bool) (v9 : E .t_attributes_data) (v10 : E .t_out)
    (h0 : ((v4 = (F.full_descriptor_undef_0)) ∨ (v4 = (F.attributes_data_of_1 v9)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_error_or_void_2 v8 (F.native_error_type_0)) v10)) :
    Open cfg need (.expr v0 v2 (F.spec_object_put_4_6 v3 v5 v6 v7 v8 (F.dret_2 v1 v4)) v10) :=
  one (Applies.useFamily13 (Family13.red_spec_object_put_4_not_accessor_prim v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 h0)) d0
theorem red_spec_object_put_5_return (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue)
     :
    Open cfg need (.expr v0 v2 (F.spec_object_put_5_1 (F.out_ter_2 v1 v3)) (F.out_void_1 v1)) :=
  leaf (Applies.useFamily13 (Family13.red_spec_object_put_5_return v0 v1 v2 v3))
theorem red_spec_object_has_prop_1_default (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E (.reply .t_full_descriptor)) (v5 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_object_get_prop_2 v2 v3) v4)) (d1 : Open cfg need (.expr v0 v1 (F.spec_object_has_prop_2_1 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_object_has_prop_1_3 (F.builtin_has_prop_default_0) v2 v3) v5) :=
  two (Applies.useFamily13 (Family13.red_spec_object_has_prop_1_default v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_object_has_prop_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_full_descriptor) (v4 : E .t_bool)
    (h0 : (v4 = (choose (v3 = (F.full_descriptor_undef_0)) (F.false_0) (F.true_0)))) :
    Open cfg need (.expr v0 v2 (F.spec_object_has_prop_2_1 (F.ret_2 v1 v3)) (F.out_ter_2 v1 v4)) :=
  leaf (Applies.useFamily13 (Family13.red_spec_object_has_prop_2 v0 v1 v2 v3 v4 h0))
theorem red_spec_object_delete_1_default (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_bool) (v5 : E .t_out) (v6 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v6)) (d1 : Open cfg need (.expr v0 v1 (F.spec_object_delete_2_4 v2 v3 v4 v6) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_object_delete_1_4 (F.builtin_delete_default_0) v2 v3 v4) v5) :=
  two (Applies.useFamily13 (Family13.red_spec_object_delete_1_default v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_object_delete_2_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_bool)
     :
    Open cfg need (.expr v0 v2 (F.spec_object_delete_2_4 v3 v4 v5 (F.ret_2 v1 (F.full_descriptor_undef_0))) (F.out_ter_2 v1 (F.true_0))) :=
  leaf (Applies.useFamily13 (Family13.red_spec_object_delete_2_undef v0 v1 v2 v3 v4 v5))
theorem red_spec_object_delete_2_some_configurable (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_bool) (v6 : E .t_attributes) (v7 : E .t_state)
    (h0 : ((F.attributes_configurable_1 v6) = (F.true_0))) (h1 : (holds (F.object_rem_property_4 v1 v3 v4 v7))) :
    Open cfg need (.expr v0 v2 (F.spec_object_delete_2_4 v3 v4 v5 (F.ret_2 v1 (F.full_descriptor_some_1 v6))) (F.out_ter_2 v7 (F.true_0))) :=
  leaf (Applies.useFamily13 (Family13.red_spec_object_delete_2_some_configurable v0 v1 v2 v3 v4 v5 v6 v7 h0 h1))
theorem red_spec_object_delete_3_some_non_configurable (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_bool) (v6 : E .t_attributes) (v7 : E .t_out)
    (h0 : ((F.attributes_configurable_1 v6) = (F.false_0))) (d0 : Open cfg need (.expr v1 v2 (F.spec_error_or_cst_3 v5 (F.native_error_type_0) (F.false_0)) v7)) :
    Open cfg need (.expr v0 v2 (F.spec_object_delete_2_4 v3 v4 v5 (F.ret_2 v1 (F.full_descriptor_some_1 v6))) v7) :=
  one (Applies.useFamily13 (Family13.red_spec_object_delete_3_some_non_configurable v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_object_default_value_1_default (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.opt .t_preftype)) (v4 : E .t_preftype) (v5 : E .t_out)
    (h0 : (v4 = (F.unsome_default_2 (F.preftype_number_0) v3))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_default_value_2_3 v2 v4 (F.other_preftypes_1 v4)) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_object_default_value_1_3 (F.builtin_default_value_default_0) v2 v3) v5) :=
  one (Applies.useFamily14 (Family14.red_spec_object_default_value_1_default v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_object_default_value_2 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_preftype) (v4 : E .t_preftype) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_default_value_sub_1_3 v2 (F.method_of_preftype_1 v3) (F.spec_object_default_value_3_2 v2 v4)) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_object_default_value_2_3 v2 v3 v4) v5) :=
  one (Applies.useFamily14 (Family14.red_spec_object_default_value_2 v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_object_default_value_3 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_preftype) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_default_value_sub_1_3 v2 (F.method_of_preftype_1 v3) (F.spec_object_default_value_4_0)) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_object_default_value_3_2 v2 v3) v4) :=
  one (Applies.useFamily14 (Family14.red_spec_object_default_value_3 v0 v1 v2 v3 v4)) d0
theorem red_spec_object_default_value_4 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v2)) :
    Open cfg need (.expr v0 v1 (F.spec_object_default_value_4_0) v2) :=
  one (Applies.useFamily14 (Family14.red_spec_object_default_value_4 v0 v1 v2)) d0
theorem red_spec_object_default_value_sub_1 (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_ext_expr) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_2 v3 v4) v0)) (d1 : Open cfg need (.expr v1 v2 (F.spec_object_default_value_sub_2_3 v3 v0 v5) v6)) :
    Open cfg need (.expr v1 v2 (F.spec_object_default_value_sub_1_3 v3 v4 v5) v6) :=
  two (Applies.useFamily14 (Family14.red_spec_object_default_value_sub_1 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_object_default_value_sub_2_not_callable (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_ext_expr) (v6 : E .t_out)
    (h0 : (holds (F.callable_3 v1 v4 (F.None_0)))) (d0 : Open cfg need (.expr v1 v2 v5 v6)) :
    Open cfg need (.expr v0 v2 (F.spec_object_default_value_sub_2_3 v3 (F.out_ter_2 v1 v4) v5) v6) :=
  one (Applies.useFamily14 (Family14.red_spec_object_default_value_sub_2_not_callable v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_object_default_value_sub_2_callable (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_object_loc) (v5 : E .t_value) (v6 : E .t_ext_expr) (v7 : E .t_out) (v8 : E .t_call) (v9 : E .t_out)
    (h0 : (holds (F.callable_3 v1 v5 (F.Some_1 v8)))) (h1 : (v5 = (F.value_object_1 v3))) (d0 : Open cfg need (.expr v1 v2 (F.spec_call_3 v3 v4 (F.nil_0)) v9)) (d1 : Open cfg need (.expr v1 v2 (F.spec_object_default_value_sub_3_2 v9 v6) v7)) :
    Open cfg need (.expr v0 v2 (F.spec_object_default_value_sub_2_3 v4 (F.out_ter_2 v1 v5) v6) v7) :=
  two (Applies.useFamily14 (Family14.red_spec_object_default_value_sub_2_callable v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0 h1)) d0 d1
theorem red_spec_object_default_value_sub_3_prim (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_ext_expr) (v4 : E .t_prim)
     :
    Open cfg need (.expr v0 v2 (F.spec_object_default_value_sub_3_2 (F.out_ter_2 v1 v4) v3) (F.out_ter_2 v1 v4)) :=
  leaf (Applies.useFamily14 (Family14.red_spec_object_default_value_sub_3_prim v0 v1 v2 v3 v4))
theorem red_spec_object_default_value_sub_3_object (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_ext_expr) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 v4 v5)) :
    Open cfg need (.expr v0 v2 (F.spec_object_default_value_sub_3_2 (F.out_ter_2 v1 (F.value_object_1 v3)) v4) v5) :=
  one (Applies.useFamily14 (Family14.red_spec_object_default_value_sub_3_object v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_object_define_own_prop_1_default (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_descriptor) (v5 : E .t_bool) (v6 : E .t_out) (v7 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v7)) (d1 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_2_5 v2 v3 v4 v5 v7) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 v3 v4 v5) v6) :=
  two (Applies.useFamily14 (Family14.red_spec_object_define_own_prop_1_default v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_spec_object_define_own_prop_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_full_descriptor) (v8 : E .t_bool) (v9 : E .t_out)
    (h0 : (holds (F.object_extensible_3 v1 v3 v8))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_3_6 v3 v4 v5 v6 v7 v8) v9)) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_2_5 v3 v4 v5 v6 (F.ret_2 v1 v7)) v9) :=
  one (Applies.useFamily14 (Family14.red_spec_object_define_own_prop_2 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0)) d0
theorem red_spec_object_define_own_prop_3_undef_false (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_descriptor) (v5 : E .t_bool) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v5) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_3_6 v2 v3 v4 v5 (F.full_descriptor_undef_0) (F.false_0)) v6) :=
  one (Applies.useFamily14 (Family14.red_spec_object_define_own_prop_3_undef_false v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_spec_object_define_own_prop_3_undef_true (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_descriptor) (v5 : E .t_bool) (v6 : E .t_attributes) (v7 : E .t_state)
    (h0 : (v6 = (choose (α := E .t_attributes) ((holds (F.descriptor_is_generic_1 v4)) ∨ (holds (F.descriptor_is_data_1 v4))) (F.attributes_data_of_descriptor_1 v4) (F.attributes_accessor_of_descriptor_1 v4)))) (h1 : (holds (F.object_set_property_5 v0 v2 v3 v6 v7))) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_3_6 v2 v3 v4 v5 (F.full_descriptor_undef_0) (F.true_0)) (F.out_ter_2 v7 (F.true_0))) :=
  leaf (Applies.useFamily14 (Family14.red_spec_object_define_own_prop_3_undef_true v0 v1 v2 v3 v4 v5 v6 v7 h0 h1))
theorem red_spec_object_define_own_prop_3_includes (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_attributes) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_bool)
    (h0 : (holds (F.descriptor_contains_2 v4 v5))) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_3_6 v2 v3 v5 v6 (F.full_descriptor_some_1 v4) v7) (F.out_ter_2 v0 (F.true_0))) :=
  leaf (Applies.useFamily14 (Family14.red_spec_object_define_own_prop_3_includes v0 v1 v2 v3 v4 v5 v6 v7 h0))
theorem red_spec_object_define_own_prop_3_not_include (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_attributes) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_out) (v8 : E .t_bool)
    (h0 : (¬ (holds (F.descriptor_contains_2 v4 v5)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_4_5 v2 v3 v4 v5 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_3_6 v2 v3 v5 v6 (F.full_descriptor_some_1 v4) v8) v7) :=
  one (Applies.useFamily14 (Family14.red_spec_object_define_own_prop_3_not_include v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0
theorem red_spec_object_define_own_prop_4_reject (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_attributes) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_out)
    (h0 : (holds (F.attributes_change_enumerable_on_non_configurable_2 v4 v5))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_4_5 v2 v3 v4 v5 v6) v7) :=
  one (Applies.useFamily14 (Family14.red_spec_object_define_own_prop_4_reject v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_object_define_own_prop_4_not_reject (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_attributes) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_out)
    (h0 : (¬ (holds (F.attributes_change_enumerable_on_non_configurable_2 v4 v5)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_5_5 v2 v3 v4 v5 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_4_5 v2 v3 v4 v5 v6) v7) :=
  one (Applies.useFamily14 (Family14.red_spec_object_define_own_prop_4_not_reject v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_object_define_own_prop_5_generic (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_attributes) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_out)
    (h0 : (holds (F.descriptor_is_generic_1 v5))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_5_5 v2 v3 v4 v5 v6) v7) :=
  one (Applies.useFamily14 (Family14.red_spec_object_define_own_prop_5_generic v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_object_define_own_prop_5_a (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_attributes) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_out)
    (h0 : (Guard.changesKind v4.val v5.val = true)) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_6a_5 v2 v3 v4 v5 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_5_5 v2 v3 v4 v5 v6) v7) :=
  one (Applies.useFamily14 (Family14.red_spec_object_define_own_prop_5_a v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_object_define_own_prop_6a_reject (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_attributes) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_out)
    (h0 : ((F.attributes_configurable_1 v4) = (F.false_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_6a_5 v2 v3 v4 v5 v6) v7) :=
  one (Applies.useFamily14 (Family14.red_spec_object_define_own_prop_6a_reject v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_object_define_own_prop_6a_accept (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_attributes) (v6 : E .t_attributes) (v7 : E .t_descriptor) (v8 : E .t_bool) (v9 : E .t_out)
    (h0 : ((F.attributes_configurable_1 v5) = (F.true_0))) (h1 : ((∃ (local0 : E .t_attributes_data), ((v5 = (F.attributes_data_of_1 local0)) ∧ (v6 = (F.attributes_accessor_of_attributes_data_1 local0)))) ∨ (∃ (local0 : E .t_attributes_accessor), ((v5 = (F.attributes_accessor_of_1 local0)) ∧ (v6 = (F.attributes_data_of_attributes_accessor_1 local0)))))) (h2 : (holds (F.object_set_property_5 v0 v3 v4 v6 v1))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_write_5 v3 v4 v6 v7 v8) v9)) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_6a_5 v3 v4 v5 v7 v8) v9) :=
  one (Applies.useFamily14 (Family14.red_spec_object_define_own_prop_6a_accept v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0 h1 h2)) d0
theorem red_spec_object_define_own_prop_5_b (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_attributes_data) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_out)
    (h0 : (holds (F.descriptor_is_data_1 v5))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_6b_5 v2 v3 v4 v5 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_5_5 v2 v3 (F.attributes_data_of_1 v4) v5 v6) v7) :=
  one (Applies.useFamily14 (Family14.red_spec_object_define_own_prop_5_b v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_object_define_own_prop_6b_false_reject (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_attributes_data) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_out)
    (h0 : (holds (F.attributes_change_data_on_non_configurable_2 v4 v5))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_6b_5 v2 v3 v4 v5 v6) v7) :=
  one (Applies.useFamily14 (Family14.red_spec_object_define_own_prop_6b_false_reject v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_object_define_own_prop_6b_false_accept (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_attributes_data) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_out)
    (h0 : (¬ (holds (F.attributes_change_data_on_non_configurable_2 v4 v5)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_6b_5 v2 v3 v4 v5 v6) v7) :=
  one (Applies.useFamily14 (Family14.red_spec_object_define_own_prop_6b_false_accept v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_object_define_own_prop_5_c (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_attributes_accessor) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_out)
    (h0 : (holds (F.descriptor_is_accessor_1 v5))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_6c_5 v2 v3 v4 v5 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_5_5 v2 v3 (F.attributes_accessor_of_1 v4) v5 v6) v7) :=
  one (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_5_c v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_object_define_own_prop_6c_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_attributes_accessor) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_out)
    (h0 : (holds (F.attributes_change_accessor_on_non_configurable_2 v4 v5))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_6c_5 v2 v3 v4 v5 v6) v7) :=
  one (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_6c_1 v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_object_define_own_prop_6c_2 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_attributes_accessor) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_out)
    (h0 : (¬ (holds (F.attributes_change_accessor_on_non_configurable_2 v4 v5)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_6c_5 v2 v3 v4 v5 v6) v7) :=
  one (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_6c_2 v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_object_define_own_prop_write (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_attributes) (v6 : E .t_descriptor) (v7 : E .t_bool) (v8 : E .t_attributes)
    (h0 : (v8 = (F.attributes_update_2 v5 v6))) (h1 : (holds (F.object_set_property_5 v0 v3 v4 v8 v1))) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_write_5 v3 v4 v5 v6 v7) (F.out_ter_2 v1 (F.true_0))) :=
  leaf (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_write v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1))
theorem red_spec_object_define_own_prop_reject (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_bool) (v3 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_error_or_cst_3 v2 (F.native_error_type_0) (F.false_0)) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v2) v3) :=
  one (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_reject v0 v1 v2 v3)) d0
theorem red_spec_object_define_own_prop_array_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_descriptor) (v4 : E .t_string) (v5 : E .t_bool) (v6 : E .t_out) (v7 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 (F.lit27)) v7)) (d1 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_2_5 v2 v4 v3 v5 v7) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_array_0) v2 v4 v3 v5) v6) :=
  two (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_array_1 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_spec_object_define_own_prop_array_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_descriptor) (v5 : E .t_string) (v6 : E .t_bool) (v7 : E .t_out) (v8 : E .t_attributes_data) (v9 : E .t_value)
    (h0 : (v9 = (F.attributes_data_value_1 v8))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_array_2_1_6 v3 v5 v4 v6 v8 v9) v7)) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_array_2_5 v3 v5 v4 v6 (F.specret_val_2 v1 (F.full_descriptor_some_1 (F.attributes_data_of_1 v8)))) v7) :=
  one (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_array_2 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0)) d0
theorem red_spec_object_define_own_prop_array_2_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_descriptor) (v4 : E .t_string) (v5 : E .t_bool) (v6 : E .t_value) (v7 : E .t_prim) (v8 : E (.reply .t_int)) (v9 : E .t_out) (v10 : E .t_attributes_data)
    (h0 : (v6 = (F.value_prim_1 v7))) (d0 : Open cfg need (.spec v0 v1 (F.spec_to_uint32_1 v6) v8)) (d1 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_3_4_6 v2 v4 v3 v5 v10 v8) v9)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_2_1_6 v2 v4 v3 v5 v10 v6) v9) :=
  two (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_array_2_1 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 h0)) d0 d1
theorem red_spec_object_define_own_prop_array_branch_3_4_3 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_descriptor) (v4 : E .t_bool) (v5 : E .t_int) (v6 : E .t_out) (v7 : E .t_attributes_data)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3_5 v2 v3 v4 v7 v5) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_3_4_6 v2 (F.lit27) v3 v4 v7 (F.ret_2 v0 v5)) v6) :=
  one (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_array_branch_3_4_3 v0 v1 v2 v3 v4 v5 v6 v7)) d0
theorem red_spec_object_define_own_prop_array_branch_3_4_4 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_descriptor) (v5 : E .t_bool) (v6 : E .t_int) (v7 : E .t_out) (v8 : E .t_attributes_data)
    (h0 : (v3 ≠ (F.lit27))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_4_5_6 v2 v3 v4 v5 v8 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_3_4_6 v2 v3 v4 v5 v8 (F.ret_2 v0 v6)) v7) :=
  one (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_array_branch_3_4_4 v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0
theorem red_spec_object_define_own_prop_array_branch_4_5 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_descriptor) (v5 : E .t_bool) (v6 : E .t_int) (v7 : E .t_attributes_data) (v8 : E .t_out) (v9 : E (.reply .t_int))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_to_uint32_1 v3) v9)) (d1 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_4_5_a_7 v2 v3 v9 v4 v5 v7 v6) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_4_5_6 v2 v3 v4 v5 v7 v6) v8) :=
  two (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_array_branch_4_5 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0 d1
theorem red_spec_object_define_own_prop_array_branch_4_5_a (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_int) (v6 : E .t_out) (v7 : E .t_descriptor) (v8 : E .t_bool) (v9 : E .t_int) (v10 : E .t_attributes_data) (v11 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_to_string_1 (F.JsNumber_of_int_1 v5)) v6)) (d1 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_array_branch_4_5_b_8 v3 v4 v5 v6 v7 v8 v10 v9) v11)) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_array_branch_4_5_a_7 v3 v4 (F.ret_2 v1 v5) v7 v8 v10 v9) v11) :=
  two (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_array_branch_4_5_a v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11)) d0 d1
theorem red_spec_object_define_own_prop_array_branch_4_5_b_4 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_int) (v6 : E .t_string) (v7 : E .t_descriptor) (v8 : E .t_bool) (v9 : E .t_attributes_data) (v10 : E .t_int) (v11 : E .t_out)
    (h0 : ((v4 = v6) ∧ (v5 ≠ (F.sym36 (F.sym46))))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_array_4a_6 v3 v4 v7 v8 v9 v10) v11)) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_array_branch_4_5_b_8 v3 v4 v5 (F.out_ter_2 v1 v6) v7 v8 v9 v10) v11) :=
  one (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_array_branch_4_5_b_4 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 h0)) d0
theorem red_spec_object_define_own_prop_array_branch_4_5_b_5 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_int) (v6 : E .t_string) (v7 : E .t_descriptor) (v8 : E .t_bool) (v9 : E .t_attributes_data) (v10 : E .t_int) (v11 : E .t_out)
    (h0 : (¬ ((v4 = v6) ∧ (v5 ≠ (F.sym36 (F.sym46)))))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_array_5_4 v3 v4 v7 v8) v11)) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_array_branch_4_5_b_8 v3 v4 v5 (F.out_ter_2 v1 v6) v7 v8 v9 v10) v11) :=
  one (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_array_branch_4_5_b_5 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 h0)) d0
theorem red_spec_object_define_own_prop_array_4a (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_descriptor) (v5 : E .t_bool) (v6 : E .t_attributes_data) (v7 : E .t_int) (v8 : E (.reply .t_int)) (v9 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_to_uint32_1 v3) v8)) (d1 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_4b_7 v2 v3 v8 v4 v5 v6 v7) v9)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_4a_6 v2 v3 v4 v5 v6 v7) v9) :=
  two (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_array_4a v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0 d1
theorem red_spec_object_define_own_prop_array_4b (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_int) (v6 : E .t_descriptor) (v7 : E .t_bool) (v8 : E .t_attributes_data) (v9 : E .t_int) (v10 : E .t_out)
    (h0 : ((holds (F.sym49 v9 v5)) ∧ (¬ (holds (F.attributes_data_writable_1 v8))))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_reject_1 v7) v10)) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_array_4b_7 v3 v4 (F.ret_2 v1 v5) v6 v7 v8 v9) v10) :=
  one (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_array_4b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 h0)) d0
theorem red_spec_object_define_own_prop_array_4c (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_int) (v6 : E .t_descriptor) (v7 : E .t_bool) (v8 : E .t_attributes_data) (v9 : E .t_int) (v10 : E .t_out) (v11 : E .t_out)
    (h0 : (¬ ((holds (F.sym49 v9 v5)) ∧ (¬ (holds (F.attributes_data_writable_1 v8)))))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v3 v4 v6 (F.false_0)) v10)) (d1 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_array_4c_7 v3 v5 v6 v7 v9 v8 v10) v11)) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_array_4b_7 v3 v4 (F.ret_2 v1 v5) v6 v7 v8 v9) v11) :=
  two (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_array_4c v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 h0)) d0 d1
theorem red_spec_object_define_own_prop_array_4c_d (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_int) (v8 : E .t_attributes_data) (v9 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_reject_1 v6) v9)) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_array_4c_7 v3 v4 v5 v6 v7 v8 (F.out_ter_2 v1 (F.false_0))) v9) :=
  one (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_array_4c_d v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0
theorem red_spec_object_define_own_prop_array_4c_e (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_descriptor) (v6 : E .t_descriptor) (v7 : E .t_bool) (v8 : E .t_int) (v9 : E .t_attributes_data) (v10 : E .t_out)
    (h0 : (holds (F.sym49 v8 v4))) (h1 : (v6 = (F.descriptor_with_value_2 v9 (F.Some_1 (F.value_prim_1 (F.JsNumber_of_int_1 (F.sym40 v4 (F.sym45)))))))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v3 (F.lit27) v6 (F.false_0)) v10)) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_array_4c_7 v3 v4 v5 v7 v8 v9 (F.out_ter_2 v1 (F.true_0))) v10) :=
  one (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_array_4c_e v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 h0 h1)) d0
theorem red_spec_object_define_own_prop_array_4f (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_int) (v8 : E .t_attributes_data)
    (h0 : (¬ (holds (F.sym49 v7 v4)))) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_array_4c_7 v3 v4 v5 v6 v7 v8 (F.out_ter_2 v1 (F.true_0))) (F.out_ter_2 v1 (F.true_0))) :=
  leaf (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_array_4f v0 v1 v2 v3 v4 v5 v6 v7 v8 h0))
theorem red_spec_object_define_own_prop_array_5 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_descriptor) (v5 : E .t_bool) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 v3 v4 v5) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_5_4 v2 v3 v4 v5) v6) :=
  one (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_array_5 v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_spec_object_define_own_prop_array_3_3a (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_descriptor) (v4 : E .t_bool) (v5 : E .t_int) (v6 : E .t_out) (v7 : E .t_attributes_data)
    (h0 : ((F.descriptor_value_1 v3) = (F.None_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v3 v4) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3_5 v2 v3 v4 v7 v5) v6) :=
  one (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_array_3_3a v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_object_define_own_prop_array_3_3c (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E (.reply .t_int)) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_attributes_data) (v8 : E .t_int) (v9 : E .t_out)
    (h0 : ((F.descriptor_value_1 v5) = (F.Some_1 v3))) (d0 : Open cfg need (.spec v0 v1 (F.spec_to_uint32_1 v3) v4)) (d1 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3c_7 v2 v3 v4 v5 v6 v7 v8) v9)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3_5 v2 v5 v6 v7 v8) v9) :=
  two (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_array_3_3c v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0)) d0 d1
theorem red_spec_object_define_own_prop_array_3c (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_int) (v6 : E .t_descriptor) (v7 : E .t_bool) (v8 : E .t_attributes_data) (v9 : E .t_int) (v10 : E .t_out) (v11 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_to_number_1 v4) v11)) (d1 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_array_3d_e_7 v3 v11 v5 v6 v7 v8 v9) v10)) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_array_3c_7 v3 v4 (F.ret_2 v1 v5) v6 v7 v8 v9) v10) :=
  two (Applies.useFamily15 (Family15.red_spec_object_define_own_prop_array_3c v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11)) d0 d1
theorem red_spec_object_define_own_prop_array_3d (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_number) (v6 : E .t_descriptor) (v7 : E .t_bool) (v8 : E .t_attributes_data) (v9 : E .t_int) (v10 : E .t_out)
    (h0 : (Guard.lengthMatch v4.val v5.val = some false)) (d0 : Open cfg need (.expr v1 v2 (F.spec_error_1 (F.native_error_range_0)) v10)) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_array_3d_e_7 v3 (F.out_ter_2 v1 v5) v4 v6 v7 v8 v9) v10) :=
  one (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3d v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 h0)) d0
theorem red_spec_object_define_own_prop_array_3e (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_number) (v6 : E .t_descriptor) (v7 : E .t_bool) (v8 : E .t_attributes_data) (v9 : E .t_int) (v10 : E .t_descriptor) (v11 : E .t_out)
    (h0 : (Guard.lengthMatch v4.val v5.val = some true)) (h1 : (v6 = (F.descriptor_with_value_2 v10 (F.Some_1 (F.value_prim_1 (F.prim_number_1 (F.JsNumber_of_int_1 v4))))))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_array_3f_g_6 v3 v4 v9 v6 v7 v8) v11)) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_array_3d_e_7 v3 (F.out_ter_2 v1 v5) v4 v10 v7 v8 v9) v11) :=
  one (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3e v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 h0 h1)) d0
theorem red_spec_object_define_own_prop_array_3f (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_int) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_attributes_data) (v8 : E .t_out)
    (h0 : (holds (F.sym49 v3 v4))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v5 v6) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3f_g_6 v2 v4 v3 v5 v6 v7) v8) :=
  one (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3f v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0
theorem red_spec_object_define_own_prop_array_3g (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_int) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_attributes_data) (v8 : E .t_out)
    (h0 : (holds (F.sym48 v3 v4))) (h1 : ((F.attributes_data_writable_1 v7) = (F.false_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3f_g_6 v2 v3 v4 v5 v6 v7) v8) :=
  one (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3g v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1)) d0
theorem red_spec_object_define_own_prop_array_3g_to_h (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_int) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_attributes_data) (v8 : E .t_out)
    (h0 : (holds (F.sym48 v3 v4))) (h1 : (holds (F.attributes_data_writable_1 v7))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3h_i_6 v2 v3 v4 v5 v6 v7) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3f_g_6 v2 v3 v4 v5 v6 v7) v8) :=
  one (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3g_to_h v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1)) d0
theorem red_spec_object_define_own_prop_array_3h (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_int) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_attributes_data) (v8 : E .t_out)
    (h0 : (((F.descriptor_writable_1 v5) = (F.None_0)) ∨ ((F.descriptor_writable_1 v5) = (F.Some_1 (F.true_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3j_7 v2 v3 v4 v5 (F.true_0) v6 v7) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3h_i_6 v2 v3 v4 v5 v6 v7) v8) :=
  one (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3h v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0
theorem red_spec_object_define_own_prop_array_3i (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_int) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_attributes_data) (v8 : E .t_out)
    (h0 : ((F.descriptor_writable_1 v5) = (F.Some_1 (F.false_0)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3j_7 v2 v3 v4 (F.descriptor_with_writable_2 v5 (F.Some_1 (F.true_0))) (F.false_0) v6 v7) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3h_i_6 v2 v3 v4 v5 v6 v7) v8) :=
  one (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3i v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0
theorem red_spec_object_define_own_prop_array_3j (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_int) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_bool) (v8 : E .t_attributes_data) (v9 : E .t_out) (v10 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v5 v7) v9)) (d1 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3k_l_8 v2 v9 v3 v4 v5 v6 v7 v8) v10)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3j_7 v2 v3 v4 v5 v6 v7 v8) v10) :=
  two (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3j v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10)) d0 d1
theorem red_spec_object_define_own_prop_array_3k (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_int) (v6 : E .t_descriptor) (v7 : E .t_bool) (v8 : E .t_bool) (v9 : E .t_attributes_data)
     :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_array_3k_l_8 v3 (F.out_ter_2 v1 (F.false_0)) v4 v5 v6 v7 v8 v9) (F.out_ter_2 v1 (F.false_0))) :=
  leaf (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3k v0 v1 v2 v3 v4 v5 v6 v7 v8 v9))
theorem red_spec_object_define_own_prop_array_to_3l (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_int) (v6 : E .t_descriptor) (v7 : E .t_bool) (v8 : E .t_bool) (v9 : E .t_attributes_data) (v10 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_6 v3 v4 v5 v6 v7 v8) v10)) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_array_3k_l_8 v3 (F.out_ter_2 v1 (F.true_0)) v4 v5 v6 v7 v8 v9) v10) :=
  one (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_to_3l v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10)) d0
theorem red_spec_object_define_own_prop_array_3l_condition_true (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_int) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_bool) (v8 : E .t_out)
    (h0 : (holds (F.sym48 v3 v4))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_ii_6 v2 v3 (F.sym43 v4 (F.sym45)) v5 v6 v7) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_6 v2 v3 v4 v5 v6 v7) v8) :=
  one (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3l_condition_true v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0
theorem red_spec_object_define_own_prop_array_3l_ii (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_int) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_bool) (v8 : E .t_out) (v9 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_string_1 (F.value_prim_1 (F.JsNumber_of_int_1 v4))) v8)) (d1 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_ii_1_7 v2 v3 v4 v5 v6 v7 v8) v9)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_ii_6 v2 v3 v4 v5 v6 v7) v9) :=
  two (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3l_ii v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0 d1
theorem red_spec_object_define_own_prop_array_3l_ii_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_int) (v6 : E .t_int) (v7 : E .t_descriptor) (v8 : E .t_bool) (v9 : E .t_bool) (v10 : E .t_out) (v11 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_delete_3 v3 v4 (F.false_0)) v10)) (d1 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_ii_2_7 v3 v5 v6 v7 v8 v9 v10) v11)) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_array_3l_ii_1_7 v3 v5 v6 v7 v8 v9 (F.out_ter_2 v1 v4)) v11) :=
  two (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3l_ii_1 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11)) d0 d1
theorem red_spec_object_define_own_prop_array_3l_ii_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_int) (v6 : E .t_descriptor) (v7 : E .t_bool) (v8 : E .t_bool) (v9 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_6 v3 v4 v5 v6 v7 v8) v9)) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_array_3l_ii_2_7 v3 v4 v5 v6 v7 v8 (F.out_ter_2 v1 (F.true_0))) v9) :=
  one (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3l_ii_2 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0
theorem red_spec_object_define_own_prop_array_3l_ii_2_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_int) (v6 : E .t_descriptor) (v7 : E .t_bool) (v8 : E .t_bool) (v9 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_array_3l_iii_1_5 v3 v5 v6 v7 v8) v9)) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_array_3l_ii_2_7 v3 v4 v5 v6 v7 v8 (F.out_ter_2 v1 (F.false_0))) v9) :=
  one (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3l_ii_2_3 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0
theorem red_spec_object_define_own_prop_array_3l_iii_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_descriptor) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_bool) (v8 : E .t_out)
    (h0 : (v5 = (F.descriptor_with_value_2 v4 (F.Some_1 (F.value_prim_1 (F.prim_number_1 (F.JsNumber_of_int_1 (F.sym40 v3 (F.sym45))))))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_2_4 v2 v5 v6 v7) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_1_5 v2 v3 v4 v6 v7) v8) :=
  one (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3l_iii_1 v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0
theorem red_spec_object_define_own_prop_array_3l_iii_2_false (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_descriptor) (v4 : E .t_out) (v5 : E .t_bool)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_3_3 v2 (F.descriptor_with_writable_2 v3 (F.Some_1 (F.false_0))) v5) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_2_4 v2 v3 (F.false_0) v5) v4) :=
  one (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3l_iii_2_false v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_object_define_own_prop_array_3l_iii_2_true (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_descriptor) (v4 : E .t_out) (v5 : E .t_bool)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_3_3 v2 v3 v5) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_2_4 v2 v3 (F.true_0) v5) v4) :=
  one (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3l_iii_2_true v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_object_define_own_prop_array_3l_iii_3 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_descriptor) (v4 : E .t_out) (v5 : E .t_out) (v6 : E .t_bool)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v3 (F.false_0)) v4)) (d1 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_4_3 v2 v6 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_iii_3_3 v2 v3 v6) v5) :=
  two (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3l_iii_3 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_object_define_own_prop_array_3l_iii_4 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_bool) (v5 : E .t_bool) (v6 : E .t_out) (v7 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_reject_1 v5) v7)) :
    Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_array_3l_iii_4_3 v3 v5 (F.out_ter_2 v1 v4)) v7) :=
  one (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3l_iii_4 v0 v1 v2 v3 v4 v5 v6 v7)) d0
theorem red_spec_object_define_own_prop_array_3l_condition_false (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_int) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_bool) (v8 : E .t_out)
    (h0 : (¬ (holds (F.sym48 v3 v4)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3m_n_2 v2 v6) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3l_6 v2 v3 v4 v5 v6 v7) v8) :=
  one (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3l_condition_false v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0
theorem red_spec_object_define_own_prop_array_3m (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) (F.descriptor_intro_6 (F.None_0) (F.Some_1 (F.false_0)) (F.None_0) (F.None_0) (F.None_0) (F.None_0)) (F.false_0)) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3m_n_2 v2 (F.false_0)) v3) :=
  one (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3m v0 v1 v2 v3)) d0
theorem red_spec_object_define_own_prop_array_3n (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc)
     :
    Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_array_3m_n_2 v2 (F.true_0)) (F.out_ter_2 v0 (F.true_0))) :=
  leaf (Applies.useFamily16 (Family16.red_spec_object_define_own_prop_array_3n v0 v1 v2))
theorem red_spec_prim_value_get (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_string) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_object_1 v2) v4)) (d1 : Open cfg need (.expr v0 v1 (F.spec_prim_value_get_1_3 v2 v3 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_prim_value_get_2 v2 v3) v5) :=
  two (Applies.useFamily16 (Family16.red_spec_prim_value_get v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_prim_value_get_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_string) (v5 : E .t_object_loc) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_1_4 (F.builtin_get_default_0) v3 v5 v4) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_prim_value_get_1_3 v3 v4 (F.out_ter_2 v1 v5)) v6) :=
  one (Applies.useFamily17 (Family17.red_spec_prim_value_get_1 v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_spec_ref_put_value_value (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_ref_0)) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_put_value_2 v2 v3) v4) :=
  one (Applies.useFamily17 (Family17.red_spec_ref_put_value_value v0 v1 v2 v3 v4)) d0
theorem red_spec_ref_put_value_ref_a_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_ref) (v3 : E .t_value) (v4 : E .t_out)
    (h0 : (holds (F.ref_is_unresolvable_1 v2))) (h1 : ((F.ref_strict_1 v2) = (F.true_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_ref_0)) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_put_value_2 v2 v3) v4) :=
  one (Applies.useFamily17 (Family17.red_spec_ref_put_value_ref_a_1 v0 v1 v2 v3 v4 h0 h1)) d0
theorem red_spec_ref_put_value_ref_a_2 (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_ref) (v4 : E .t_value)
    (h0 : (holds (F.ref_is_unresolvable_1 v3))) (h1 : ((F.ref_strict_1 v3) = (F.false_0))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_put_4 (F.prealloc_global_0) (F.ref_name_1 v3) v4 (F.throw_false_0)) v0)) :
    Open cfg need (.expr v1 v2 (F.spec_put_value_2 v3 v4) v0) :=
  one (Applies.useFamily17 (Family17.red_spec_ref_put_value_ref_a_2 v0 v1 v2 v3 v4 h0 h1)) d0
theorem red_spec_ref_put_value_ref_b_has_primitive_base (v0 : E .t_value) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_ref) (v4 : E .t_value) (v5 : E .t_out)
    (h0 : (holds (F.ref_is_property_1 v3))) (h1 : ((F.ref_base_1 v3) = (F.ref_base_type_value_1 v0))) (h2 : (holds (F.ref_has_primitive_base_1 v3))) (d0 : Open cfg need (.expr v1 v2 (F.spec_prim_value_put_4 v0 (F.ref_name_1 v3) v4 (F.ref_strict_1 v3)) v5)) :
    Open cfg need (.expr v1 v2 (F.spec_put_value_2 (F.resvalue_ref_1 v3) v4) v5) :=
  one (Applies.useFamily17 (Family17.red_spec_ref_put_value_ref_b_has_primitive_base v0 v1 v2 v3 v4 v5 h0 h1 h2)) d0
theorem red_spec_ref_put_value_ref_b_has_not_primitive_base (v0 : E .t_object_loc) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_ref) (v4 : E .t_value) (v5 : E .t_out)
    (h0 : (holds (F.ref_is_property_1 v3))) (h1 : ((F.ref_base_1 v3) = (F.ref_base_type_value_1 v0))) (h2 : (¬ (holds (F.ref_has_primitive_base_1 v3)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_put_4 v0 (F.ref_name_1 v3) v4 (F.ref_strict_1 v3)) v5)) :
    Open cfg need (.expr v1 v2 (F.spec_put_value_2 (F.resvalue_ref_1 v3) v4) v5) :=
  one (Applies.useFamily17 (Family17.red_spec_ref_put_value_ref_b_has_not_primitive_base v0 v1 v2 v3 v4 v5 h0 h1 h2)) d0
theorem red_spec_ref_put_value_ref_c (v0 : E .t_env_loc) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_ref) (v4 : E .t_value) (v5 : E .t_out)
    (h0 : ((F.ref_base_1 v3) = (F.ref_base_type_env_loc_1 v0))) (d0 : Open cfg need (.expr v1 v2 (F.spec_env_record_set_mutable_binding_4 v0 (F.ref_name_1 v3) v4 (F.ref_strict_1 v3)) v5)) :
    Open cfg need (.expr v1 v2 (F.spec_put_value_2 (F.resvalue_ref_1 v3) v4) v5) :=
  one (Applies.useFamily17 (Family17.red_spec_ref_put_value_ref_c v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_prim_value_put (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_prim) (v3 : E .t_string) (v4 : E .t_value) (v5 : E .t_bool) (v6 : E .t_out) (v7 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_object_1 v2) v6)) (d1 : Open cfg need (.expr v0 v1 (F.spec_prim_value_put_1_5 v2 v3 v4 v5 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_prim_value_put_4 v2 v3 v4 v5) v7) :=
  two (Applies.useFamily17 (Family17.red_spec_prim_value_put v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_spec_prim_value_put_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_prim) (v4 : E .t_string) (v5 : E .t_value) (v6 : E .t_bool) (v7 : E .t_object_loc) (v8 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_put_1_6 (F.builtin_put_default_0) v3 v7 v4 v5 v6) v8)) :
    Open cfg need (.expr v0 v2 (F.spec_prim_value_put_1_5 v3 v4 v5 v6 (F.out_ter_2 v1 v7)) v8) :=
  one (Applies.useFamily17 (Family17.red_spec_prim_value_put_1 v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0
theorem red_spec_env_record_has_binding (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_env_loc) (v3 : E .t_string) (v4 : E .t_out) (v5 : E .t_env_record)
    (h0 : (holds (F.env_record_binds_3 v0 v2 v5))) (d0 : Open cfg need (.expr v0 v1 (F.spec_env_record_has_binding_1_3 v2 v3 v5) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_env_record_has_binding_2 v2 v3) v4) :=
  one (Applies.useFamily17 (Family17.red_spec_env_record_has_binding v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_env_record_has_binding_1_decl (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_env_loc) (v3 : E .t_string) (v4 : E .t_decl_env_record) (v5 : E .t_bool)
    (h0 : (v5 = (choose (holds (F.decl_env_record_indom_2 v4 v3)) (F.true_0) (F.false_0)))) :
    Open cfg need (.expr v0 v1 (F.spec_env_record_has_binding_1_3 v2 v3 (F.env_record_decl_1 v4)) (F.out_ter_2 v0 v5)) :=
  leaf (Applies.useFamily17 (Family17.red_spec_env_record_has_binding_1_decl v0 v1 v2 v3 v4 v5 h0))
theorem red_spec_env_record_has_binding_1_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_env_loc) (v3 : E .t_string) (v4 : E .t_object_loc) (v5 : E .t_bool) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_has_prop_2 v4 v3) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_env_record_has_binding_1_3 v2 v3 (F.env_record_object_2 v4 v5)) v6) :=
  one (Applies.useFamily17 (Family17.red_spec_env_record_has_binding_1_object v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_spec_env_record_create_mutable_binding (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_env_loc) (v3 : E .t_string) (v4 : E (.opt .t_bool)) (v5 : E .t_bool) (v6 : E .t_out) (v7 : E .t_env_record)
    (h0 : (v5 = (F.unsome_default_2 (F.false_0) v4))) (h1 : (holds (F.env_record_binds_3 v0 v2 v7))) (d0 : Open cfg need (.expr v0 v1 (F.spec_env_record_create_mutable_binding_1_4 v2 v3 v5 v7) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_env_record_create_mutable_binding_3 v2 v3 v4) v6) :=
  one (Applies.useFamily17 (Family17.red_spec_env_record_create_mutable_binding v0 v1 v2 v3 v4 v5 v6 v7 h0 h1)) d0
theorem red_spec_env_record_create_mutable_binding_1_decl_indom (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_env_loc) (v3 : E .t_string) (v4 : E .t_bool) (v5 : E .t_decl_env_record) (v6 : E .t_state)
    (h0 : (¬ (holds (F.decl_env_record_indom_2 v5 v3)))) (h1 : (v6 = (F.env_record_write_decl_env_5 v0 v2 v3 (F.mutability_of_bool_1 v4) (F.undef_0)))) :
    Open cfg need (.expr v0 v1 (F.spec_env_record_create_mutable_binding_1_4 v2 v3 v4 (F.env_record_decl_1 v5)) (F.out_void_1 v6)) :=
  leaf (Applies.useFamily17 (Family17.red_spec_env_record_create_mutable_binding_1_decl_indom v0 v1 v2 v3 v4 v5 v6 h0 h1))
theorem red_spec_env_record_create_mutable_binding_1_object (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_env_loc) (v4 : E .t_string) (v5 : E .t_bool) (v6 : E .t_object_loc) (v7 : E .t_bool) (v8 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_has_prop_2 v6 v4) v0)) (d1 : Open cfg need (.expr v1 v2 (F.spec_env_record_create_mutable_binding_2_5 v3 v4 v5 v6 v0) v8)) :
    Open cfg need (.expr v1 v2 (F.spec_env_record_create_mutable_binding_1_4 v3 v4 v5 (F.env_record_object_2 v6 v7)) v8) :=
  two (Applies.useFamily17 (Family17.red_spec_env_record_create_mutable_binding_1_object v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_spec_env_record_create_mutable_binding_obj_2 (v0 : E .t_attributes) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_env_loc) (v4 : E .t_string) (v5 : E .t_bool) (v6 : E .t_object_loc) (v7 : E .t_state) (v8 : E .t_out) (v9 : E .t_out)
    (h0 : (v0 = (F.attributes_data_intro_4 (F.undef_0) (F.true_0) (F.true_0) v5))) (d0 : Open cfg need (.expr v7 v2 (F.spec_object_define_own_prop_4 v6 v4 v0 (F.throw_true_0)) v8)) (d1 : Open cfg need (.expr v7 v2 (F.spec_env_record_create_mutable_binding_3_1 v8) v9)) :
    Open cfg need (.expr v1 v2 (F.spec_env_record_create_mutable_binding_2_5 v3 v4 v5 v6 (F.out_ter_2 v7 (F.false_0))) v9) :=
  two (Applies.useFamily17 (Family17.red_spec_env_record_create_mutable_binding_obj_2 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0)) d0 d1
theorem red_spec_env_record_create_mutable_binding_obj_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue)
     :
    Open cfg need (.expr v0 v2 (F.spec_env_record_create_mutable_binding_3_1 (F.out_ter_2 v1 v3)) (F.out_void_1 v1)) :=
  leaf (Applies.useFamily17 (Family17.red_spec_env_record_create_mutable_binding_obj_3 v0 v1 v2 v3))
theorem red_spec_env_record_set_mutable_binding (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_env_loc) (v3 : E .t_string) (v4 : E .t_value) (v5 : E .t_bool) (v6 : E .t_out) (v7 : E .t_env_record)
    (h0 : (holds (F.env_record_binds_3 v0 v2 v7))) (d0 : Open cfg need (.expr v0 v1 (F.spec_env_record_set_mutable_binding_1_5 v2 v3 v4 v5 v7) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_env_record_set_mutable_binding_4 v2 v3 v4 v5) v6) :=
  one (Applies.useFamily17 (Family17.red_spec_env_record_set_mutable_binding v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_env_record_set_mutable_binding_1_decl_mutable (v0 : E .t_value) (v1 : E .t_mutability) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_env_loc) (v5 : E .t_string) (v6 : E .t_value) (v7 : E .t_bool) (v8 : E .t_decl_env_record) (v9 : E .t_out)
    (h0 : (holds (F.decl_env_record_binds_4 v8 v5 v1 v0))) (h1 : (holds (F.mutability_is_mutable_1 v1))) (d0 : Open cfg need (.expr v2 v3 (F.spec_returns_1 (F.out_void_1 (F.env_record_write_decl_env_5 v2 v4 v5 v1 v6))) v9)) :
    Open cfg need (.expr v2 v3 (F.spec_env_record_set_mutable_binding_1_5 v4 v5 v6 v7 (F.env_record_decl_1 v8)) v9) :=
  one (Applies.useFamily17 (Family17.red_spec_env_record_set_mutable_binding_1_decl_mutable v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0 h1)) d0
theorem red_spec_env_record_set_mutable_binding_1_decl_non_mutable (v0 : E .t_value) (v1 : E .t_mutability) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_env_loc) (v5 : E .t_string) (v6 : E .t_value) (v7 : E .t_bool) (v8 : E .t_decl_env_record) (v9 : E .t_out)
    (h0 : (holds (F.decl_env_record_binds_4 v8 v5 v1 v0))) (h1 : (¬ (holds (F.mutability_is_mutable_1 v1)))) (d0 : Open cfg need (.expr v2 v3 (F.spec_error_or_void_2 v7 (F.native_error_type_0)) v9)) :
    Open cfg need (.expr v2 v3 (F.spec_env_record_set_mutable_binding_1_5 v4 v5 v6 v7 (F.env_record_decl_1 v8)) v9) :=
  one (Applies.useFamily17 (Family17.red_spec_env_record_set_mutable_binding_1_decl_non_mutable v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0 h1)) d0
theorem red_spec_env_record_set_mutable_binding_1_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_env_loc) (v3 : E .t_string) (v4 : E .t_value) (v5 : E .t_bool) (v6 : E .t_object_loc) (v7 : E .t_bool) (v8 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_put_4 v6 v3 v4 v5) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_env_record_set_mutable_binding_1_5 v2 v3 v4 v5 (F.env_record_object_2 v6 v7)) v8) :=
  one (Applies.useFamily17 (Family17.red_spec_env_record_set_mutable_binding_1_object v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0
theorem red_spec_env_record_get_binding_value (v0 : E .t_env_record) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_env_loc) (v4 : E .t_string) (v5 : E .t_bool) (v6 : E .t_out)
    (h0 : (holds (F.env_record_binds_3 v1 v3 v0))) (d0 : Open cfg need (.expr v1 v2 (F.spec_env_record_get_binding_value_1_4 v3 v4 v5 v0) v6)) :
    Open cfg need (.expr v1 v2 (F.spec_env_record_get_binding_value_3 v3 v4 v5) v6) :=
  one (Applies.useFamily17 (Family17.red_spec_env_record_get_binding_value v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_env_record_get_binding_value_1_decl_uninitialized (v0 : E .t_mutability) (v1 : E .t_value) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_env_loc) (v5 : E .t_string) (v6 : E .t_bool) (v7 : E .t_decl_env_record) (v8 : E .t_out)
    (h0 : (holds (F.decl_env_record_binds_4 v7 v5 v0 v1))) (h1 : (v0 = (F.mutability_uninitialized_immutable_0))) (d0 : Open cfg need (.expr v2 v3 (F.spec_error_or_cst_3 v6 (F.native_error_ref_0) (F.undef_0)) v8)) :
    Open cfg need (.expr v2 v3 (F.spec_env_record_get_binding_value_1_4 v4 v5 v6 (F.env_record_decl_1 v7)) v8) :=
  one (Applies.useFamily17 (Family17.red_spec_env_record_get_binding_value_1_decl_uninitialized v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1)) d0
theorem red_spec_env_record_get_binding_value_1_decl_initialized (v0 : E .t_mutability) (v1 : E .t_value) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_env_loc) (v5 : E .t_string) (v6 : E .t_bool) (v7 : E .t_decl_env_record) (v8 : E .t_out)
    (h0 : (holds (F.decl_env_record_binds_4 v7 v5 v0 v1))) (h1 : (v0 ≠ (F.mutability_uninitialized_immutable_0))) (d0 : Open cfg need (.expr v2 v3 (F.spec_returns_1 (F.out_ter_2 v2 v1)) v8)) :
    Open cfg need (.expr v2 v3 (F.spec_env_record_get_binding_value_1_4 v4 v5 v6 (F.env_record_decl_1 v7)) v8) :=
  one (Applies.useFamily17 (Family17.red_spec_env_record_get_binding_value_1_decl_initialized v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1)) d0
theorem red_spec_env_record_get_binding_value_1_object (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_env_loc) (v4 : E .t_string) (v5 : E .t_bool) (v6 : E .t_object_loc) (v7 : E .t_bool) (v8 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_has_prop_2 v6 v4) v0)) (d1 : Open cfg need (.expr v1 v2 (F.spec_env_record_get_binding_value_2_4 v4 v5 v6 v0) v8)) :
    Open cfg need (.expr v1 v2 (F.spec_env_record_get_binding_value_1_4 v3 v4 v5 (F.env_record_object_2 v6 v7)) v8) :=
  two (Applies.useFamily18 (Family18.red_spec_env_record_get_binding_value_1_object v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_spec_env_record_get_binding_value_obj_2_false (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_string) (v3 : E .t_bool) (v4 : E .t_object_loc) (v5 : E .t_state) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v5 v1 (F.spec_error_or_cst_3 v3 (F.native_error_ref_0) (F.undef_0)) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_env_record_get_binding_value_2_4 v2 v3 v4 (F.out_ter_2 v5 (F.false_0))) v6) :=
  one (Applies.useFamily18 (Family18.red_spec_env_record_get_binding_value_obj_2_false v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_spec_env_record_get_binding_value_obj_2_true (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_string) (v3 : E .t_bool) (v4 : E .t_object_loc) (v5 : E .t_state) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v5 v1 (F.spec_object_get_2 v4 v2) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_env_record_get_binding_value_2_4 v2 v3 v4 (F.out_ter_2 v5 (F.true_0))) v6) :=
  one (Applies.useFamily18 (Family18.red_spec_env_record_get_binding_value_obj_2_true v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_spec_env_record_delete_binding (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_env_loc) (v3 : E .t_string) (v4 : E .t_out) (v5 : E .t_env_record)
    (h0 : (holds (F.env_record_binds_3 v0 v2 v5))) (d0 : Open cfg need (.expr v0 v1 (F.spec_env_record_delete_binding_1_3 v2 v3 v5) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_env_record_delete_binding_2 v2 v3) v4) :=
  one (Applies.useFamily18 (Family18.red_spec_env_record_delete_binding v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_env_record_delete_binding_1_decl_indom (v0 : E .t_mutability) (v1 : E .t_value) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_env_loc) (v5 : E .t_string) (v6 : E .t_decl_env_record) (v7 : E .t_state) (v8 : E .t_bool)
    (h0 : (holds (F.decl_env_record_binds_4 v6 v5 v0 v1))) (h1 : (choose (v0 = (F.mutability_deletable_0)) ((v7 = (F.env_record_write_3 v2 v4 (F.decl_env_record_rem_2 v6 v5))) ∧ (v8 = (F.true_0))) ((v7 = v2) ∧ (v8 = (F.false_0))))) :
    Open cfg need (.expr v2 v3 (F.spec_env_record_delete_binding_1_3 v4 v5 (F.env_record_decl_1 v6)) (F.out_ter_2 v7 v8)) :=
  leaf (Applies.useFamily18 (Family18.red_spec_env_record_delete_binding_1_decl_indom v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1))
theorem red_spec_env_record_delete_binding_1_decl_not_indom (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_env_loc) (v3 : E .t_string) (v4 : E .t_decl_env_record)
    (h0 : (¬ (holds (F.decl_env_record_indom_2 v4 v3)))) :
    Open cfg need (.expr v0 v1 (F.spec_env_record_delete_binding_1_3 v2 v3 (F.env_record_decl_1 v4)) (F.out_ter_2 v0 (F.true_0))) :=
  leaf (Applies.useFamily18 (Family18.red_spec_env_record_delete_binding_1_decl_not_indom v0 v1 v2 v3 v4 h0))
theorem red_spec_env_record_delete_binding_1_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_env_loc) (v3 : E .t_string) (v4 : E .t_object_loc) (v5 : E .t_bool) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_delete_3 v4 v3 (F.throw_false_0)) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_env_record_delete_binding_1_3 v2 v3 (F.env_record_object_2 v4 v5)) v6) :=
  one (Applies.useFamily18 (Family18.red_spec_env_record_delete_binding_1_object v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_spec_env_record_implicit_this_value (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_env_loc) (v3 : E .t_out) (v4 : E .t_env_record)
    (h0 : (holds (F.env_record_binds_3 v0 v2 v4))) (d0 : Open cfg need (.expr v0 v1 (F.spec_env_record_implicit_this_value_1_2 v2 v4) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_env_record_implicit_this_value_1 v2) v3) :=
  one (Applies.useFamily18 (Family18.red_spec_env_record_implicit_this_value v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_env_record_implicit_this_value_1_decl (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_env_loc) (v3 : E .t_decl_env_record)
     :
    Open cfg need (.expr v0 v1 (F.spec_env_record_implicit_this_value_1_2 v2 (F.env_record_decl_1 v3)) (F.out_ter_2 v0 (F.undef_0))) :=
  leaf (Applies.useFamily18 (Family18.red_spec_env_record_implicit_this_value_1_decl v0 v1 v2 v3))
theorem red_spec_env_record_implicit_this_value_1_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_env_loc) (v3 : E .t_object_loc) (v4 : E .t_bool) (v5 : E .t_value)
    (h0 : (v5 = (choose (α := E .t_value) (holds v4) v3 (F.undef_0)))) :
    Open cfg need (.expr v0 v1 (F.spec_env_record_implicit_this_value_1_2 v2 (F.env_record_object_2 v3 v4)) (F.out_ter_2 v0 v5)) :=
  leaf (Applies.useFamily18 (Family18.red_spec_env_record_implicit_this_value_1_object v0 v1 v2 v3 v4 v5 h0))
theorem red_spec_env_record_create_immutable_binding (v0 : E .t_decl_env_record) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_env_loc) (v4 : E .t_string) (v5 : E .t_state)
    (h0 : (holds (F.env_record_binds_3 v1 v3 (F.env_record_decl_1 v0)))) (h1 : (¬ (holds (F.decl_env_record_indom_2 v0 v4)))) (h2 : (v5 = (F.env_record_write_decl_env_5 v1 v3 v4 (F.mutability_uninitialized_immutable_0) (F.undef_0)))) :
    Open cfg need (.expr v1 v2 (F.spec_env_record_create_immutable_binding_2 v3 v4) (F.out_void_1 v5)) :=
  leaf (Applies.useFamily18 (Family18.red_spec_env_record_create_immutable_binding v0 v1 v2 v3 v4 v5 h0 h1 h2))
theorem red_spec_env_record_initialize_immutable_binding (v0 : E .t_decl_env_record) (v1 : E .t_value) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_env_loc) (v5 : E .t_string) (v6 : E .t_value) (v7 : E .t_state)
    (h0 : (holds (F.env_record_binds_3 v2 v4 (F.env_record_decl_1 v0)))) (h1 : (holds (F.decl_env_record_binds_4 v0 v5 (F.mutability_uninitialized_immutable_0) v1))) (h2 : (v7 = (F.env_record_write_decl_env_5 v2 v4 v5 (F.mutability_immutable_0) v6))) :
    Open cfg need (.expr v2 v3 (F.spec_env_record_initialize_immutable_binding_3 v4 v5 v6) (F.out_void_1 v7)) :=
  leaf (Applies.useFamily18 (Family18.red_spec_env_record_initialize_immutable_binding v0 v1 v2 v3 v4 v5 v6 v7 h0 h1 h2))
theorem red_spec_env_record_create_set_mutable_binding (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_env_loc) (v3 : E .t_string) (v4 : E (.opt .t_bool)) (v5 : E .t_value) (v6 : E .t_bool) (v7 : E .t_out) (v8 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_env_record_create_mutable_binding_3 v2 v3 v4) v8)) (d1 : Open cfg need (.expr v0 v1 (F.spec_env_record_create_set_mutable_binding_1_5 v8 v2 v3 v5 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_env_record_create_set_mutable_binding_5 v2 v3 v4 v5 v6) v7) :=
  two (Applies.useFamily18 (Family18.red_spec_env_record_create_set_mutable_binding v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_spec_env_record_create_set_mutable_binding_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_env_loc) (v4 : E .t_string) (v5 : E .t_value) (v6 : E .t_bool) (v7 : E .t_out)
    (d0 : Open cfg need (.expr v0 v2 (F.spec_env_record_set_mutable_binding_4 v3 v4 v5 v6) v7)) :
    Open cfg need (.expr v1 v2 (F.spec_env_record_create_set_mutable_binding_1_5 (F.out_void_1 v0) v3 v4 v5 v6) v7) :=
  one (Applies.useFamily18 (Family18.red_spec_env_record_create_set_mutable_binding_1 v0 v1 v2 v3 v4 v5 v6 v7)) d0
theorem red_spec_entering_eval_code (v0 : E .t_bool) (v1 : E .t_execution_ctx) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_bool) (v5 : E .t_funcbody) (v6 : E .t_ext_expr) (v7 : E .t_out)
    (h0 : (v0 = (F.sym1019 (F.funcbody_is_strict_1 v5) (F.sym39 v4 (F.execution_ctx_strict_1 v3))))) (h1 : (v1 = (choose (holds v4) v3 (F.execution_ctx_initial_1 v0)))) (d0 : Open cfg need (.expr v2 v1 (F.spec_entering_eval_code_1_3 v5 v6 v0) v7)) :
    Open cfg need (.expr v2 v3 (F.spec_entering_eval_code_3 v4 v5 v6) v7) :=
  one (Applies.useFamily18 (Family18.red_spec_entering_eval_code v0 v1 v2 v3 v4 v5 v6 v7 h0 h1)) d0
theorem red_spec_entering_eval_code_1 (v0 : E .t_bool) (v1 : E (.seq .t_env_loc)) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_out) (v5 : E .t_state) (v6 : E .t_execution_ctx) (v7 : E .t_funcbody) (v8 : E .t_ext_expr) (v9 : E .t_out)
    (h0 : ((F.sym42 v1 v2) = (choose (holds v0) (F.lexical_env_alloc_decl_2 v5 (F.execution_ctx_lexical_env_1 v6)) (F.sym42 (F.execution_ctx_lexical_env_1 v6) v5)))) (h1 : (v3 = (choose (holds v0) (F.execution_ctx_with_lex_same_2 v6 v1) v6))) (d0 : Open cfg need (.expr v2 v3 (F.spec_binding_inst_4 (F.codetype_eval_0) (F.None_0) (F.funcbody_prog_1 v7) (F.nil_0)) v4)) (d1 : Open cfg need (.expr v2 v3 (F.spec_entering_eval_code_2_2 v4 v8) v9)) :
    Open cfg need (.expr v5 v6 (F.spec_entering_eval_code_1_3 v7 v8 v0) v9) :=
  two (Applies.useFamily18 (Family18.red_spec_entering_eval_code_1 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0 h1)) d0 d1
theorem red_spec_entering_eval_code_2 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_state) (v3 : E .t_ext_expr) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v2 v1 v3 v4)) :
    Open cfg need (.expr v0 v1 (F.spec_entering_eval_code_2_2 (F.out_void_1 v2) v3) v4) :=
  one (Applies.useFamily18 (Family18.red_spec_entering_eval_code_2 v0 v1 v2 v3 v4)) d0
theorem red_spec_entering_func_code (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E (.seq .t_value)) (v5 : E .t_funcbody) (v6 : E .t_bool) (v7 : E .t_ext_expr) (v8 : E .t_out)
    (h0 : (holds (F.object_method_4 (F.object_code__0) v0 v2 (F.Some_1 v5)))) (h1 : (v6 = (F.funcbody_is_strict_1 v5))) (d0 : Open cfg need (.expr v0 v1 (F.spec_entering_func_code_1_6 v2 v4 v5 v3 v6 v7) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_entering_func_code_4 v2 v3 v4 v7) v8) :=
  one (Applies.useFamily18 (Family18.red_spec_entering_func_code v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1)) d0
theorem red_spec_entering_func_code_1_strict (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_value)) (v4 : E .t_funcbody) (v5 : E .t_value) (v6 : E .t_ext_expr) (v7 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_entering_func_code_3_6 v2 v3 (F.true_0) v4 v5 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_entering_func_code_1_6 v2 v3 v4 v5 (F.strictness_true_0) v6) v7) :=
  one (Applies.useFamily18 (Family18.red_spec_entering_func_code_1_strict v0 v1 v2 v3 v4 v5 v6 v7)) d0
theorem red_spec_entering_func_code_1_null_or_undef (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_value)) (v4 : E .t_funcbody) (v5 : E .t_value) (v6 : E .t_ext_expr) (v7 : E .t_out)
    (h0 : ((v5 = (F.null_0)) ∨ (v5 = (F.undef_0)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_entering_func_code_3_6 v2 v3 (F.false_0) v4 (F.prealloc_global_0) v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_entering_func_code_1_6 v2 v3 v4 v5 (F.strictness_false_0) v6) v7) :=
  one (Applies.useFamily18 (Family18.red_spec_entering_func_code_1_null_or_undef v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_entering_func_code_1_not_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_value)) (v4 : E .t_funcbody) (v5 : E .t_value) (v6 : E .t_out) (v7 : E .t_ext_expr) (v8 : E .t_out)
    (h0 : ((v5 ≠ (F.null_0)) ∧ ((v5 ≠ (F.undef_0)) ∧ ((F.type_of_1 v5) ≠ (F.type_object_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_to_object_1 v5) v6)) (d1 : Open cfg need (.expr v0 v1 (F.spec_entering_func_code_2_5 v2 v3 v4 v6 v7) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_entering_func_code_1_6 v2 v3 v4 v5 (F.strictness_false_0) v7) v8) :=
  two (Applies.useFamily18 (Family18.red_spec_entering_func_code_1_not_object v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0 d1
theorem red_spec_entering_func_code_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.seq .t_value)) (v5 : E .t_funcbody) (v6 : E .t_value) (v7 : E .t_ext_expr) (v8 : E .t_out)
    (d0 : Open cfg need (.expr v0 v2 (F.spec_entering_func_code_3_6 v3 v4 (F.strictness_false_0) v5 v6 v7) v8)) :
    Open cfg need (.expr v1 v2 (F.spec_entering_func_code_2_5 v3 v4 v5 (F.out_ter_2 v0 v6) v7) v8) :=
  one (Applies.useFamily18 (Family18.red_spec_entering_func_code_2 v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0
theorem red_spec_entering_func_code_1_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_value)) (v4 : E .t_funcbody) (v5 : E .t_object_loc) (v6 : E .t_ext_expr) (v7 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_entering_func_code_3_6 v2 v3 (F.strictness_false_0) v4 v5 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_entering_func_code_1_6 v2 v3 v4 v5 (F.strictness_false_0) v6) v7) :=
  one (Applies.useFamily18 (Family18.red_spec_entering_func_code_1_object v0 v1 v2 v3 v4 v5 v6 v7)) d0
theorem red_spec_entering_func_code_3 (v0 : E (.seq .t_env_loc)) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_out) (v4 : E .t_state) (v5 : E .t_execution_ctx) (v6 : E .t_object_loc) (v7 : E (.seq .t_value)) (v8 : E .t_bool) (v9 : E .t_funcbody) (v10 : E .t_value) (v11 : E (.seq .t_env_loc)) (v12 : E .t_ext_expr) (v13 : E .t_out)
    (h0 : (holds (F.object_method_4 (F.object_scope__0) v4 v6 (F.Some_1 v11)))) (h1 : ((F.sym42 v0 v1) = (F.lexical_env_alloc_decl_2 v4 v11))) (h2 : (v2 = (F.execution_ctx_intro_same_3 v0 v10 v8))) (d0 : Open cfg need (.expr v1 v2 (F.spec_binding_inst_4 (F.codetype_func_0) (F.Some_1 v6) (F.funcbody_prog_1 v9) v7) v3)) (d1 : Open cfg need (.expr v1 v2 (F.spec_entering_func_code_4_2 v3 v12) v13)) :
    Open cfg need (.expr v4 v5 (F.spec_entering_func_code_3_6 v6 v7 v8 v9 v10 v12) v13) :=
  two (Applies.useFamily18 (Family18.red_spec_entering_func_code_3 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 h0 h1 h2)) d0 d1
theorem red_spec_entering_func_code_4 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_ext_expr) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 v3 v4)) :
    Open cfg need (.expr v0 v2 (F.spec_entering_func_code_4_2 (F.out_void_1 v1) v3) v4) :=
  one (Applies.useFamily19 (Family19.red_spec_entering_func_code_4 v0 v1 v2 v3 v4)) d0
theorem red_spec_binding_inst_formal_params_empty (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_value)) (v3 : E .t_env_loc) (v4 : E .t_bool)
     :
    Open cfg need (.expr v0 v1 (F.spec_binding_inst_formal_params_4 v2 v3 (F.nil_0) v4) (F.out_void_1 v0)) :=
  leaf (Applies.useFamily19 (Family19.red_spec_binding_inst_formal_params_empty v0 v1 v2 v3 v4))
theorem red_spec_binding_inst_formal_params_non_empty (v0 : E .t_value) (v1 : E (.seq .t_value)) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E (.seq .t_value)) (v5 : E .t_env_loc) (v6 : E .t_string) (v7 : E (.seq .t_string)) (v8 : E .t_bool) (v9 : E .t_out) (v10 : E .t_out)
    (h0 : (((v4 = (F.nil_0)) ∧ ((v0 = (F.undef_0)) ∧ (v1 = (F.nil_0)))) ∨ (v4 = (F.sym47 v0 v1)))) (d0 : Open cfg need (.expr v2 v3 (F.spec_env_record_has_binding_2 v5 v6) v9)) (d1 : Open cfg need (.expr v2 v3 (F.spec_binding_inst_formal_params_1_7 v1 v5 v6 v7 v8 v0 v9) v10)) :
    Open cfg need (.expr v2 v3 (F.spec_binding_inst_formal_params_4 v4 v5 (F.sym47 v6 v7) v8) v10) :=
  two (Applies.useFamily19 (Family19.red_spec_binding_inst_formal_params_non_empty v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 h0)) d0 d1
theorem red_spec_binding_inst_formal_params_1_not_declared (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E (.seq .t_value)) (v4 : E .t_env_loc) (v5 : E .t_string) (v6 : E (.seq .t_string)) (v7 : E .t_bool) (v8 : E .t_value) (v9 : E .t_out) (v10 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_env_record_create_mutable_binding_3 v4 v5 (F.None_0)) v10)) (d1 : Open cfg need (.expr v1 v2 (F.spec_binding_inst_formal_params_2_7 v3 v4 v5 v6 v7 v8 v10) v9)) :
    Open cfg need (.expr v0 v2 (F.spec_binding_inst_formal_params_1_7 v3 v4 v5 v6 v7 v8 (F.out_ter_2 v1 (F.false_0))) v9) :=
  two (Applies.useFamily19 (Family19.red_spec_binding_inst_formal_params_1_not_declared v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10)) d0 d1
theorem red_spec_binding_inst_formal_params_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E (.seq .t_value)) (v4 : E .t_env_loc) (v5 : E .t_string) (v6 : E (.seq .t_string)) (v7 : E .t_bool) (v8 : E .t_value) (v9 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_binding_inst_formal_params_3_6 v3 v4 v5 v6 v7 v8) v9)) :
    Open cfg need (.expr v0 v2 (F.spec_binding_inst_formal_params_2_7 v3 v4 v5 v6 v7 v8 (F.out_void_1 v1)) v9) :=
  one (Applies.useFamily19 (Family19.red_spec_binding_inst_formal_params_2 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0
theorem red_spec_binding_inst_formal_params_1_declared (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E (.seq .t_value)) (v4 : E .t_env_loc) (v5 : E .t_string) (v6 : E (.seq .t_string)) (v7 : E .t_bool) (v8 : E .t_value) (v9 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_binding_inst_formal_params_3_6 v3 v4 v5 v6 v7 v8) v9)) :
    Open cfg need (.expr v0 v2 (F.spec_binding_inst_formal_params_1_7 v3 v4 v5 v6 v7 v8 (F.out_ter_2 v1 (F.true_0))) v9) :=
  one (Applies.useFamily19 (Family19.red_spec_binding_inst_formal_params_1_declared v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0
theorem red_spec_binding_inst_formal_params_3 (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E (.seq .t_value)) (v4 : E .t_env_loc) (v5 : E .t_string) (v6 : E (.seq .t_string)) (v7 : E .t_bool) (v8 : E .t_value) (v9 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_env_record_set_mutable_binding_4 v4 v5 v8 v7) v0)) (d1 : Open cfg need (.expr v1 v2 (F.spec_binding_inst_formal_params_4_5 v3 v4 v6 v7 v0) v9)) :
    Open cfg need (.expr v1 v2 (F.spec_binding_inst_formal_params_3_6 v3 v4 v5 v6 v7 v8) v9) :=
  two (Applies.useFamily19 (Family19.red_spec_binding_inst_formal_params_3 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0 d1
theorem red_spec_binding_inst_formal_params_4 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E (.seq .t_value)) (v4 : E .t_env_loc) (v5 : E (.seq .t_string)) (v6 : E .t_bool) (v7 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_binding_inst_formal_params_4 v3 v4 v5 v6) v7)) :
    Open cfg need (.expr v0 v2 (F.spec_binding_inst_formal_params_4_5 v3 v4 v5 v6 (F.out_void_1 v1)) v7) :=
  one (Applies.useFamily19 (Family19.red_spec_binding_inst_formal_params_4 v0 v1 v2 v3 v4 v5 v6 v7)) d0
theorem red_spec_binding_inst_function_decls_nil (v0 : E .t_env_loc) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_bool) (v4 : E .t_bool)
     :
    Open cfg need (.expr v1 v2 (F.spec_binding_inst_function_decls_4 v0 (F.nil_0) v3 v4) (F.out_void_1 v1)) :=
  leaf (Applies.useFamily19 (Family19.red_spec_binding_inst_function_decls_nil v0 v1 v2 v3 v4))
theorem red_spec_binding_inst_function_decls_cons (v0 : E .t_bool) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_env_loc) (v4 : E .t_funcdecl) (v5 : E (.seq .t_funcdecl)) (v6 : E .t_bool) (v7 : E .t_bool) (v8 : E .t_out) (v9 : E .t_out)
    (h0 : (v0 = (F.funcbody_is_strict_1 (F.funcdecl_body_1 v4)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_creating_function_object_4 (F.funcdecl_parameters_1 v4) (F.funcdecl_body_1 v4) (F.execution_ctx_variable_env_1 v2) v0) v8)) (d1 : Open cfg need (.expr v1 v2 (F.spec_binding_inst_function_decls_1_6 v3 v4 v5 v6 v7 v8) v9)) :
    Open cfg need (.expr v1 v2 (F.spec_binding_inst_function_decls_4 v3 (F.sym47 v4 v5) v6 v7) v9) :=
  two (Applies.useFamily19 (Family19.red_spec_binding_inst_function_decls_cons v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0)) d0 d1
theorem red_spec_binding_inst_function_decls_1 (v0 : E .t_out) (v1 : E .t_env_loc) (v2 : E .t_state) (v3 : E .t_state) (v4 : E .t_execution_ctx) (v5 : E .t_funcdecl) (v6 : E (.seq .t_funcdecl)) (v7 : E .t_bool) (v8 : E .t_object_loc) (v9 : E .t_bool) (v10 : E .t_out)
    (d0 : Open cfg need (.expr v3 v4 (F.spec_env_record_has_binding_2 v1 (F.funcdecl_name_1 v5)) v0)) (d1 : Open cfg need (.expr v3 v4 (F.spec_binding_inst_function_decls_2_7 v1 v5 v6 v7 v8 v9 v0) v10)) :
    Open cfg need (.expr v2 v4 (F.spec_binding_inst_function_decls_1_6 v1 v5 v6 v7 v9 (F.out_ter_2 v3 v8)) v10) :=
  two (Applies.useFamily19 (Family19.red_spec_binding_inst_function_decls_1 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10)) d0 d1
theorem red_spec_binding_inst_function_decls_2_false (v0 : E .t_out) (v1 : E .t_env_loc) (v2 : E .t_state) (v3 : E .t_state) (v4 : E .t_execution_ctx) (v5 : E .t_funcdecl) (v6 : E (.seq .t_funcdecl)) (v7 : E .t_bool) (v8 : E .t_object_loc) (v9 : E .t_bool) (v10 : E .t_out)
    (d0 : Open cfg need (.expr v3 v4 (F.spec_env_record_create_mutable_binding_3 v1 (F.funcdecl_name_1 v5) (F.Some_1 v9)) v0)) (d1 : Open cfg need (.expr v3 v4 (F.spec_binding_inst_function_decls_4_7 v1 v5 v6 v7 v8 v9 v0) v10)) :
    Open cfg need (.expr v2 v4 (F.spec_binding_inst_function_decls_2_7 v1 v5 v6 v7 v8 v9 (F.out_ter_2 v3 (F.false_0))) v10) :=
  two (Applies.useFamily19 (Family19.red_spec_binding_inst_function_decls_2_false v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10)) d0 d1
theorem red_spec_binding_inst_function_decls_2_true_global (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_funcdecl) (v4 : E (.seq .t_funcdecl)) (v5 : E .t_bool) (v6 : E .t_object_loc) (v7 : E .t_bool) (v8 : E (.reply .t_full_descriptor)) (v9 : E .t_out)
    (d0 : Open cfg need (.spec v1 v2 (F.spec_object_get_prop_2 (F.prealloc_global_0) (F.funcdecl_name_1 v3)) v8)) (d1 : Open cfg need (.expr v1 v2 (F.spec_binding_inst_function_decls_3_6 v3 v4 v5 v6 v7 v8) v9)) :
    Open cfg need (.expr v0 v2 (F.spec_binding_inst_function_decls_2_7 (F.env_loc_global_env_record_0) v3 v4 v5 v6 v7 (F.out_ter_2 v1 (F.true_0))) v9) :=
  two (Applies.useFamily19 (Family19.red_spec_binding_inst_function_decls_2_true_global v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0 d1
theorem red_spec_binding_inst_function_decls_3_true (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_funcdecl) (v4 : E (.seq .t_funcdecl)) (v5 : E .t_bool) (v6 : E .t_object_loc) (v7 : E .t_bool) (v8 : E .t_attributes) (v9 : E .t_descriptor) (v10 : E .t_out) (v11 : E .t_out)
    (h0 : ((F.attributes_configurable_1 v8) = (F.true_0))) (h1 : (v9 = (F.attributes_data_intro_4 (F.undef_0) (F.true_0) (F.true_0) v7))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_4 (F.prealloc_global_0) (F.funcdecl_name_1 v3) v9 (F.true_0)) v10)) (d1 : Open cfg need (.expr v1 v2 (F.spec_binding_inst_function_decls_4_7 (F.env_loc_global_env_record_0) v3 v4 v5 v6 v7 v10) v11)) :
    Open cfg need (.expr v0 v2 (F.spec_binding_inst_function_decls_3_6 v3 v4 v5 v6 v7 (F.ret_2 v1 (F.full_descriptor_some_1 v8))) v11) :=
  two (Applies.useFamily19 (Family19.red_spec_binding_inst_function_decls_3_true v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 h0 h1)) d0 d1
theorem red_spec_binding_inst_function_decls_4 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_env_loc) (v4 : E .t_funcdecl) (v5 : E (.seq .t_funcdecl)) (v6 : E .t_bool) (v7 : E .t_object_loc) (v8 : E .t_bool) (v9 : E .t_resvalue) (v10 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_binding_inst_function_decls_5_6 v3 v4 v5 v6 v7 v8) v10)) :
    Open cfg need (.expr v0 v2 (F.spec_binding_inst_function_decls_4_7 v3 v4 v5 v6 v7 v8 (F.out_ter_2 v1 v9)) v10) :=
  one (Applies.useFamily19 (Family19.red_spec_binding_inst_function_decls_4 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10)) d0
theorem red_spec_binding_inst_function_decls_3_false (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_funcdecl) (v4 : E (.seq .t_funcdecl)) (v5 : E .t_bool) (v6 : E .t_object_loc) (v7 : E .t_attributes) (v8 : E .t_bool) (v9 : E .t_out)
    (h0 : ((F.attributes_configurable_1 v7) = (F.false_0))) (d0 : Open cfg need (.expr v1 v2 (F.spec_binding_inst_function_decls_3a_6 v3 v4 v5 v6 v8 v7) v9)) :
    Open cfg need (.expr v0 v2 (F.spec_binding_inst_function_decls_3_6 v3 v4 v5 v6 v8 (F.ret_2 v1 (F.full_descriptor_some_1 v7))) v9) :=
  one (Applies.useFamily19 (Family19.red_spec_binding_inst_function_decls_3_false v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0)) d0
theorem red_spec_binding_inst_function_decls_3a_type_error (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_funcdecl) (v3 : E (.seq .t_funcdecl)) (v4 : E .t_bool) (v5 : E .t_object_loc) (v6 : E .t_attributes) (v7 : E .t_bool) (v8 : E .t_out)
    (h0 : ((holds (F.descriptor_is_accessor_1 v6)) ∨ (((F.attributes_writable_1 v6) = (F.false_0)) ∨ ((F.attributes_enumerable_1 v6) = (F.false_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_binding_inst_function_decls_3a_6 v2 v3 v4 v5 v7 v6) v8) :=
  one (Applies.useFamily19 (Family19.red_spec_binding_inst_function_decls_3a_type_error v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0
theorem red_spec_binding_inst_function_decls_3a_no_error (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_funcdecl) (v3 : E (.seq .t_funcdecl)) (v4 : E .t_bool) (v5 : E .t_object_loc) (v6 : E .t_attributes) (v7 : E .t_bool) (v8 : E .t_out)
    (h0 : (¬ ((holds (F.descriptor_is_accessor_1 v6)) ∨ (((F.attributes_writable_1 v6) = (F.false_0)) ∨ ((F.attributes_enumerable_1 v6) = (F.false_0)))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_binding_inst_function_decls_5_6 (F.env_loc_global_env_record_0) v2 v3 v4 v5 v7) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_binding_inst_function_decls_3a_6 v2 v3 v4 v5 v7 v6) v8) :=
  one (Applies.useFamily19 (Family19.red_spec_binding_inst_function_decls_3a_no_error v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0
theorem red_spec_binding_inst_function_decls_2_true (v0 : E .t_env_loc) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_funcdecl) (v5 : E (.seq .t_funcdecl)) (v6 : E .t_bool) (v7 : E .t_object_loc) (v8 : E .t_bool) (v9 : E .t_out)
    (h0 : (v0 ≠ (F.env_loc_global_env_record_0))) (d0 : Open cfg need (.expr v2 v3 (F.spec_binding_inst_function_decls_5_6 v0 v4 v5 v6 v7 v8) v9)) :
    Open cfg need (.expr v1 v3 (F.spec_binding_inst_function_decls_2_7 v0 v4 v5 v6 v7 v8 (F.out_ter_2 v2 (F.true_0))) v9) :=
  one (Applies.useFamily19 (Family19.red_spec_binding_inst_function_decls_2_true v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0)) d0
theorem red_spec_binding_inst_function_decls_5 (v0 : E .t_out) (v1 : E .t_env_loc) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_funcdecl) (v5 : E (.seq .t_funcdecl)) (v6 : E .t_bool) (v7 : E .t_object_loc) (v8 : E .t_bool) (v9 : E .t_out)
    (d0 : Open cfg need (.expr v2 v3 (F.spec_env_record_set_mutable_binding_4 v1 (F.funcdecl_name_1 v4) (F.value_object_1 v7) v6) v0)) (d1 : Open cfg need (.expr v2 v3 (F.spec_binding_inst_function_decls_6_5 v1 v5 v6 v8 v0) v9)) :
    Open cfg need (.expr v2 v3 (F.spec_binding_inst_function_decls_5_6 v1 v4 v5 v6 v7 v8) v9) :=
  two (Applies.useFamily19 (Family19.red_spec_binding_inst_function_decls_5 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0 d1
theorem red_spec_binding_inst_function_decls_6 (v0 : E .t_env_loc) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E (.seq .t_funcdecl)) (v5 : E .t_bool) (v6 : E .t_bool) (v7 : E .t_out)
    (d0 : Open cfg need (.expr v2 v3 (F.spec_binding_inst_function_decls_4 v0 v4 v5 v6) v7)) :
    Open cfg need (.expr v1 v3 (F.spec_binding_inst_function_decls_6_5 v0 v4 v5 v6 (F.out_void_1 v2)) v7) :=
  one (Applies.useFamily19 (Family19.red_spec_binding_inst_function_decls_6 v0 v1 v2 v3 v4 v5 v6 v7)) d0
theorem red_spec_binding_inst_arg_obj (v0 : E .t_bool) (v1 : E .t_out) (v2 : E .t_env_loc) (v3 : E .t_state) (v4 : E .t_execution_ctx) (v5 : E .t_object_loc) (v6 : E (.seq .t_string)) (v7 : E (.seq .t_value)) (v8 : E .t_out)
    (d0 : Open cfg need (.expr v3 v4 (F.spec_create_arguments_object_5 v5 v6 v7 (F.execution_ctx_variable_env_1 v4) v0) v1)) (d1 : Open cfg need (.expr v3 v4 (F.spec_binding_inst_arg_obj_1_3 v2 v0 v1) v8)) :
    Open cfg need (.expr v3 v4 (F.spec_binding_inst_arg_obj_5 v5 v6 v7 v2 v0) v8) :=
  two (Applies.useFamily19 (Family19.red_spec_binding_inst_arg_obj v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_spec_binding_inst_arg_obj_1_strict (v0 : E .t_out) (v1 : E .t_env_loc) (v2 : E .t_state) (v3 : E .t_state) (v4 : E .t_execution_ctx) (v5 : E .t_object_loc) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v3 v4 (F.spec_env_record_create_immutable_binding_2 v1 (F.lit19)) v0)) (d1 : Open cfg need (.expr v3 v4 (F.spec_binding_inst_arg_obj_2_3 v1 v5 v0) v6)) :
    Open cfg need (.expr v2 v4 (F.spec_binding_inst_arg_obj_1_3 v1 (F.true_0) (F.out_ter_2 v3 v5)) v6) :=
  two (Applies.useFamily19 (Family19.red_spec_binding_inst_arg_obj_1_strict v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_binding_inst_arg_obj_2 (v0 : E .t_env_loc) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_object_loc) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v2 v3 (F.spec_env_record_initialize_immutable_binding_3 v0 (F.lit19) (F.value_object_1 v4)) v5)) :
    Open cfg need (.expr v1 v3 (F.spec_binding_inst_arg_obj_2_3 v0 v4 (F.out_void_1 v2)) v5) :=
  one (Applies.useFamily19 (Family19.red_spec_binding_inst_arg_obj_2 v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_binding_inst_arg_obj_1_not_strict (v0 : E .t_env_loc) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_object_loc) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v2 v3 (F.spec_env_record_create_set_mutable_binding_5 v0 (F.lit19) (F.None_0) v4 (F.false_0)) v5)) :
    Open cfg need (.expr v1 v3 (F.spec_binding_inst_arg_obj_1_3 v0 (F.false_0) (F.out_ter_2 v2 v4)) v5) :=
  one (Applies.useFamily20 (Family20.red_spec_binding_inst_arg_obj_1_not_strict v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_binding_inst_var_decls_nil (v0 : E .t_env_loc) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_bool) (v4 : E .t_bool)
     :
    Open cfg need (.expr v1 v2 (F.spec_binding_inst_var_decls_4 v0 (F.nil_0) v3 v4) (F.out_void_1 v1)) :=
  leaf (Applies.useFamily20 (Family20.red_spec_binding_inst_var_decls_nil v0 v1 v2 v3 v4))
theorem red_spec_binding_inst_var_decls_cons (v0 : E .t_out) (v1 : E .t_env_loc) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_string) (v5 : E (.seq .t_string)) (v6 : E .t_bool) (v7 : E .t_bool) (v8 : E .t_out)
    (d0 : Open cfg need (.expr v2 v3 (F.spec_env_record_has_binding_2 v1 v4) v0)) (d1 : Open cfg need (.expr v2 v3 (F.spec_binding_inst_var_decls_1_6 v1 v4 v5 v6 v7 v0) v8)) :
    Open cfg need (.expr v2 v3 (F.spec_binding_inst_var_decls_4 v1 (F.sym47 v4 v5) v6 v7) v8) :=
  two (Applies.useFamily20 (Family20.red_spec_binding_inst_var_decls_cons v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_spec_binding_inst_var_decls_1_true (v0 : E .t_env_loc) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_string) (v5 : E (.seq .t_string)) (v6 : E .t_bool) (v7 : E .t_bool) (v8 : E .t_out)
    (d0 : Open cfg need (.expr v2 v3 (F.spec_binding_inst_var_decls_4 v0 v5 v6 v7) v8)) :
    Open cfg need (.expr v1 v3 (F.spec_binding_inst_var_decls_1_6 v0 v4 v5 v6 v7 (F.out_ter_2 v2 (F.true_0))) v8) :=
  one (Applies.useFamily20 (Family20.red_spec_binding_inst_var_decls_1_true v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0
theorem red_spec_binding_inst_var_decls_1_false (v0 : E .t_out) (v1 : E .t_env_loc) (v2 : E .t_state) (v3 : E .t_state) (v4 : E .t_execution_ctx) (v5 : E .t_string) (v6 : E (.seq .t_string)) (v7 : E .t_bool) (v8 : E .t_bool) (v9 : E .t_out)
    (d0 : Open cfg need (.expr v3 v4 (F.spec_env_record_create_set_mutable_binding_5 v1 v5 (F.Some_1 v7) (F.undef_0) v8) v0)) (d1 : Open cfg need (.expr v3 v4 (F.spec_binding_inst_var_decls_2_5 v1 v6 v7 v8 v0) v9)) :
    Open cfg need (.expr v2 v4 (F.spec_binding_inst_var_decls_1_6 v1 v5 v6 v7 v8 (F.out_ter_2 v3 (F.false_0))) v9) :=
  two (Applies.useFamily20 (Family20.red_spec_binding_inst_var_decls_1_false v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0 d1
theorem red_spec_binding_inst_var_decls_2 (v0 : E .t_env_loc) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E (.seq .t_string)) (v5 : E .t_bool) (v6 : E .t_bool) (v7 : E .t_out)
    (d0 : Open cfg need (.expr v2 v3 (F.spec_binding_inst_var_decls_4 v0 v4 v5 v6) v7)) :
    Open cfg need (.expr v1 v3 (F.spec_binding_inst_var_decls_2_5 v0 v4 v5 v6 (F.out_void_1 v2)) v7) :=
  one (Applies.useFamily20 (Family20.red_spec_binding_inst_var_decls_2 v0 v1 v2 v3 v4 v5 v6 v7)) d0
theorem red_spec_binding_inst (v0 : E .t_env_loc) (v1 : E (.seq .t_env_loc)) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_codetype) (v5 : E (.opt .t_object_loc)) (v6 : E .t_prog) (v7 : E (.seq .t_value)) (v8 : E .t_out)
    (h0 : ((F.execution_ctx_variable_env_1 v3) = (F.sym47 v0 v1))) (d0 : Open cfg need (.expr v2 v3 (F.spec_binding_inst_1_5 v4 v5 v6 v7 v0) v8)) :
    Open cfg need (.expr v2 v3 (F.spec_binding_inst_4 v4 v5 v6 v7) v8) :=
  one (Applies.useFamily20 (Family20.red_spec_binding_inst v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0
theorem red_spec_binding_inst_1_function (v0 : E .t_out) (v1 : E (.seq .t_string)) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_object_loc) (v5 : E .t_prog) (v6 : E (.seq .t_value)) (v7 : E .t_env_loc) (v8 : E .t_out)
    (h0 : (holds (F.object_method_4 (F.object_formal_parameters__0) v2 v4 (F.Some_1 v1)))) (d0 : Open cfg need (.expr v2 v3 (F.spec_binding_inst_formal_params_4 v6 v7 v1 (F.prog_intro_strictness_1 v5)) v0)) (d1 : Open cfg need (.expr v2 v3 (F.spec_binding_inst_2_7 (F.codetype_func_0) v4 v5 v1 v6 v7 v0) v8)) :
    Open cfg need (.expr v2 v3 (F.spec_binding_inst_1_5 (F.codetype_func_0) (F.Some_1 v4) v5 v6 v7) v8) :=
  two (Applies.useFamily20 (Family20.red_spec_binding_inst_1_function v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0 d1
theorem red_spec_binding_inst_2 (v0 : E .t_state) (v1 : E (.seq .t_string)) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_object_loc) (v5 : E .t_prog) (v6 : E (.seq .t_value)) (v7 : E .t_env_loc) (v8 : E .t_out)
    (d0 : Open cfg need (.expr v2 v3 (F.spec_binding_inst_3_6 (F.codetype_func_0) (F.Some_1 v4) v5 v1 v6 v7) v8)) :
    Open cfg need (.expr v0 v3 (F.spec_binding_inst_2_7 (F.codetype_func_0) v4 v5 v1 v6 v7 (F.out_void_1 v2)) v8) :=
  one (Applies.useFamily20 (Family20.red_spec_binding_inst_2 v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0
theorem red_spec_binding_inst_1_not_function (v0 : E .t_env_loc) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_codetype) (v4 : E .t_prog) (v5 : E (.seq .t_value)) (v6 : E .t_out)
    (h0 : (v3 ≠ (F.codetype_func_0))) (d0 : Open cfg need (.expr v1 v2 (F.spec_binding_inst_3_6 v3 (F.None_0) v4 (F.nil_0) v5 v0) v6)) :
    Open cfg need (.expr v1 v2 (F.spec_binding_inst_1_5 v3 (F.None_0) v4 v5 v0) v6) :=
  one (Applies.useFamily20 (Family20.red_spec_binding_inst_1_not_function v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_binding_inst_3 (v0 : E .t_bool) (v1 : E .t_env_loc) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_codetype) (v5 : E (.opt .t_object_loc)) (v6 : E .t_prog) (v7 : E (.seq .t_funcdecl)) (v8 : E (.seq .t_string)) (v9 : E (.seq .t_value)) (v10 : E .t_out) (v11 : E .t_out)
    (h0 : (v0 = (choose (v4 = (F.codetype_eval_0)) (F.true_0) (F.false_0)))) (h1 : (v7 = (F.prog_funcdecl_1 v6))) (d0 : Open cfg need (.expr v2 v3 (F.spec_binding_inst_function_decls_4 v1 v7 (F.prog_intro_strictness_1 v6) v0) v10)) (d1 : Open cfg need (.expr v2 v3 (F.spec_binding_inst_4_8 v4 v5 v6 v8 v9 v0 v1 v10) v11)) :
    Open cfg need (.expr v2 v3 (F.spec_binding_inst_3_6 v4 v5 v6 v8 v9 v1) v11) :=
  two (Applies.useFamily20 (Family20.red_spec_binding_inst_3 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 h0 h1)) d0 d1
theorem red_spec_binding_inst_4 (v0 : E .t_bool) (v1 : E .t_env_loc) (v2 : E .t_state) (v3 : E .t_state) (v4 : E .t_execution_ctx) (v5 : E .t_codetype) (v6 : E (.opt .t_object_loc)) (v7 : E .t_prog) (v8 : E (.seq .t_string)) (v9 : E (.seq .t_value)) (v10 : E .t_out)
    (d0 : Open cfg need (.expr v3 v4 (F.spec_binding_inst_5_7 v5 v6 v7 v8 v9 v0 v1) v10)) :
    Open cfg need (.expr v2 v4 (F.spec_binding_inst_4_8 v5 v6 v7 v8 v9 v0 v1 (F.out_void_1 v3)) v10) :=
  one (Applies.useFamily20 (Family20.red_spec_binding_inst_4 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10)) d0
theorem red_spec_binding_inst_5 (v0 : E .t_out) (v1 : E .t_env_loc) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_codetype) (v5 : E (.opt .t_object_loc)) (v6 : E .t_prog) (v7 : E (.seq .t_string)) (v8 : E (.seq .t_value)) (v9 : E .t_bool) (v10 : E .t_out)
    (d0 : Open cfg need (.expr v2 v3 (F.spec_env_record_has_binding_2 v1 (F.lit19)) v0)) (d1 : Open cfg need (.expr v2 v3 (F.spec_binding_inst_6_8 v4 v5 v6 v7 v8 v9 v1 v0) v10)) :
    Open cfg need (.expr v2 v3 (F.spec_binding_inst_5_7 v4 v5 v6 v7 v8 v9 v1) v10) :=
  two (Applies.useFamily20 (Family20.red_spec_binding_inst_5 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10)) d0 d1
theorem red_spec_binding_inst_6_arguments (v0 : E .t_out) (v1 : E .t_env_loc) (v2 : E .t_state) (v3 : E .t_state) (v4 : E .t_execution_ctx) (v5 : E .t_object_loc) (v6 : E .t_prog) (v7 : E (.seq .t_string)) (v8 : E (.seq .t_value)) (v9 : E .t_bool) (v10 : E .t_out)
    (d0 : Open cfg need (.expr v3 v4 (F.spec_binding_inst_arg_obj_5 v5 v7 v8 v1 (F.prog_intro_strictness_1 v6)) v0)) (d1 : Open cfg need (.expr v3 v4 (F.spec_binding_inst_7_4 v6 v9 v1 v0) v10)) :
    Open cfg need (.expr v2 v4 (F.spec_binding_inst_6_8 (F.codetype_func_0) (F.Some_1 v5) v6 v7 v8 v9 v1 (F.out_ter_2 v3 (F.false_0))) v10) :=
  two (Applies.useFamily20 (Family20.red_spec_binding_inst_6_arguments v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10)) d0 d1
theorem red_spec_binding_inst_7 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_prog) (v4 : E .t_bool) (v5 : E .t_env_loc) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_binding_inst_8_3 v3 v4 v5) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_binding_inst_7_4 v3 v4 v5 (F.out_void_1 v1)) v6) :=
  one (Applies.useFamily20 (Family20.red_spec_binding_inst_7 v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_spec_binding_inst_6_no_arguments (v0 : E .t_env_loc) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_codetype) (v5 : E (.opt .t_object_loc)) (v6 : E .t_prog) (v7 : E (.seq .t_string)) (v8 : E (.seq .t_value)) (v9 : E .t_bool) (v10 : E .t_bool) (v11 : E .t_out)
    (h0 : (¬ ((v4 = (F.codetype_func_0)) ∧ (v10 = (F.false_0))))) (d0 : Open cfg need (.expr v2 v3 (F.spec_binding_inst_8_3 v6 v9 v0) v11)) :
    Open cfg need (.expr v1 v3 (F.spec_binding_inst_6_8 v4 v5 v6 v7 v8 v9 v0 (F.out_ter_2 v2 v10)) v11) :=
  one (Applies.useFamily20 (Family20.red_spec_binding_inst_6_no_arguments v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 h0)) d0
theorem red_spec_binding_inst_8 (v0 : E .t_state) (v1 : E .t_env_loc) (v3 : E .t_execution_ctx) (v4 : E .t_prog) (v5 : E .t_bool) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v0 v3 (F.spec_binding_inst_var_decls_4 v1 (F.prog_vardecl_1 v4) v5 (F.prog_intro_strictness_1 v4)) v6)) :
    Open cfg need (.expr v0 v3 (F.spec_binding_inst_8_3 v4 v5 v1) v6) :=
  one (Applies.useFamily20 (Family20.red_spec_binding_inst_8 v0 v1 v3 v4 v5 v6)) d0
theorem red_spec_make_arg_getter (v0 : E .t_string) (v1 : E .t_funcbody) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_string) (v5 : E (.seq .t_env_loc)) (v6 : E .t_out)
    (h0 : (v0 = (F.alt3 (F.lit31) (F.alt3 v4 (F.lit5))))) (h1 : (v1 = (F.funcbody_intro_2 (F.prog_intro_2 (F.true_0) (F.sym47 (F.element_stat_1 (F.stat_return_1 (F.Some_1 (F.expr_identifier_1 v4)))) (F.nil_0))) v0))) (d0 : Open cfg need (.expr v2 v3 (F.spec_creating_function_object_4 (F.nil_0) v1 v5 (F.true_0)) v6)) :
    Open cfg need (.expr v2 v3 (F.spec_make_arg_getter_2 v4 v5) v6) :=
  one (Applies.useFamily20 (Family20.red_spec_make_arg_getter v0 v1 v2 v3 v4 v5 v6 h0 h1)) d0
theorem red_spec_make_arg_setter (v0 : E .t_string) (v1 : E .t_string) (v2 : E .t_funcbody) (v3 : E .t_state) (v4 : E .t_execution_ctx) (v5 : E .t_string) (v6 : E (.seq .t_env_loc)) (v7 : E .t_out)
    (h0 : (v0 = (F.alt3 v5 (F.lit18)))) (h1 : (v1 = (F.alt3 v5 (F.alt3 (F.lit0) (F.alt3 v0 (F.lit5)))))) (h2 : (v2 = (F.funcbody_intro_2 (F.prog_intro_2 (F.true_0) (F.sym47 (F.element_stat_1 (F.expr_assign_3 (F.expr_identifier_1 v5) (F.None_0) (F.expr_identifier_1 v0))) (F.nil_0))) v1))) (d0 : Open cfg need (.expr v3 v4 (F.spec_creating_function_object_4 (F.sym47 v0 (F.nil_0)) v2 v6 (F.true_0)) v7)) :
    Open cfg need (.expr v3 v4 (F.spec_make_arg_setter_2 v5 v6) v7) :=
  one (Applies.useFamily20 (Family20.red_spec_make_arg_setter v0 v1 v2 v3 v4 v5 v6 v7 h0 h1 h2)) d0
theorem red_spec_object_get_args_obj (v0 : E .t_object_loc) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_out) (v7 : E (.reply .t_full_descriptor))
    (h0 : (holds (F.object_method_4 (F.object_parameter_map__0) v1 v4 (F.Some_1 v0)))) (d0 : Open cfg need (.spec v1 v2 (F.spec_object_get_own_prop_2 v0 v5) v7)) (d1 : Open cfg need (.expr v1 v2 (F.spec_args_obj_get_1_5 v3 v4 v5 v0 v7) v6)) :
    Open cfg need (.expr v1 v2 (F.spec_object_get_1_4 (F.builtin_get_args_obj_0) v3 v4 v5) v6) :=
  two (Applies.useFamily20 (Family20.red_spec_object_get_args_obj v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0 d1
theorem red_spec_object_get_args_obj_1_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_object_loc) (v7 : E .t_out)
    (d0 : Open cfg need (.expr v0 v2 (F.spec_object_get_1_4 (F.builtin_get_function_0) v3 v4 v5) v7)) :
    Open cfg need (.expr v1 v2 (F.spec_args_obj_get_1_5 v3 v4 v5 v6 (F.ret_2 v0 (F.full_descriptor_undef_0))) v7) :=
  one (Applies.useFamily20 (Family20.red_spec_object_get_args_obj_1_undef v0 v1 v2 v3 v4 v5 v6 v7)) d0
theorem red_spec_object_get_args_obj_1_attrs (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_object_loc) (v7 : E .t_attributes) (v8 : E .t_out)
    (d0 : Open cfg need (.expr v0 v2 (F.spec_object_get_2 v6 v5) v8)) :
    Open cfg need (.expr v1 v2 (F.spec_args_obj_get_1_5 v3 v4 v5 v6 (F.ret_2 v0 (F.full_descriptor_some_1 v7))) v8) :=
  one (Applies.useFamily20 (Family20.red_spec_object_get_args_obj_1_attrs v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0
theorem red_spec_object_define_own_prop_args_obj (v0 : E .t_object_loc) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_out) (v8 : E (.reply .t_full_descriptor))
    (h0 : (holds (F.object_method_4 (F.object_parameter_map__0) v1 v3 (F.Some_1 v0)))) (d0 : Open cfg need (.spec v1 v2 (F.spec_object_get_own_prop_2 v0 v4) v8)) (d1 : Open cfg need (.expr v1 v2 (F.spec_args_obj_define_own_prop_1_6 v3 v4 v5 v6 v0 v8) v7)) :
    Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_args_obj_0) v3 v4 v5 v6) v7) :=
  two (Applies.useFamily20 (Family20.red_spec_object_define_own_prop_args_obj v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0 d1
theorem red_spec_object_define_own_prop_args_obj_1 (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_descriptor) (v7 : E .t_bool) (v8 : E .t_object_loc) (v9 : E .t_full_descriptor) (v10 : E .t_out)
    (d0 : Open cfg need (.expr v1 v3 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v4 v5 v6 (F.false_0)) v0)) (d1 : Open cfg need (.expr v1 v3 (F.spec_args_obj_define_own_prop_2_7 v4 v5 v6 v7 v8 v9 v0) v10)) :
    Open cfg need (.expr v2 v3 (F.spec_args_obj_define_own_prop_1_6 v4 v5 v6 v7 v8 (F.ret_2 v1 v9)) v10) :=
  two (Applies.useFamily20 (Family20.red_spec_object_define_own_prop_args_obj_1 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10)) d0 d1
theorem red_spec_object_define_own_prop_args_obj_2_false (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_descriptor) (v5 : E .t_bool) (v6 : E .t_object_loc) (v7 : E .t_full_descriptor) (v8 : E .t_state) (v9 : E .t_out)
    (d0 : Open cfg need (.expr v8 v1 (F.spec_object_define_own_prop_reject_1 v5) v9)) :
    Open cfg need (.expr v0 v1 (F.spec_args_obj_define_own_prop_2_7 v2 v3 v4 v5 v6 v7 (F.out_ter_2 v8 (F.false_0))) v9) :=
  one (Applies.useFamily21 (Family21.red_spec_object_define_own_prop_args_obj_2_false v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0
theorem red_spec_object_define_own_prop_args_obj_2_true_acc (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_object_loc) (v8 : E .t_attributes) (v9 : E .t_state) (v10 : E .t_out)
    (h0 : (holds (F.descriptor_is_accessor_1 v5))) (d0 : Open cfg need (.expr v9 v2 (F.spec_object_delete_3 v7 v4 (F.false_0)) v0)) (d1 : Open cfg need (.expr v9 v2 (F.spec_args_obj_define_own_prop_5_1 v0) v10)) :
    Open cfg need (.expr v1 v2 (F.spec_args_obj_define_own_prop_2_7 v3 v4 v5 v6 v7 (F.full_descriptor_some_1 v8) (F.out_ter_2 v9 (F.true_0))) v10) :=
  two (Applies.useFamily21 (Family21.red_spec_object_define_own_prop_args_obj_2_true_acc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 h0)) d0 d1
theorem red_spec_object_define_own_prop_args_obj_2_true_not_acc_some (v0 : E .t_value) (v1 : E .t_out) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_descriptor) (v7 : E .t_bool) (v8 : E .t_object_loc) (v9 : E .t_attributes) (v10 : E .t_state) (v11 : E .t_out)
    (h0 : (¬ (holds (F.descriptor_is_accessor_1 v6)))) (h1 : ((F.descriptor_value_1 v6) = (F.Some_1 v0))) (d0 : Open cfg need (.expr v10 v3 (F.spec_object_put_4 v8 v5 v0 v7) v1)) (d1 : Open cfg need (.expr v10 v3 (F.spec_args_obj_define_own_prop_3_6 v4 v5 v6 v7 v8 v1) v11)) :
    Open cfg need (.expr v2 v3 (F.spec_args_obj_define_own_prop_2_7 v4 v5 v6 v7 v8 (F.full_descriptor_some_1 v9) (F.out_ter_2 v10 (F.true_0))) v11) :=
  two (Applies.useFamily21 (Family21.red_spec_object_define_own_prop_args_obj_2_true_not_acc_some v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 h0 h1)) d0 d1
theorem red_spec_object_define_own_prop_args_obj_3 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_descriptor) (v5 : E .t_bool) (v6 : E .t_object_loc) (v7 : E .t_state) (v8 : E .t_out)
    (d0 : Open cfg need (.expr v7 v1 (F.spec_args_obj_define_own_prop_4_5 v2 v3 v4 v5 v6) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_args_obj_define_own_prop_3_6 v2 v3 v4 v5 v6 (F.out_void_1 v7)) v8) :=
  one (Applies.useFamily21 (Family21.red_spec_object_define_own_prop_args_obj_3 v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0
theorem red_spec_object_define_own_prop_args_obj_2_true_not_acc_none (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_descriptor) (v5 : E .t_bool) (v6 : E .t_object_loc) (v7 : E .t_attributes) (v8 : E .t_state) (v9 : E .t_out)
    (h0 : (¬ (holds (F.descriptor_is_accessor_1 v4)))) (h1 : ((F.descriptor_value_1 v4) = (F.None_0))) (d0 : Open cfg need (.expr v8 v1 (F.spec_args_obj_define_own_prop_4_5 v2 v3 v4 v5 v6) v9)) :
    Open cfg need (.expr v0 v1 (F.spec_args_obj_define_own_prop_2_7 v2 v3 v4 v5 v6 (F.full_descriptor_some_1 v7) (F.out_ter_2 v8 (F.true_0))) v9) :=
  one (Applies.useFamily21 (Family21.red_spec_object_define_own_prop_args_obj_2_true_not_acc_none v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0 h1)) d0
theorem red_spec_object_define_own_prop_args_obj_4_false (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_descriptor) (v6 : E .t_bool) (v7 : E .t_object_loc) (v8 : E .t_out)
    (h0 : ((F.descriptor_writable_1 v5) = (F.Some_1 (F.false_0)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_delete_3 v7 v4 (F.false_0)) v0)) (d1 : Open cfg need (.expr v1 v2 (F.spec_args_obj_define_own_prop_5_1 v0) v8)) :
    Open cfg need (.expr v1 v2 (F.spec_args_obj_define_own_prop_4_5 v3 v4 v5 v6 v7) v8) :=
  two (Applies.useFamily21 (Family21.red_spec_object_define_own_prop_args_obj_4_false v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0 d1
theorem red_spec_object_define_own_prop_args_obj_5 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_state) (v3 : E .t_bool) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v2 v1 (F.spec_args_obj_define_own_prop_6_0) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_args_obj_define_own_prop_5_1 (F.out_ter_2 v2 v3)) v4) :=
  one (Applies.useFamily21 (Family21.red_spec_object_define_own_prop_args_obj_5 v0 v1 v2 v3 v4)) d0
theorem red_spec_object_define_own_prop_args_obj_4_not_false (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_descriptor) (v5 : E .t_bool) (v6 : E .t_object_loc) (v7 : E .t_out)
    (h0 : ((F.descriptor_writable_1 v4) ≠ (F.Some_1 (F.false_0)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_args_obj_define_own_prop_6_0) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_args_obj_define_own_prop_4_5 v2 v3 v4 v5 v6) v7) :=
  one (Applies.useFamily21 (Family21.red_spec_object_define_own_prop_args_obj_4_not_false v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_object_define_own_prop_args_obj_2_true_undef (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_descriptor) (v5 : E .t_bool) (v6 : E .t_object_loc) (v7 : E .t_state) (v8 : E .t_out)
    (d0 : Open cfg need (.expr v7 v1 (F.spec_args_obj_define_own_prop_6_0) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_args_obj_define_own_prop_2_7 v2 v3 v4 v5 v6 (F.full_descriptor_undef_0) (F.out_ter_2 v7 (F.true_0))) v8) :=
  one (Applies.useFamily21 (Family21.red_spec_object_define_own_prop_args_obj_2_true_undef v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0
theorem red_spec_object_define_own_prop_args_obj_6 (v0 : E .t_state) (v1 : E .t_execution_ctx)
     :
    Open cfg need (.expr v0 v1 (F.spec_args_obj_define_own_prop_6_0) (F.out_ter_2 v0 (F.true_0))) :=
  leaf (Applies.useFamily21 (Family21.red_spec_object_define_own_prop_args_obj_6 v0 v1))
theorem red_spec_object_delete_args_obj (v0 : E .t_object_loc) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_bool) (v6 : E .t_out) (v7 : E (.reply .t_full_descriptor))
    (h0 : (holds (F.object_method_4 (F.object_parameter_map__0) v1 v3 (F.Some_1 v0)))) (d0 : Open cfg need (.spec v1 v2 (F.spec_object_get_own_prop_2 v0 v4) v7)) (d1 : Open cfg need (.expr v1 v2 (F.spec_args_obj_delete_1_5 v3 v4 v5 v0 v7) v6)) :
    Open cfg need (.expr v1 v2 (F.spec_object_delete_1_4 (F.builtin_delete_args_obj_0) v3 v4 v5) v6) :=
  two (Applies.useFamily21 (Family21.red_spec_object_delete_args_obj v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0 d1
theorem red_spec_object_delete_args_obj_1 (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_bool) (v7 : E .t_object_loc) (v8 : E .t_full_descriptor) (v9 : E .t_out)
    (d0 : Open cfg need (.expr v1 v3 (F.spec_object_delete_1_4 (F.builtin_delete_default_0) v4 v5 v6) v0)) (d1 : Open cfg need (.expr v1 v3 (F.spec_args_obj_delete_2_6 v4 v5 v6 v7 v8 v0) v9)) :
    Open cfg need (.expr v2 v3 (F.spec_args_obj_delete_1_5 v4 v5 v6 v7 (F.ret_2 v1 v8)) v9) :=
  two (Applies.useFamily21 (Family21.red_spec_object_delete_args_obj_1 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0 d1
theorem red_spec_object_delete_args_obj_2_if (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_bool) (v6 : E .t_object_loc) (v7 : E .t_attributes) (v8 : E .t_state) (v9 : E .t_out)
    (d0 : Open cfg need (.expr v8 v2 (F.spec_object_delete_3 v6 v4 (F.false_0)) v0)) (d1 : Open cfg need (.expr v8 v2 (F.spec_args_obj_delete_3_1 v0) v9)) :
    Open cfg need (.expr v1 v2 (F.spec_args_obj_delete_2_6 v3 v4 v5 v6 (F.full_descriptor_some_1 v7) (F.out_ter_2 v8 (F.true_0))) v9) :=
  two (Applies.useFamily21 (Family21.red_spec_object_delete_args_obj_2_if v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0 d1
theorem red_spec_object_delete_args_obj_3 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_state) (v3 : E .t_bool) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v2 v1 (F.spec_args_obj_delete_4_1 (F.true_0)) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_args_obj_delete_3_1 (F.out_ter_2 v2 v3)) v4) :=
  one (Applies.useFamily21 (Family21.red_spec_object_delete_args_obj_3 v0 v1 v2 v3 v4)) d0
theorem red_spec_object_delete_args_obj_2_else (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_bool) (v5 : E .t_object_loc) (v6 : E .t_full_descriptor) (v7 : E .t_state) (v8 : E .t_bool) (v9 : E .t_out)
    (h0 : ((v8 = (F.false_0)) ∨ (v6 = (F.full_descriptor_undef_0)))) (d0 : Open cfg need (.expr v7 v1 (F.spec_args_obj_delete_4_1 v8) v9)) :
    Open cfg need (.expr v0 v1 (F.spec_args_obj_delete_2_6 v2 v3 v4 v5 v6 (F.out_ter_2 v7 v8)) v9) :=
  one (Applies.useFamily21 (Family21.red_spec_object_delete_args_obj_2_else v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0)) d0
theorem red_spec_object_delete_args_obj_4 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_bool)
     :
    Open cfg need (.expr v0 v1 (F.spec_args_obj_delete_4_1 v2) (F.out_ter_2 v0 v2)) :=
  leaf (Applies.useFamily21 (Family21.red_spec_object_delete_args_obj_4 v0 v1 v2))
theorem red_spec_arguments_object_map (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.seq .t_string)) (v5 : E (.seq .t_value)) (v6 : E (.seq .t_env_loc)) (v7 : E .t_bool) (v8 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v0)) (d1 : Open cfg need (.expr v1 v2 (F.spec_arguments_object_map_1_6 v3 v4 v5 v6 v7 v0) v8)) :
    Open cfg need (.expr v1 v2 (F.spec_arguments_object_map_5 v3 v4 v5 v6 v7) v8) :=
  two (Applies.useFamily21 (Family21.red_spec_arguments_object_map v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_spec_arguments_object_map_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.seq .t_string)) (v5 : E (.seq .t_value)) (v6 : E (.seq .t_env_loc)) (v7 : E .t_bool) (v8 : E .t_object_loc) (v9 : E .t_out)
    (d0 : Open cfg need (.expr v0 v2 (F.spec_arguments_object_map_2_8 v3 v4 v5 v6 v7 v8 (F.nil_0) (F.sym43 (F.length_1 v5) (F.sym45))) v9)) :
    Open cfg need (.expr v1 v2 (F.spec_arguments_object_map_1_6 v3 v4 v5 v6 v7 (F.out_ter_2 v0 v8)) v9) :=
  one (Applies.useFamily21 (Family21.red_spec_arguments_object_map_1 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0
theorem red_spec_arguments_object_map_2_negative (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_string)) (v4 : E (.seq .t_value)) (v5 : E (.seq .t_env_loc)) (v6 : E .t_bool) (v7 : E .t_object_loc) (v8 : E (.seq .t_string)) (v9 : E .t_int) (v10 : E .t_out)
    (h0 : (holds (F.sym48 v9 (F.sym44)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_arguments_object_map_8_3 v2 v7 v8) v10)) :
    Open cfg need (.expr v0 v1 (F.spec_arguments_object_map_2_8 v2 v3 v4 v5 v6 v7 v8 v9) v10) :=
  one (Applies.useFamily21 (Family21.red_spec_arguments_object_map_2_negative v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 h0)) d0
theorem red_spec_arguments_object_map_2_positive (v0 : E .t_attributes) (v1 : E .t_out) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_object_loc) (v5 : E (.seq .t_string)) (v6 : E (.seq .t_value)) (v7 : E (.seq .t_env_loc)) (v8 : E .t_bool) (v9 : E .t_object_loc) (v10 : E (.seq .t_string)) (v11 : E .t_int) (v12 : E .t_value) (v13 : E .t_out)
    (h0 : (holds (F.ZNth_3 v11 v6 v12))) (h1 : (v0 = (F.attributes_data_intro_all_true_1 v12))) (d0 : Open cfg need (.expr v2 v3 (F.spec_object_define_own_prop_4 v4 (F.convert_prim_to_string_1 v11) v0 (F.false_0)) v1)) (d1 : Open cfg need (.expr v2 v3 (F.spec_arguments_object_map_3_9 v4 v5 v6 v7 v8 v9 v10 v11 v1) v13)) :
    Open cfg need (.expr v2 v3 (F.spec_arguments_object_map_2_8 v4 v5 v6 v7 v8 v9 v10 v11) v13) :=
  two (Applies.useFamily21 (Family21.red_spec_arguments_object_map_2_positive v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 h0 h1)) d0 d1
theorem red_spec_arguments_object_map_3_next (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_string)) (v4 : E (.seq .t_value)) (v5 : E (.seq .t_env_loc)) (v6 : E .t_bool) (v7 : E .t_object_loc) (v8 : E (.seq .t_string)) (v9 : E .t_int) (v10 : E .t_state) (v11 : E .t_bool) (v12 : E .t_out)
    (h0 : (holds (F.sym51 v9 (F.length_1 v3)))) (d0 : Open cfg need (.expr v10 v1 (F.spec_arguments_object_map_2_8 v2 v3 v4 v5 v6 v7 v8 (F.sym43 v9 (F.sym45))) v12)) :
    Open cfg need (.expr v0 v1 (F.spec_arguments_object_map_3_9 v2 v3 v4 v5 v6 v7 v8 v9 (F.out_ter_2 v10 v11)) v12) :=
  one (Applies.useFamily21 (Family21.red_spec_arguments_object_map_3_next v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 h0)) d0
theorem red_spec_arguments_object_map_3_cont_next (v0 : E .t_string) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.seq .t_string)) (v5 : E (.seq .t_value)) (v6 : E (.seq .t_env_loc)) (v7 : E .t_bool) (v8 : E .t_object_loc) (v9 : E (.seq .t_string)) (v10 : E .t_int) (v11 : E .t_state) (v12 : E .t_bool) (v13 : E .t_out)
    (h0 : (holds (F.ZNth_3 v10 v4 v0))) (h1 : ((v7 = (F.true_0)) ∨ (holds (F.Mem_2 v0 v9)))) (d0 : Open cfg need (.expr v11 v2 (F.spec_arguments_object_map_2_8 v3 v4 v5 v6 v7 v8 v9 (F.sym43 v10 (F.sym45))) v13)) :
    Open cfg need (.expr v1 v2 (F.spec_arguments_object_map_3_9 v3 v4 v5 v6 v7 v8 v9 v10 (F.out_ter_2 v11 v12)) v13) :=
  one (Applies.useFamily21 (Family21.red_spec_arguments_object_map_3_cont_next v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 h0 h1)) d0
theorem red_spec_arguments_object_map_3_cont_cont (v0 : E .t_string) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.seq .t_string)) (v5 : E (.seq .t_value)) (v6 : E (.seq .t_env_loc)) (v7 : E .t_bool) (v8 : E .t_object_loc) (v9 : E (.seq .t_string)) (v10 : E .t_int) (v11 : E .t_state) (v12 : E .t_bool) (v13 : E .t_out)
    (h0 : (holds (F.ZNth_3 v10 v4 v0))) (h1 : ((v7 = (F.false_0)) ∧ (¬ (holds (F.Mem_2 v0 v9))))) (d0 : Open cfg need (.expr v11 v2 (F.spec_arguments_object_map_4_9 v3 v4 v5 v6 v7 v8 v9 v10 v0) v13)) :
    Open cfg need (.expr v1 v2 (F.spec_arguments_object_map_3_9 v3 v4 v5 v6 v7 v8 v9 v10 (F.out_ter_2 v11 v12)) v13) :=
  one (Applies.useFamily21 (Family21.red_spec_arguments_object_map_3_cont_cont v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 h0 h1)) d0
theorem red_spec_arguments_object_map_4 (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.seq .t_string)) (v5 : E (.seq .t_value)) (v6 : E (.seq .t_env_loc)) (v7 : E .t_bool) (v8 : E .t_object_loc) (v9 : E (.seq .t_string)) (v10 : E .t_int) (v11 : E .t_string) (v12 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_make_arg_getter_2 v11 v6) v0)) (d1 : Open cfg need (.expr v1 v2 (F.spec_arguments_object_map_5_10 v3 v4 v5 v6 v7 v8 (F.sym47 v11 v9) v10 v11 v0) v12)) :
    Open cfg need (.expr v1 v2 (F.spec_arguments_object_map_4_9 v3 v4 v5 v6 v7 v8 v9 v10 v11) v12) :=
  two (Applies.useFamily21 (Family21.red_spec_arguments_object_map_4 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12)) d0 d1
theorem red_spec_arguments_object_map_5 (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.seq .t_string)) (v5 : E (.seq .t_value)) (v6 : E (.seq .t_env_loc)) (v7 : E .t_bool) (v8 : E .t_object_loc) (v9 : E (.seq .t_string)) (v10 : E .t_int) (v11 : E .t_string) (v12 : E .t_state) (v13 : E .t_object_loc) (v14 : E .t_out)
    (d0 : Open cfg need (.expr v12 v2 (F.spec_make_arg_setter_2 v11 v6) v0)) (d1 : Open cfg need (.expr v12 v2 (F.spec_arguments_object_map_6_10 v3 v4 v5 v6 v7 v8 v9 v10 v13 v0) v14)) :
    Open cfg need (.expr v1 v2 (F.spec_arguments_object_map_5_10 v3 v4 v5 v6 v7 v8 v9 v10 v11 (F.out_ter_2 v12 v13)) v14) :=
  two (Applies.useFamily22 (Family22.red_spec_arguments_object_map_5 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14)) d0 d1
theorem red_spec_arguments_object_map_6 (v0 : E .t_attributes) (v1 : E .t_out) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_object_loc) (v5 : E (.seq .t_string)) (v6 : E (.seq .t_value)) (v7 : E (.seq .t_env_loc)) (v8 : E .t_bool) (v9 : E .t_object_loc) (v10 : E (.seq .t_string)) (v11 : E .t_int) (v12 : E .t_object_loc) (v13 : E .t_state) (v14 : E .t_object_loc) (v15 : E .t_out)
    (h0 : (v0 = (F.attributes_accessor_intro_4 (F.value_object_1 v12) (F.value_object_1 v14) (F.false_0) (F.true_0)))) (d0 : Open cfg need (.expr v13 v3 (F.spec_object_define_own_prop_4 v9 (F.convert_prim_to_string_1 v11) v0 (F.false_0)) v1)) (d1 : Open cfg need (.expr v13 v3 (F.spec_arguments_object_map_7_9 v4 v5 v6 v7 v8 v9 v10 v11 v1) v15)) :
    Open cfg need (.expr v2 v3 (F.spec_arguments_object_map_6_10 v4 v5 v6 v7 v8 v9 v10 v11 v12 (F.out_ter_2 v13 v14)) v15) :=
  two (Applies.useFamily22 (Family22.red_spec_arguments_object_map_6 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 h0)) d0 d1
theorem red_spec_arguments_object_map_7 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_string)) (v4 : E (.seq .t_value)) (v5 : E (.seq .t_env_loc)) (v6 : E .t_bool) (v7 : E .t_object_loc) (v8 : E (.seq .t_string)) (v9 : E .t_int) (v10 : E .t_state) (v11 : E .t_bool) (v12 : E .t_out)
    (d0 : Open cfg need (.expr v10 v1 (F.spec_arguments_object_map_2_8 v2 v3 v4 v5 v6 v7 v8 (F.sym43 v9 (F.sym45))) v12)) :
    Open cfg need (.expr v0 v1 (F.spec_arguments_object_map_7_9 v2 v3 v4 v5 v6 v7 v8 v9 (F.out_ter_2 v10 v11)) v12) :=
  one (Applies.useFamily22 (Family22.red_spec_arguments_object_map_7 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12)) d0
theorem red_spec_arguments_object_map_8_cons (v0 : E .t_object) (v1 : E .t_object) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_object_loc) (v5 : E .t_object_loc) (v6 : E (.seq .t_string)) (v7 : E .t_state)
    (h0 : (v6 ≠ (F.nil_0))) (h1 : (holds (F.object_binds_3 v2 v4 v0))) (h2 : (v1 = (F.object_for_args_object_6 v0 v5 (F.builtin_get_args_obj_0) (F.builtin_get_own_prop_args_obj_0) (F.builtin_define_own_prop_args_obj_0) (F.builtin_delete_args_obj_0)))) (h3 : (v7 = (F.object_write_3 v2 v4 v1))) :
    Open cfg need (.expr v2 v3 (F.spec_arguments_object_map_8_3 v4 v5 v6) (F.out_void_1 v7)) :=
  leaf (Applies.useFamily22 (Family22.red_spec_arguments_object_map_8_cons v0 v1 v2 v3 v4 v5 v6 v7 h0 h1 h2 h3))
theorem red_spec_arguments_object_map_8_nil (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_object_loc)
     :
    Open cfg need (.expr v0 v1 (F.spec_arguments_object_map_8_3 v2 v3 (F.nil_0)) (F.out_void_1 v0)) :=
  leaf (Applies.useFamily22 (Family22.red_spec_arguments_object_map_8_nil v0 v1 v2 v3))
theorem red_spec_create_arguments_object (v0 : E .t_object) (v1 : E .t_object_loc) (v2 : E .t_state) (v3 : E .t_attributes) (v4 : E .t_out) (v5 : E .t_state) (v6 : E .t_execution_ctx) (v7 : E .t_object_loc) (v8 : E (.seq .t_string)) (v9 : E (.seq .t_value)) (v10 : E (.seq .t_env_loc)) (v11 : E .t_bool) (v12 : E .t_out)
    (h0 : (v0 = (F.object_new_2 (F.prealloc_object_proto_0) (F.lit6)))) (h1 : ((F.sym42 v1 v2) = (F.object_alloc_2 v5 v0))) (h2 : (v3 = (F.attributes_data_intro_4 (F.JsNumber_of_int_1 (F.length_1 v9)) (F.true_0) (F.false_0) (F.true_0)))) (d0 : Open cfg need (.expr v2 v6 (F.spec_object_define_own_prop_4 v1 (F.lit27) v3 (F.false_0)) v4)) (d1 : Open cfg need (.expr v2 v6 (F.spec_create_arguments_object_1_7 v7 v8 v9 v10 v11 v1 v4) v12)) :
    Open cfg need (.expr v5 v6 (F.spec_create_arguments_object_5 v7 v8 v9 v10 v11) v12) :=
  two (Applies.useFamily22 (Family22.red_spec_create_arguments_object v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 h0 h1 h2)) d0 d1
theorem red_spec_create_arguments_object_1 (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.seq .t_string)) (v5 : E (.seq .t_value)) (v6 : E (.seq .t_env_loc)) (v7 : E .t_bool) (v8 : E .t_object_loc) (v9 : E .t_state) (v10 : E .t_bool) (v11 : E .t_out)
    (d0 : Open cfg need (.expr v9 v2 (F.spec_arguments_object_map_5 v8 v4 v5 v6 v7) v0)) (d1 : Open cfg need (.expr v9 v2 (F.spec_create_arguments_object_2_4 v3 v7 v8 v0) v11)) :
    Open cfg need (.expr v1 v2 (F.spec_create_arguments_object_1_7 v3 v4 v5 v6 v7 v8 (F.out_ter_2 v9 v10)) v11) :=
  two (Applies.useFamily22 (Family22.red_spec_create_arguments_object_1 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11)) d0 d1
theorem red_spec_create_arguments_object_2_non_strict (v0 : E .t_attributes) (v1 : E .t_out) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_object_loc) (v5 : E .t_object_loc) (v6 : E .t_state) (v7 : E .t_out)
    (h0 : (v0 = (F.attributes_data_intro_4 (F.value_object_1 v4) (F.true_0) (F.false_0) (F.true_0)))) (d0 : Open cfg need (.expr v6 v3 (F.spec_object_define_own_prop_4 v5 (F.lit20) v0 (F.false_0)) v1)) (d1 : Open cfg need (.expr v6 v3 (F.spec_create_arguments_object_4_2 v5 v1) v7)) :
    Open cfg need (.expr v2 v3 (F.spec_create_arguments_object_2_4 v4 (F.false_0) v5 (F.out_void_1 v6)) v7) :=
  two (Applies.useFamily22 (Family22.red_spec_create_arguments_object_2_non_strict v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0 d1
theorem red_spec_create_arguments_object_2_strict (v0 : E .t_value) (v1 : E .t_attributes) (v2 : E .t_out) (v3 : E .t_state) (v4 : E .t_execution_ctx) (v5 : E .t_object_loc) (v6 : E .t_object_loc) (v7 : E .t_state) (v8 : E .t_out)
    (h0 : (v0 = (F.value_object_1 (F.prealloc_throw_type_error_0)))) (h1 : (v1 = (F.attributes_accessor_intro_4 v0 v0 (F.false_0) (F.false_0)))) (d0 : Open cfg need (.expr v7 v4 (F.spec_object_define_own_prop_4 v6 (F.lit21) v1 (F.false_0)) v2)) (d1 : Open cfg need (.expr v7 v4 (F.spec_create_arguments_object_3_4 v6 v0 v1 v2) v8)) :
    Open cfg need (.expr v3 v4 (F.spec_create_arguments_object_2_4 v5 (F.true_0) v6 (F.out_void_1 v7)) v8) :=
  two (Applies.useFamily22 (Family22.red_spec_create_arguments_object_2_strict v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1)) d0 d1
theorem red_spec_create_arguments_object_3 (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_attributes) (v6 : E .t_state) (v7 : E .t_bool) (v8 : E .t_out)
    (d0 : Open cfg need (.expr v6 v2 (F.spec_object_define_own_prop_4 v3 (F.lit20) v5 (F.false_0)) v0)) (d1 : Open cfg need (.expr v6 v2 (F.spec_create_arguments_object_4_2 v3 v0) v8)) :
    Open cfg need (.expr v1 v2 (F.spec_create_arguments_object_3_4 v3 v4 v5 (F.out_ter_2 v6 v7)) v8) :=
  two (Applies.useFamily22 (Family22.red_spec_create_arguments_object_3 v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_spec_create_arguments_object_4 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_state) (v4 : E .t_bool)
     :
    Open cfg need (.expr v0 v1 (F.spec_create_arguments_object_4_2 v2 (F.out_ter_2 v3 v4)) (F.out_ter_2 v3 v2)) :=
  leaf (Applies.useFamily22 (Family22.red_spec_create_arguments_object_4 v0 v1 v2 v3 v4))
theorem red_spec_creating_function_object_proto (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_out) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v3)) (d1 : Open cfg need (.expr v0 v1 (F.spec_creating_function_object_proto_1_2 v2 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_creating_function_object_proto_1 v2) v4) :=
  two (Applies.useFamily22 (Family22.red_spec_creating_function_object_proto v0 v1 v2 v3 v4)) d0 d1
theorem red_spec_creating_function_object_proto_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_object_loc) (v5 : E .t_out) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_4 v4 (F.lit23) (F.attributes_data_intro_4 (F.value_object_1 v3) (F.true_0) (F.false_0) (F.true_0)) (F.false_0)) v5)) (d1 : Open cfg need (.expr v1 v2 (F.spec_creating_function_object_proto_2_3 v3 v4 v5) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_creating_function_object_proto_1_2 v3 (F.out_ter_2 v1 v4)) v6) :=
  two (Applies.useFamily22 (Family22.red_spec_creating_function_object_proto_1 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_creating_function_object_proto_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_object_loc) (v5 : E .t_bool) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 (F.lit30) (F.attributes_data_intro_4 (F.value_object_1 v4) (F.true_0) (F.false_0) (F.false_0)) (F.false_0)) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_creating_function_object_proto_2_3 v3 v4 (F.out_ter_2 v1 v5)) v6) :=
  one (Applies.useFamily22 (Family22.red_spec_creating_function_object_proto_2 v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_spec_creating_function_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_state) (v3 : E .t_object) (v4 : E .t_object) (v5 : E .t_object) (v6 : E .t_object) (v7 : E .t_attributes) (v8 : E .t_object_loc) (v9 : E (.seq .t_string)) (v10 : E .t_funcbody) (v11 : E (.seq .t_env_loc)) (v12 : E .t_bool) (v13 : E .t_out) (v14 : E .t_out)
    (h0 : (v3 = (F.object_new_2 (F.prealloc_function_proto_0) (F.lit10)))) (h1 : (v4 = (F.object_with_get_2 v3 (F.builtin_get_function_0)))) (h2 : (v5 = (F.object_with_invokation_4 v4 (F.Some_1 (F.construct_default_0)) (F.Some_1 (F.call_default_0)) (F.Some_1 (F.builtin_has_instance_function_0))))) (h3 : (v6 = (F.object_with_details_8 v5 (F.Some_1 v11) (F.Some_1 v9) (F.Some_1 v10) (F.None_0) (F.None_0) (F.None_0) (F.None_0)))) (h4 : ((F.sym42 v8 v2) = (F.object_alloc_2 v0 v6))) (h5 : (v7 = (F.attributes_data_intro_4 (F.JsNumber_of_int_1 (F.length_1 v9)) (F.false_0) (F.false_0) (F.false_0)))) (d0 : Open cfg need (.expr v2 v1 (F.spec_object_define_own_prop_4 v8 (F.lit27) v7 (F.false_0)) v13)) (d1 : Open cfg need (.expr v2 v1 (F.spec_creating_function_object_1_3 v12 v8 v13) v14)) :
    Open cfg need (.expr v0 v1 (F.spec_creating_function_object_4 v9 v10 v11 v12) v14) :=
  two (Applies.useFamily22 (Family22.red_spec_creating_function_object v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 h0 h1 h2 h3 h4 h5)) d0 d1
theorem red_spec_creating_function_object_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_bool) (v4 : E .t_object_loc) (v5 : E .t_bool) (v6 : E .t_out) (v7 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_creating_function_object_proto_1 v4) v6)) (d1 : Open cfg need (.expr v1 v2 (F.spec_creating_function_object_2_3 v3 v4 v6) v7)) :
    Open cfg need (.expr v0 v2 (F.spec_creating_function_object_1_3 v3 v4 (F.out_ter_2 v1 v5)) v7) :=
  two (Applies.useFamily22 (Family22.red_spec_creating_function_object_1 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_spec_creating_function_object_2_not_strict (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_bool)
     :
    Open cfg need (.expr v0 v2 (F.spec_creating_function_object_2_3 (F.false_0) v3 (F.out_ter_2 v1 v4)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily22 (Family22.red_spec_creating_function_object_2_not_strict v0 v1 v2 v3 v4))
theorem red_spec_creating_function_object_2_strict (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_attributes) (v5 : E .t_object_loc) (v6 : E .t_bool) (v7 : E .t_out) (v8 : E .t_out)
    (h0 : (v3 = (F.value_object_1 (F.prealloc_throw_type_error_0)))) (h1 : (v4 = (F.attributes_accessor_intro_4 v3 v3 (F.false_0) (F.false_0)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit21) v4 (F.false_0)) v7)) (d1 : Open cfg need (.expr v1 v2 (F.spec_creating_function_object_3_2 v5 v7) v8)) :
    Open cfg need (.expr v0 v2 (F.spec_creating_function_object_2_3 (F.true_0) v5 (F.out_ter_2 v1 v6)) v8) :=
  two (Applies.useFamily22 (Family22.red_spec_creating_function_object_2_strict v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1)) d0 d1
theorem red_spec_creating_function_object_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_attributes) (v5 : E .t_object_loc) (v6 : E .t_bool) (v7 : E .t_out) (v8 : E .t_out)
    (h0 : (v3 = (F.value_object_1 (F.prealloc_throw_type_error_0)))) (h1 : (v4 = (F.attributes_accessor_intro_4 v3 v3 (F.false_0) (F.false_0)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit19) v4 (F.false_0)) v7)) (d1 : Open cfg need (.expr v1 v2 (F.spec_creating_function_object_4_2 v5 v7) v8)) :
    Open cfg need (.expr v0 v2 (F.spec_creating_function_object_3_2 v5 (F.out_ter_2 v1 v6)) v8) :=
  two (Applies.useFamily22 (Family22.red_spec_creating_function_object_3 v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1)) d0 d1
theorem red_spec_creating_function_object_4 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_bool)
     :
    Open cfg need (.expr v0 v2 (F.spec_creating_function_object_4_2 v3 (F.out_ter_2 v1 v4)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily22 (Family22.red_spec_creating_function_object_4 v0 v1 v2 v3 v4))
theorem red_spec_call_1_default (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E (.seq .t_value)) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_call_default_3 v2 v3 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_1_4 (F.call_default_0) v2 v3 v4) v5) :=
  one (Applies.useFamily22 (Family22.red_spec_call_1_default v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_call_default (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E (.seq .t_value)) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_entering_func_code_4 v2 v3 v4 (F.spec_call_default_1_1 v2)) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_default_3 v2 v3 v4) v5) :=
  one (Applies.useFamily22 (Family22.red_spec_call_default v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_call_default_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.opt .t_funcbody)) (v4 : E .t_out)
    (h0 : (holds (F.object_method_4 (F.object_code__0) v0 v2 v3))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_default_2_1 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_default_1_1 v2) v4) :=
  one (Applies.useFamily22 (Family22.red_spec_call_default_1 v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_call_default_2_body (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_funcbody) (v3 : E .t_out) (v4 : E .t_out)
    (h0 : (¬ (holds (F.funcbody_empty_1 v2)))) (d0 : Open cfg need (.prog v0 v1 (F.funcbody_prog_1 v2) v3)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_default_3_1 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_default_2_1 (F.Some_1 v2)) v4) :=
  two (Applies.useFamily22 (Family22.red_spec_call_default_2_body v0 v1 v2 v3 v4 h0)) d0 d1
theorem red_spec_call_default_2_empty_body (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.opt .t_funcbody)) (v3 : E .t_out)
    (h0 : ((v2 = (F.None_0)) ∨ (∃ (local0 : E .t_funcbody), ((v2 = (F.Some_1 local0)) ∧ (holds (F.funcbody_empty_1 local0)))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_default_3_1 (F.out_ter_2 v0 (F.res_normal_1 (F.undef_0)))) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_default_2_1 v2) v3) :=
  one (Applies.useFamily23 (Family23.red_spec_call_default_2_empty_body v0 v1 v2 v3 h0)) d0
theorem red_spec_call_default_3_return (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue)
     :
    Open cfg need (.expr v0 v2 (F.spec_call_default_3_1 (F.out_ter_2 v1 (F.res_return_1 v3))) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily23 (Family23.red_spec_call_default_3_return v0 v1 v2 v3))
theorem red_spec_call_default_3_normal (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue)
     :
    Open cfg need (.expr v0 v2 (F.spec_call_default_3_1 (F.out_ter_2 v1 (F.res_normal_1 v3))) (F.out_ter_2 v1 (F.undef_0))) :=
  leaf (Applies.useFamily23 (Family23.red_spec_call_default_3_normal v0 v1 v2 v3))
theorem red_spec_construct_1_default (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_value)) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_construct_default_2 v2 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_construct_1_3 (F.construct_default_0) v2 v3) v4) :=
  one (Applies.useFamily23 (Family23.red_spec_construct_1_default v0 v1 v2 v3 v4)) d0
theorem red_spec_construct_default (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_value)) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit30)) v4)) (d1 : Open cfg need (.expr v0 v1 (F.spec_construct_default_1_3 v2 v3 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_construct_default_2 v2 v3) v5) :=
  two (Applies.useFamily23 (Family23.red_spec_construct_default v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_construct_default_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_object_loc) (v5 : E .t_value) (v6 : E .t_object) (v7 : E .t_object_loc) (v8 : E (.seq .t_value)) (v9 : E .t_value) (v10 : E .t_out) (v11 : E .t_out)
    (h0 : (v5 = (choose ((F.type_of_1 v9) = (F.type_object_0)) v9 (F.prealloc_object_proto_0)))) (h1 : (v6 = (F.object_new_2 v5 (F.lit12)))) (h2 : ((F.sym42 v4 v2) = (F.object_alloc_2 v1 v6))) (d0 : Open cfg need (.expr v2 v3 (F.spec_call_3 v7 (F.value_object_1 v4) v8) v10)) (d1 : Open cfg need (.expr v2 v3 (F.spec_construct_default_2_2 v4 v10) v11)) :
    Open cfg need (.expr v0 v3 (F.spec_construct_default_1_3 v7 v8 (F.out_ter_2 v1 v9)) v11) :=
  two (Applies.useFamily23 (Family23.red_spec_construct_default_1 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 h0 h1 h2)) d0 d1
theorem red_spec_function_construct_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_value)
    (h0 : (v5 = (choose ((F.type_of_1 v4) = (F.type_object_0)) v4 v3))) :
    Open cfg need (.expr v0 v2 (F.spec_construct_default_2_2 v3 (F.out_ter_2 v1 v4)) (F.out_ter_2 v1 v5)) :=
  leaf (Applies.useFamily23 (Family23.red_spec_function_construct_2 v0 v1 v2 v3 v4 v5 h0))
theorem red_spec_create_new_function_in (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_string)) (v3 : E .t_funcbody) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_creating_function_object_4 v2 v3 (F.execution_ctx_lexical_env_1 v1) (F.execution_ctx_strict_1 v1)) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_create_new_function_in_3 v1 v2 v3) v4) :=
  one (Applies.useFamily23 (Family23.red_spec_create_new_function_in v0 v1 v2 v3 v4)) d0
theorem red_spec_from_descriptor_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx)
     :
    Open cfg need (.expr v0 v2 (F.spec_from_descriptor_1 (F.ret_2 v1 (F.full_descriptor_undef_0))) (F.out_ter_2 v1 (F.undef_0))) :=
  leaf (Applies.useFamily23 (Family23.red_spec_from_descriptor_undef v0 v1 v2))
theorem red_spec_from_descriptor_some (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_attributes) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v5)) (d1 : Open cfg need (.expr v1 v2 (F.spec_from_descriptor_1_2 v3 v5) v4)) :
    Open cfg need (.expr v0 v2 (F.spec_from_descriptor_1 (F.ret_2 v1 (F.full_descriptor_some_1 v3))) v4) :=
  two (Applies.useFamily23 (Family23.red_spec_from_descriptor_some v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_from_descriptor_1_data (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_attributes_data) (v4 : E .t_attributes) (v5 : E .t_object_loc) (v6 : E .t_out) (v7 : E .t_out)
    (h0 : (v4 = (F.attributes_data_intro_all_true_1 (F.attributes_data_value_1 v3)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit34) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v7)) (d1 : Open cfg need (.expr v1 v2 (F.spec_from_descriptor_2_3 v5 v3 v7) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_from_descriptor_1_2 (F.attributes_data_of_1 v3) (F.out_ter_2 v1 v5)) v6) :=
  two (Applies.useFamily23 (Family23.red_spec_from_descriptor_1_data v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0 d1
theorem red_spec_from_descriptor_2_data (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_attributes_data) (v4 : E .t_attributes) (v5 : E .t_object_loc) (v6 : E .t_bool) (v7 : E .t_out) (v8 : E .t_out)
    (h0 : (v4 = (F.attributes_data_intro_all_true_1 (F.attributes_data_writable_1 v3)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit35) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v8)) (d1 : Open cfg need (.expr v1 v2 (F.spec_from_descriptor_4_3 v5 v3 v8) v7)) :
    Open cfg need (.expr v0 v2 (F.spec_from_descriptor_2_3 v5 v3 (F.out_ter_2 v1 v6)) v7) :=
  two (Applies.useFamily23 (Family23.red_spec_from_descriptor_2_data v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0 d1
theorem red_spec_from_descriptor_1_accessor (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_attributes_accessor) (v4 : E .t_attributes) (v5 : E .t_object_loc) (v6 : E .t_out) (v7 : E .t_out)
    (h0 : (v4 = (F.attributes_data_intro_all_true_1 (F.attributes_accessor_get_1 v3)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit25) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v7)) (d1 : Open cfg need (.expr v1 v2 (F.spec_from_descriptor_3_3 v5 v3 v7) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_from_descriptor_1_2 (F.attributes_accessor_of_1 v3) (F.out_ter_2 v1 v5)) v6) :=
  two (Applies.useFamily23 (Family23.red_spec_from_descriptor_1_accessor v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0 d1
theorem red_spec_from_descriptor_3_accessor (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_attributes_accessor) (v4 : E .t_attributes) (v5 : E .t_object_loc) (v6 : E .t_bool) (v7 : E .t_out) (v8 : E .t_out)
    (h0 : (v4 = (F.attributes_data_intro_all_true_1 (F.attributes_accessor_set_1 v3)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit32) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v8)) (d1 : Open cfg need (.expr v1 v2 (F.spec_from_descriptor_4_3 v5 v3 v8) v7)) :
    Open cfg need (.expr v0 v2 (F.spec_from_descriptor_3_3 v5 v3 (F.out_ter_2 v1 v6)) v7) :=
  two (Applies.useFamily23 (Family23.red_spec_from_descriptor_3_accessor v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0 d1
theorem red_spec_from_descriptor_4 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_attributes) (v4 : E .t_attributes) (v5 : E .t_object_loc) (v6 : E .t_bool) (v7 : E .t_out) (v8 : E .t_out)
    (h0 : (v4 = (F.attributes_data_intro_all_true_1 (F.attributes_enumerable_1 v3)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit24) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v8)) (d1 : Open cfg need (.expr v1 v2 (F.spec_from_descriptor_5_3 v5 v3 v8) v7)) :
    Open cfg need (.expr v0 v2 (F.spec_from_descriptor_4_3 v5 v3 (F.out_ter_2 v1 v6)) v7) :=
  two (Applies.useFamily23 (Family23.red_spec_from_descriptor_4 v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0 d1
theorem red_spec_from_descriptor_5 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_attributes) (v4 : E .t_attributes) (v5 : E .t_object_loc) (v6 : E .t_bool) (v7 : E .t_out) (v8 : E .t_out)
    (h0 : (v4 = (F.attributes_data_intro_all_true_1 (F.attributes_configurable_1 v3)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 (F.lit22) (F.descriptor_of_attributes_1 v4) (F.throw_false_0)) v8)) (d1 : Open cfg need (.expr v1 v2 (F.spec_from_descriptor_6_2 v5 v8) v7)) :
    Open cfg need (.expr v0 v2 (F.spec_from_descriptor_5_3 v5 v3 (F.out_ter_2 v1 v6)) v7) :=
  two (Applies.useFamily23 (Family23.red_spec_from_descriptor_5 v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0 d1
theorem red_spec_from_descriptor_6 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_bool)
     :
    Open cfg need (.expr v0 v2 (F.spec_from_descriptor_6_2 v3 (F.out_ter_2 v1 v4)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily23 (Family23.red_spec_from_descriptor_6 v0 v1 v2 v3 v4))
theorem red_spec_call_throw_type_error (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_out) (v3 : E .t_value) (v4 : E (.seq .t_value))
    (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v2)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_throw_type_error_0) v3 v4) v2) :=
  one (Applies.useFamily23 (Family23.red_spec_call_throw_type_error v0 v1 v2 v3 v4)) d0
theorem red_spec_call_global_eval (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_bool) (v3 : E (.seq .t_value)) (v4 : E .t_value) (v5 : E .t_out)
    (h0 : (holds (F.arguments_from_2 v3 (F.sym47 v4 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_global_eval_1_2 v2 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_global_eval_2 v2 v3) v5) :=
  one (Applies.useFamily23 (Family23.red_spec_call_global_eval v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_global_eval_1_not_string (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_bool) (v3 : E .t_value)
    (h0 : ((F.type_of_1 v3) ≠ (F.type_string_0))) :
    Open cfg need (.expr v0 v1 (F.spec_call_global_eval_1_2 v2 v3) (F.out_ter_2 v0 v3)) :=
  leaf (Applies.useFamily23 (Family23.red_spec_call_global_eval_1_not_string v0 v1 v2 v3 h0))
theorem red_spec_call_global_eval_1_string_not_parse (v0 : E .t_string) (v1 : E .t_bool) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_bool) (v5 : E .t_out)
    (h0 : (parseEntry cfg v0.val v1.val = some none)) (h1 : (validEvalFlag v4 v3 v1)) (d0 : Open cfg need (.expr v2 v3 (F.spec_error_1 (F.native_error_syntax_0)) v5)) :
    Open cfg need (.expr v2 v3 (F.spec_call_global_eval_1_2 v4 v0) v5) :=
  one (Applies.useFamily23 (Family23.red_spec_call_global_eval_1_string_not_parse v0 v1 v2 v3 v4 v5 h0 h1)) d0
theorem red_spec_call_global_eval_1_string_parse (v0 : E .t_string) (v1 : E .t_bool) (v2 : E .t_prog) (v3 : E .t_state) (v4 : E .t_execution_ctx) (v5 : E .t_bool) (v6 : E .t_out)
    (h0 : (parses cfg v0 v1 v2)) (h1 : (validEvalFlag v5 v4 v1)) (d0 : Open cfg need (.expr v3 v4 (F.spec_entering_eval_code_3 v5 (F.funcbody_intro_2 v2 v0) (F.spec_call_global_eval_2_1 v2)) v6)) :
    Open cfg need (.expr v3 v4 (F.spec_call_global_eval_1_2 v5 v0) v6) :=
  one (Applies.useFamily23 (Family23.red_spec_call_global_eval_1_string_parse v0 v1 v2 v3 v4 v5 v6 h0 h1)) d0
theorem red_spec_call_global_eval_2 (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_prog) (v4 : E .t_out)
    (d0 : Open cfg need (.prog v1 v2 v3 v0)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_global_eval_3_1 v0) v4)) :
    Open cfg need (.expr v1 v2 (F.spec_call_global_eval_2_1 v3) v4) :=
  two (Applies.useFamily23 (Family23.red_spec_call_global_eval_2 v0 v1 v2 v3 v4)) d0 d1
theorem red_spec_call_global_eval_3_normal_value (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value)
     :
    Open cfg need (.expr v0 v2 (F.spec_call_global_eval_3_1 (F.out_ter_2 v1 v3)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily23 (Family23.red_spec_call_global_eval_3_normal_value v0 v1 v2 v3))
theorem red_spec_call_global_eval_3_normal_empty (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_res)
    (h0 : ((F.res_type_1 v3) = (F.restype_normal_0))) (h1 : ((F.res_value_1 v3) = (F.resvalue_empty_0))) :
    Open cfg need (.expr v0 v2 (F.spec_call_global_eval_3_1 (F.out_ter_2 v1 v3)) (F.out_ter_2 v1 (F.undef_0))) :=
  leaf (Applies.useFamily24 (Family24.red_spec_call_global_eval_3_normal_empty v0 v1 v2 v3 h0 h1))
theorem red_spec_call_global_eval_3_throw (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_res)
    (h0 : ((F.res_type_1 v3) = (F.restype_throw_0))) :
    Open cfg need (.expr v0 v2 (F.spec_call_global_eval_3_1 (F.out_ter_2 v1 v3)) (F.out_ter_2 v1 (F.res_throw_1 (F.res_value_1 v3)))) :=
  leaf (Applies.useFamily24 (Family24.red_spec_call_global_eval_3_throw v0 v1 v2 v3 h0))
theorem red_spec_call_global_is_nan (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_out) (v5 : E .t_value) (v6 : E (.seq .t_value))
    (h0 : (holds (F.arguments_from_2 v6 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_to_number_1 v2) v4)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_global_is_nan_1_1 v4) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_global_is_nan_0) v5 v6) v3) :=
  two (Applies.useFamily24 (Family24.red_spec_call_global_is_nan v0 v1 v2 v3 v4 v5 v6 h0)) d0 d1
theorem red_spec_call_global_is_nan_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_bool) (v4 : E .t_number)
    (h0 : (v3 = (choose (v4 = (F.JsNumber_nan_0)) (F.true_0) (F.false_0)))) :
    Open cfg need (.expr v1 v2 (F.spec_call_global_is_nan_1_1 (F.out_ter_2 v0 v4)) (F.out_ter_2 v0 v3)) :=
  leaf (Applies.useFamily24 (Family24.red_spec_call_global_is_nan_1 v0 v1 v2 v3 v4 h0))
theorem red_spec_call_global_is_finite (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_out) (v5 : E .t_value) (v6 : E (.seq .t_value))
    (h0 : (holds (F.arguments_from_2 v6 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_to_number_1 v2) v4)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_global_is_finite_1_1 v4) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_global_is_finite_0) v5 v6) v3) :=
  two (Applies.useFamily24 (Family24.red_spec_call_global_is_finite v0 v1 v2 v3 v4 v5 v6 h0)) d0 d1
theorem red_spec_call_global_is_finite_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_bool) (v4 : E .t_number)
    (h0 : (v3 = (choose ((v4 = (F.JsNumber_nan_0)) ∨ ((v4 = (F.JsNumber_infinity_0)) ∨ (v4 = (F.JsNumber_neg_infinity_0)))) (F.false_0) (F.true_0)))) :
    Open cfg need (.expr v1 v2 (F.spec_call_global_is_finite_1_1 (F.out_ter_2 v0 v4)) (F.out_ter_2 v0 v3)) :=
  leaf (Applies.useFamily24 (Family24.red_spec_call_global_is_finite_1 v0 v1 v2 v3 v4 h0))
theorem red_spec_call_object_call (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_value) (v5 : E .t_out)
    (h0 : (holds (F.arguments_from_2 v3 (F.sym47 v4 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_call_1_2 v4 v3) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_object_0) v2 v3) v5) :=
  one (Applies.useFamily24 (Family24.red_spec_call_object_call v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_object_call_1_null_or_undef (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E (.seq .t_value))
    (h0 : ((v2 = (F.null_0)) ∨ (v2 = (F.undef_0)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) v4) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_call_1_2 v2 v4) v3) :=
  one (Applies.useFamily24 (Family24.red_spec_call_object_call_1_null_or_undef v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_call_object_call_1_other (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E (.seq .t_value))
    (h0 : ((v2 ≠ (F.null_0)) ∧ (v2 ≠ (F.undef_0)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_to_object_1 v2) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_call_1_2 v2 v4) v3) :=
  one (Applies.useFamily24 (Family24.red_spec_call_object_call_1_other v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_call_object_new (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_value)) (v3 : E .t_value) (v4 : E .t_out)
    (h0 : (holds (F.arguments_from_2 v2 (F.sym47 v3 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_new_1_1 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) v2) v4) :=
  one (Applies.useFamily24 (Family24.red_spec_call_object_new v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_call_object_new_1_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value)
    (h0 : ((F.type_of_1 v2) = (F.type_object_0))) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_new_1_1 v2) (F.out_ter_2 v0 v2)) :=
  leaf (Applies.useFamily24 (Family24.red_spec_call_object_new_1_object v0 v1 v2 h0))
theorem red_spec_call_object_new_1_prim (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_type) (v4 : E .t_out)
    (h0 : (v3 = (F.type_of_1 v2))) (h1 : ((v3 = (F.type_string_0)) ∨ ((v3 = (F.type_bool_0)) ∨ (v3 = (F.type_number_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_to_object_1 v2) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_new_1_1 v2) v4) :=
  one (Applies.useFamily24 (Family24.red_spec_call_object_new_1_prim v0 v1 v2 v3 v4 h0 h1)) d0
theorem red_spec_call_object_new_1_null_or_undef (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_object) (v4 : E .t_object_loc) (v5 : E .t_state)
    (h0 : ((v2 = (F.null_0)) ∨ (v2 = (F.undef_0)))) (h1 : (v3 = (F.object_new_2 (F.prealloc_object_proto_0) (F.lit12)))) (h2 : ((F.sym42 v4 v5) = (F.object_alloc_2 v0 v3))) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_new_1_1 v2) (F.out_ter_2 v5 v4)) :=
  leaf (Applies.useFamily24 (Family24.red_spec_call_object_new_1_null_or_undef v0 v1 v2 v3 v4 v5 h0 h1 h2))
theorem red_spec_call_object_get_proto_of (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E (.seq .t_value)) (v5 : E .t_out)
    (h0 : (holds (F.arguments_from_2 v4 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_get_proto_of_1_1 v2) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_object_get_proto_of_0) v3 v4) v5) :=
  one (Applies.useFamily24 (Family24.red_spec_call_object_get_proto_of v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_object_get_proto_of_1_not_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_prim) (v3 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_get_proto_of_1_1 v2) v3) :=
  one (Applies.useFamily24 (Family24.red_spec_call_object_get_proto_of_1_not_object v0 v1 v2 v3)) d0
theorem red_spec_call_object_get_proto_of_1_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value)
    (h0 : (holds (F.object_proto_3 v0 v2 v3))) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_get_proto_of_1_1 v2) (F.out_ter_2 v0 v3)) :=
  leaf (Applies.useFamily24 (Family24.red_spec_call_object_get_proto_of_1_object v0 v1 v2 v3 h0))
theorem red_spec_call_object_get_own_prop_descriptor (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_out) (v5 : E .t_value) (v6 : E (.seq .t_value))
    (h0 : (holds (F.arguments_from_2 v6 (F.sym47 v2 (F.sym47 v3 (F.nil_0)))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_get_own_prop_descriptor_1_2 v2 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_object_get_own_prop_descriptor_0) v5 v6) v4) :=
  one (Applies.useFamily24 (Family24.red_spec_call_object_get_own_prop_descriptor v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_call_object_get_own_prop_descriptor_1_not_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_out)
    (h0 : ((F.type_of_1 v2) ≠ (F.type_object_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_get_own_prop_descriptor_1_2 v2 v3) v4) :=
  one (Applies.useFamily24 (Family24.red_spec_call_object_get_own_prop_descriptor_1_not_object v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_call_object_get_own_prop_descriptor_1_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_string_1 v3) v5)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_object_get_own_prop_descriptor_2_2 v2 v5) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_get_own_prop_descriptor_1_2 v2 v3) v4) :=
  two (Applies.useFamily24 (Family24.red_spec_call_object_get_own_prop_descriptor_1_object v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_call_object_get_own_prop_descriptor_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_out) (v6 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v1 v2 (F.spec_object_get_own_prop_2 v3 v4) v6)) (d1 : Open cfg need (.expr v1 v2 (F.spec_from_descriptor_1 v6) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_get_own_prop_descriptor_2_2 v3 (F.out_ter_2 v1 v4)) v5) :=
  two (Applies.useFamily24 (Family24.red_spec_call_object_get_own_prop_descriptor_2 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_call_object_object_create (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_value) (v5 : E (.seq .t_value)) (v6 : E .t_out)
    (h0 : (holds (F.arguments_from_2 v5 (F.sym47 v2 (F.sym47 v3 (F.nil_0)))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_create_1_2 v2 v3) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_object_create_0) v4 v5) v6) :=
  one (Applies.useFamily24 (Family24.red_spec_call_object_object_create v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_call_object_object_create_1_not_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_out)
    (h0 : (Guard.prototype v2.val = some false)) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_create_1_2 v2 v3) v4) :=
  one (Applies.useFamily24 (Family24.red_spec_call_object_object_create_1_not_object v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_call_object_object_create_1_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_out) (v5 : E .t_out)
    (h0 : (Guard.prototype v2.val = some true)) (d0 : Open cfg need (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v5)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_object_create_2_3 v5 v2 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_create_1_2 v2 v3) v4) :=
  two (Applies.useFamily24 (Family24.red_spec_call_object_object_create_1_object v0 v1 v2 v3 v4 v5 h0)) d0 d1
theorem red_spec_call_object_object_create_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_object) (v5 : E .t_object) (v6 : E .t_state) (v7 : E .t_value) (v8 : E .t_value) (v9 : E .t_out)
    (h0 : (holds (F.object_binds_3 v0 v3 v4))) (h1 : (v5 = (F.object_set_proto_2 v4 v7))) (h2 : (v6 = (F.object_write_3 v0 v3 v5))) (d0 : Open cfg need (.expr v6 v2 (F.spec_call_object_create_3_2 v3 v8) v9)) :
    Open cfg need (.expr v1 v2 (F.spec_call_object_create_2_3 (F.out_ter_2 v0 v3) v7 v8) v9) :=
  one (Applies.useFamily24 (Family24.red_spec_call_object_object_create_2 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0 h1 h2)) d0
theorem red_spec_call_object_object_create_3_def (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E .t_out)
    (h0 : (v3 ≠ (F.undef_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_define_props_1_2 v2 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_create_3_2 v2 v3) v4) :=
  one (Applies.useFamily25 (Family25.red_spec_call_object_object_create_3_def v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_call_object_object_create_3_undef (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc)
     :
    Open cfg need (.expr v0 v1 (F.spec_call_object_create_3_2 v2 (F.undef_0)) (F.out_ter_2 v0 v2)) :=
  leaf (Applies.useFamily25 (Family25.red_spec_call_object_object_create_3_undef v0 v1 v2))
theorem red_spec_call_object_object_define_prop (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_value) (v5 : E .t_out) (v6 : E .t_value) (v7 : E (.seq .t_value))
    (h0 : (holds (F.arguments_from_2 v7 (F.sym47 v2 (F.sym47 v3 (F.sym47 v4 (F.nil_0))))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_define_prop_1_3 v2 v3 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_object_define_prop_0) v6 v7) v5) :=
  one (Applies.useFamily25 (Family25.red_spec_call_object_object_define_prop v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_call_object_object_define_prop_1_not_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_value) (v5 : E .t_out)
    (h0 : ((F.type_of_1 v2) ≠ (F.type_object_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_define_prop_1_3 v2 v3 v4) v5) :=
  one (Applies.useFamily25 (Family25.red_spec_call_object_object_define_prop_1_not_object v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_object_object_define_prop_1_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E .t_value) (v5 : E .t_out) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_string_1 v3) v5)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_object_define_prop_2_3 v2 v5 v4) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_define_prop_1_3 v2 v3 v4) v6) :=
  two (Applies.useFamily25 (Family25.red_spec_call_object_object_define_prop_1_object v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_call_object_object_define_prop_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_value) (v6 : E .t_out) (v7 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.spec v0 v2 (F.spec_to_descriptor_1 v5) v7)) (d1 : Open cfg need (.expr v0 v2 (F.spec_call_object_define_prop_3_3 v3 v4 v7) v6)) :
    Open cfg need (.expr v1 v2 (F.spec_call_object_define_prop_2_3 v3 (F.out_ter_2 v0 v4) v5) v6) :=
  two (Applies.useFamily25 (Family25.red_spec_call_object_object_define_prop_2 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_spec_call_object_object_define_prop_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_descriptor) (v6 : E .t_out) (v7 : E .t_out)
    (d0 : Open cfg need (.expr v0 v2 (F.spec_object_define_own_prop_4 v3 v4 v5 (F.throw_true_0)) v6)) (d1 : Open cfg need (.expr v0 v2 (F.spec_call_object_define_prop_4_2 v3 v6) v7)) :
    Open cfg need (.expr v1 v2 (F.spec_call_object_define_prop_3_3 v3 v4 (F.ret_2 v0 v5)) v7) :=
  two (Applies.useFamily25 (Family25.red_spec_call_object_object_define_prop_3 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_spec_call_object_object_define_prop_4 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_bool)
     :
    Open cfg need (.expr v1 v2 (F.spec_call_object_define_prop_4_2 v3 (F.out_ter_2 v0 v4)) (F.out_ter_2 v0 v3)) :=
  leaf (Applies.useFamily25 (Family25.red_spec_call_object_object_define_prop_4 v0 v1 v2 v3 v4))
theorem red_spec_call_object_object_define_props (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_out) (v5 : E .t_value) (v6 : E (.seq .t_value))
    (h0 : (holds (F.arguments_from_2 v6 (F.sym47 v2 (F.sym47 v3 (F.nil_0)))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_define_props_1_2 v2 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_object_define_props_0) v5 v6) v4) :=
  one (Applies.useFamily25 (Family25.red_spec_call_object_object_define_props v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_call_object_object_define_props_1_not_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_out)
    (h0 : ((F.type_of_1 v2) ≠ (F.type_object_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_define_props_1_2 v2 v3) v4) :=
  one (Applies.useFamily25 (Family25.red_spec_call_object_object_define_props_1_not_object v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_call_object_object_define_props_1_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_object_1 v3) v5)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_object_define_props_2_2 v5 v2) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_define_props_1_2 v2 v3) v4) :=
  two (Applies.useFamily25 (Family25.red_spec_call_object_object_define_props_1_object v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_call_object_object_define_props_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_object_loc) (v5 : E (.seq .t_string)) (v6 : E .t_out)
    (h0 : (holds (F.object_properties_enumerable_keys_as_list_3 v1 v4 v5))) (d0 : Open cfg need (.expr v1 v2 (F.spec_call_object_define_props_3_4 v3 v4 v5 (F.nil_0)) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_define_props_2_2 (F.out_ter_2 v1 v4) v3) v6) :=
  one (Applies.useFamily25 (Family25.red_spec_call_object_object_define_props_2 v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_call_object_define_props_3_nil (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_object_loc) (v4 : E (.seq (.pair .t_string .t_descriptor))) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_define_props_6_2 v2 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_define_props_3_4 v2 v3 (F.nil_0) v4) v5) :=
  one (Applies.useFamily25 (Family25.red_spec_call_object_define_props_3_nil v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_call_object_define_props_3_cons (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E (.seq .t_string)) (v6 : E (.seq (.pair .t_string .t_descriptor))) (v7 : E .t_out) (v8 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_get_2 v3 v4) v8)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_object_define_props_4_6 v8 v2 v3 v4 v5 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_define_props_3_4 v2 v3 (F.sym47 v4 v5) v6) v7) :=
  two (Applies.useFamily25 (Family25.red_spec_call_object_define_props_3_cons v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_spec_call_object_define_props_4 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_object_loc) (v5 : E .t_object_loc) (v6 : E .t_out) (v8 : E .t_string) (v9 : E (.seq .t_string)) (v10 : E (.seq (.pair .t_string .t_descriptor))) (v11 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.spec v1 v2 (F.spec_to_descriptor_1 v3) v11)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_object_define_props_5_6 v4 v5 v8 v9 v10 v11) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_define_props_4_6 (F.out_ter_2 v1 v3) v4 v5 v8 v9 v10) v6) :=
  two (Applies.useFamily25 (Family25.red_spec_call_object_define_props_4 v0 v1 v2 v3 v4 v5 v6 v8 v9 v10 v11)) d0 d1
theorem red_spec_call_object_define_props_5 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_descriptor) (v4 : E .t_object_loc) (v5 : E .t_object_loc) (v6 : E .t_out) (v7 : E .t_string) (v8 : E (.seq .t_string)) (v9 : E (.seq (.pair .t_string .t_descriptor)))
    (d0 : Open cfg need (.expr v0 v2 (F.spec_call_object_define_props_3_4 v4 v5 v8 (F.sym38 v9 (F.sym42 v7 v3))) v6)) :
    Open cfg need (.expr v1 v2 (F.spec_call_object_define_props_5_6 v4 v5 v7 v8 v9 (F.ret_2 v0 v3)) v6) :=
  one (Applies.useFamily25 (Family25.red_spec_call_object_define_props_5 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0
theorem red_spec_call_object_define_props_6_cons (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_descriptor) (v5 : E (.seq (.pair .t_string .t_descriptor))) (v6 : E .t_out) (v7 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_4 v2 v3 v4 (F.throw_true_0)) v6)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_object_define_props_7_3 v6 v2 v5) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_define_props_6_2 v2 (F.sym47 (F.sym42 v3 v4) v5)) v7) :=
  two (Applies.useFamily25 (Family25.red_spec_call_object_define_props_6_cons v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_spec_call_object_define_props_7 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.seq (.pair .t_string .t_descriptor))) (v5 : E .t_bool) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_call_object_define_props_6_2 v3 v4) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_define_props_7_3 (F.out_ter_2 v1 v5) v3 v4) v6) :=
  one (Applies.useFamily25 (Family25.red_spec_call_object_define_props_7 v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_spec_call_object_define_props_6_nil (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc)
     :
    Open cfg need (.expr v0 v1 (F.spec_call_object_define_props_6_2 v2 (F.nil_0)) (F.out_ter_2 v0 v2)) :=
  leaf (Applies.useFamily25 (Family25.red_spec_call_object_define_props_6_nil v0 v1 v2))
theorem red_spec_call_object_seal (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_value) (v5 : E (.seq .t_value))
    (h0 : (holds (F.arguments_from_2 v5 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_seal_1_1 v2) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_object_seal_0) v4 v5) v3) :=
  one (Applies.useFamily25 (Family25.red_spec_call_object_seal v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_object_seal_1_not_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out)
    (h0 : ((F.type_of_1 v2) ≠ (F.type_object_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_seal_1_1 v2) v3) :=
  one (Applies.useFamily25 (Family25.red_spec_call_object_seal_1_not_object v0 v1 v2 v3 h0)) d0
theorem red_spec_call_object_seal_1_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_string)) (v4 : E .t_out)
    (h0 : (holds (F.object_properties_keys_as_list_3 v0 v2 v3))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_seal_2_2 v2 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_seal_1_1 v2) v4) :=
  one (Applies.useFamily25 (Family25.red_spec_call_object_seal_1_object v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_call_object_seal_2_cons (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_string)) (v4 : E .t_string) (v5 : E .t_out) (v6 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_object_seal_3_4 v2 v4 v3 v6) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_seal_2_2 v2 (F.sym47 v4 v3)) v5) :=
  two (Applies.useFamily25 (Family25.red_spec_call_object_seal_2_cons v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_call_object_seal_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.seq .t_string)) (v5 : E .t_string) (v6 : E .t_attributes) (v7 : E .t_attributes) (v8 : E .t_out) (v9 : E .t_out)
    (h0 : (v7 = (choose (holds (F.attributes_configurable_1 v6)) (F.attributes_with_configurable_2 v6 (F.false_0)) v6))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 v5 (F.descriptor_of_attributes_1 v7) (F.throw_true_0)) v8)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_object_seal_4_3 v3 v4 v8) v9)) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_seal_3_4 v3 v5 v4 (F.dret_2 v1 v6)) v9) :=
  two (Applies.useFamily25 (Family25.red_spec_call_object_seal_3 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0)) d0 d1
theorem red_spec_call_object_seal_4 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.seq .t_string)) (v5 : E .t_bool) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_call_object_seal_2_2 v3 v4) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_seal_4_3 v3 v4 (F.out_ter_2 v1 v5)) v6) :=
  one (Applies.useFamily26 (Family26.red_spec_call_object_seal_4 v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_spec_call_object_seal_2_nil (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc)
    (h0 : (holds (F.object_heap_set_extensible_4 (F.false_0) v0 v3 v1))) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_seal_2_2 v3 (F.nil_0)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily26 (Family26.red_spec_call_object_seal_2_nil v0 v1 v2 v3 h0))
theorem red_spec_call_object_freeze (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_value) (v5 : E (.seq .t_value))
    (h0 : (holds (F.arguments_from_2 v5 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_freeze_1_1 v2) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_object_freeze_0) v4 v5) v3) :=
  one (Applies.useFamily26 (Family26.red_spec_call_object_freeze v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_object_freeze_1_not_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out)
    (h0 : ((F.type_of_1 v2) ≠ (F.type_object_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_freeze_1_1 v2) v3) :=
  one (Applies.useFamily26 (Family26.red_spec_call_object_freeze_1_not_object v0 v1 v2 v3 h0)) d0
theorem red_spec_call_object_freeze_1_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_string)) (v4 : E .t_out)
    (h0 : (holds (F.object_properties_keys_as_list_3 v0 v2 v3))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_freeze_2_2 v2 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_freeze_1_1 v2) v4) :=
  one (Applies.useFamily26 (Family26.red_spec_call_object_freeze_1_object v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_call_object_freeze_2_cons (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_string)) (v4 : E .t_string) (v5 : E .t_out) (v6 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_object_freeze_3_4 v2 v4 v3 v6) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_freeze_2_2 v2 (F.sym47 v4 v3)) v5) :=
  two (Applies.useFamily26 (Family26.red_spec_call_object_freeze_2_cons v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_call_object_freeze_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_attributes) (v4 : E .t_attributes) (v5 : E (.seq .t_string)) (v6 : E .t_object_loc) (v7 : E .t_string) (v8 : E .t_out)
    (h0 : ((∃ (local0 : E .t_attributes_data), ((v3 = (F.attributes_data_of_1 local0)) ∧ (v4 = (F.attributes_data_of_1 (choose (holds (F.attributes_data_writable_1 local0)) (F.attributes_data_with_writable_2 local0 (F.false_0)) local0))))) ∨ (∃ (local0 : E .t_attributes_accessor), ((v3 = (F.attributes_accessor_of_1 local0)) ∧ (v4 = (F.attributes_accessor_of_1 local0)))))) (d0 : Open cfg need (.expr v1 v2 (F.spec_call_object_freeze_4_4 v6 v7 v5 v4) v8)) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_freeze_3_4 v6 v7 v5 (F.dret_2 v1 v3)) v8) :=
  one (Applies.useFamily26 (Family26.red_spec_call_object_freeze_3 v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0
theorem red_spec_call_object_freeze_4 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_attributes) (v3 : E .t_attributes) (v4 : E (.seq .t_string)) (v5 : E .t_object_loc) (v6 : E .t_string) (v7 : E .t_out) (v8 : E .t_out)
    (h0 : (v3 = (choose (holds (F.attributes_configurable_1 v2)) (F.attributes_with_configurable_2 v2 (F.false_0)) v2))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_4 v5 v6 (F.descriptor_of_attributes_1 v3) (F.throw_true_0)) v7)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_object_freeze_5_3 v5 v4 v7) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_freeze_4_4 v5 v6 v4 v2) v8) :=
  two (Applies.useFamily26 (Family26.red_spec_call_object_freeze_4 v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0 d1
theorem red_spec_call_object_freeze_5 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E (.seq .t_string)) (v4 : E .t_object_loc) (v5 : E .t_bool) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_call_object_freeze_2_2 v4 v3) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_freeze_5_3 v4 v3 (F.out_ter_2 v1 v5)) v6) :=
  one (Applies.useFamily26 (Family26.red_spec_call_object_freeze_5 v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_spec_call_object_freeze_2_nil (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc)
    (h0 : (holds (F.object_heap_set_extensible_4 (F.false_0) v0 v3 v1))) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_freeze_2_2 v3 (F.nil_0)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily26 (Family26.red_spec_call_object_freeze_2_nil v0 v1 v2 v3 h0))
theorem red_spec_call_object_prevent_extensions (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_value) (v5 : E (.seq .t_value))
    (h0 : (holds (F.arguments_from_2 v5 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_prevent_extensions_1_1 v2) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_object_prevent_extensions_0) v4 v5) v3) :=
  one (Applies.useFamily26 (Family26.red_spec_call_object_prevent_extensions v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_object_prevent_extensions_not_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out)
    (h0 : ((F.type_of_1 v2) ≠ (F.type_object_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_prevent_extensions_1_1 v2) v3) :=
  one (Applies.useFamily26 (Family26.red_spec_call_object_prevent_extensions_not_object v0 v1 v2 v3 h0)) d0
theorem red_spec_call_object_prevent_extensions_object (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object) (v4 : E .t_object) (v5 : E .t_object_loc)
    (h0 : (holds (F.object_binds_3 v0 v5 v3))) (h1 : (v4 = (F.object_with_extension_2 v3 (F.false_0)))) (h2 : (v1 = (F.object_write_3 v0 v5 v4))) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_prevent_extensions_1_1 v5) (F.out_ter_2 v1 v5)) :=
  leaf (Applies.useFamily26 (Family26.red_spec_call_object_prevent_extensions_object v0 v1 v2 v3 v4 v5 h0 h1 h2))
theorem red_spec_call_object_is_sealed (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_value) (v5 : E (.seq .t_value))
    (h0 : (holds (F.arguments_from_2 v5 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_is_sealed_1_1 v2) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_object_is_sealed_0) v4 v5) v3) :=
  one (Applies.useFamily26 (Family26.red_spec_call_object_is_sealed v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_object_is_sealed_1_not_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out)
    (h0 : ((F.type_of_1 v2) ≠ (F.type_object_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_is_sealed_1_1 v2) v3) :=
  one (Applies.useFamily26 (Family26.red_spec_call_object_is_sealed_1_not_object v0 v1 v2 v3 h0)) d0
theorem red_spec_call_object_is_sealed_1_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_string)) (v4 : E .t_out)
    (h0 : (holds (F.object_properties_keys_as_list_3 v0 v2 v3))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_is_sealed_2_2 v2 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_is_sealed_1_1 v2) v4) :=
  one (Applies.useFamily26 (Family26.red_spec_call_object_is_sealed_1_object v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_call_object_is_sealed_2_cons (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_string)) (v4 : E .t_string) (v5 : E .t_out) (v6 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_object_is_sealed_3_3 v2 v3 v6) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_is_sealed_2_2 v2 (F.sym47 v4 v3)) v5) :=
  two (Applies.useFamily26 (Family26.red_spec_call_object_is_sealed_2_cons v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_call_object_is_sealed_3_prop_configurable (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_attributes) (v4 : E (.seq .t_string)) (v5 : E .t_object_loc)
    (h0 : ((F.attributes_configurable_1 v3) = (F.true_0))) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_is_sealed_3_3 v5 v4 (F.dret_2 v1 v3)) (F.out_ter_2 v1 (F.false_0))) :=
  leaf (Applies.useFamily26 (Family26.red_spec_call_object_is_sealed_3_prop_configurable v0 v1 v2 v3 v4 v5 h0))
theorem red_spec_call_object_is_sealed_3_prop_not_configurable (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_attributes) (v4 : E (.seq .t_string)) (v5 : E .t_object_loc) (v6 : E .t_out)
    (h0 : ((F.attributes_configurable_1 v3) = (F.false_0))) (d0 : Open cfg need (.expr v1 v2 (F.spec_call_object_is_sealed_2_2 v5 v4) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_is_sealed_3_3 v5 v4 (F.dret_2 v1 v3)) v6) :=
  one (Applies.useFamily26 (Family26.red_spec_call_object_is_sealed_3_prop_not_configurable v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_call_object_is_sealed_2_nil (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_bool)
    (h0 : (holds (F.object_extensible_3 v0 v2 v3))) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_is_sealed_2_2 v2 (F.nil_0)) (F.out_ter_2 v0 (F.negb_1 v3))) :=
  leaf (Applies.useFamily26 (Family26.red_spec_call_object_is_sealed_2_nil v0 v1 v2 v3 h0))
theorem red_spec_call_object_is_frozen (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_value) (v5 : E (.seq .t_value))
    (h0 : (holds (F.arguments_from_2 v5 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_is_frozen_1_1 v2) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_object_is_frozen_0) v4 v5) v3) :=
  one (Applies.useFamily26 (Family26.red_spec_call_object_is_frozen v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_object_is_frozen_1_not_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out)
    (h0 : ((F.type_of_1 v2) ≠ (F.type_object_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_is_frozen_1_1 v2) v3) :=
  one (Applies.useFamily26 (Family26.red_spec_call_object_is_frozen_1_not_object v0 v1 v2 v3 h0)) d0
theorem red_spec_call_object_is_frozen_1_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_string)) (v4 : E .t_out)
    (h0 : (holds (F.object_properties_keys_as_list_3 v0 v2 v3))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_is_frozen_2_2 v2 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_is_frozen_1_1 v2) v4) :=
  one (Applies.useFamily26 (Family26.red_spec_call_object_is_frozen_1_object v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_call_object_is_frozen_2_cons (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_string)) (v4 : E .t_string) (v5 : E .t_out) (v6 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_object_is_frozen_3_3 v2 v3 v6) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_is_frozen_2_2 v2 (F.sym47 v4 v3)) v5) :=
  two (Applies.useFamily26 (Family26.red_spec_call_object_is_frozen_2_cons v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_call_object_is_frozen_3_desc_is_data (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_attributes) (v4 : E (.seq .t_string)) (v5 : E .t_object_loc) (v6 : E .t_out)
    (h0 : (holds (F.attributes_is_data_1 v3))) (d0 : Open cfg need (.expr v1 v2 (F.spec_call_object_is_frozen_4_3 v5 v4 v3) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_is_frozen_3_3 v5 v4 (F.dret_2 v1 v3)) v6) :=
  one (Applies.useFamily27 (Family27.red_spec_call_object_is_frozen_3_desc_is_data v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_call_object_is_frozen_3_desc_is_not_data (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_attributes) (v4 : E (.seq .t_string)) (v5 : E .t_object_loc) (v6 : E .t_out)
    (h0 : (¬ (holds (F.attributes_is_data_1 v3)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_call_object_is_frozen_5_3 v5 v4 v3) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_is_frozen_3_3 v5 v4 (F.dret_2 v1 v3)) v6) :=
  one (Applies.useFamily27 (Family27.red_spec_call_object_is_frozen_3_desc_is_not_data v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_call_object_is_frozen_4_prop_is_writable (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_attributes) (v3 : E (.seq .t_string)) (v4 : E .t_object_loc)
    (h0 : ((F.attributes_writable_1 v2) = (F.true_0))) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_is_frozen_4_3 v4 v3 v2) (F.out_ter_2 v0 (F.false_0))) :=
  leaf (Applies.useFamily27 (Family27.red_spec_call_object_is_frozen_4_prop_is_writable v0 v1 v2 v3 v4 h0))
theorem red_spec_call_object_is_frozen_4_prop_is_not_writable (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_attributes) (v3 : E (.seq .t_string)) (v4 : E .t_object_loc) (v5 : E .t_out)
    (h0 : ((F.attributes_writable_1 v2) = (F.false_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_is_frozen_5_3 v4 v3 v2) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_is_frozen_4_3 v4 v3 v2) v5) :=
  one (Applies.useFamily27 (Family27.red_spec_call_object_is_frozen_4_prop_is_not_writable v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_object_is_frozen_5_prop_configurable (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_attributes) (v3 : E (.seq .t_string)) (v4 : E .t_object_loc)
    (h0 : ((F.attributes_configurable_1 v2) = (F.true_0))) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_is_frozen_5_3 v4 v3 v2) (F.out_ter_2 v0 (F.false_0))) :=
  leaf (Applies.useFamily27 (Family27.red_spec_call_object_is_frozen_5_prop_configurable v0 v1 v2 v3 v4 h0))
theorem red_spec_call_object_is_frozen_5_prop_not_configurable (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_attributes) (v3 : E (.seq .t_string)) (v4 : E .t_object_loc) (v5 : E .t_out)
    (h0 : ((F.attributes_configurable_1 v2) = (F.false_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_is_frozen_2_2 v4 v3) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_is_frozen_5_3 v4 v3 v2) v5) :=
  one (Applies.useFamily27 (Family27.red_spec_call_object_is_frozen_5_prop_not_configurable v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_object_is_frozen_2_nil (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_bool)
    (h0 : (holds (F.object_extensible_3 v0 v2 v3))) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_is_frozen_2_2 v2 (F.nil_0)) (F.out_ter_2 v0 (F.negb_1 v3))) :=
  leaf (Applies.useFamily27 (Family27.red_spec_call_object_is_frozen_2_nil v0 v1 v2 v3 h0))
theorem red_spec_call_object_is_extensible (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_value) (v5 : E (.seq .t_value))
    (h0 : (holds (F.arguments_from_2 v5 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_is_extensible_1_1 v2) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_object_is_extensible_0) v4 v5) v3) :=
  one (Applies.useFamily27 (Family27.red_spec_call_object_is_extensible v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_object_is_extensible_1_not_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out)
    (h0 : ((F.type_of_1 v2) ≠ (F.type_object_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_is_extensible_1_1 v2) v3) :=
  one (Applies.useFamily27 (Family27.red_spec_call_object_is_extensible_1_not_object v0 v1 v2 v3 h0)) d0
theorem red_spec_call_object_is_extensible_1_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_bool)
    (h0 : (holds (F.object_extensible_3 v0 v2 v3))) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_is_extensible_1_1 v2) (F.out_ter_2 v0 v3)) :=
  leaf (Applies.useFamily27 (Family27.red_spec_call_object_is_extensible_1_object v0 v1 v2 v3 h0))
theorem red_spec_call_object_proto_to_string (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_proto_to_string_1_1 v2) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_object_proto_to_string_0) v2 v3) v4) :=
  one (Applies.useFamily27 (Family27.red_spec_call_object_proto_to_string v0 v1 v2 v3 v4)) d0
theorem red_spec_call_object_proto_to_string_1_undef (v0 : E .t_state) (v1 : E .t_execution_ctx)
     :
    Open cfg need (.expr v0 v1 (F.spec_call_object_proto_to_string_1_1 (F.undef_0)) (F.out_ter_2 v0 (F.sym37 (F.lit16)))) :=
  leaf (Applies.useFamily27 (Family27.red_spec_call_object_proto_to_string_1_undef v0 v1))
theorem red_spec_call_object_proto_to_string_1_null (v0 : E .t_state) (v1 : E .t_execution_ctx)
     :
    Open cfg need (.expr v0 v1 (F.spec_call_object_proto_to_string_1_1 (F.null_0)) (F.out_ter_2 v0 (F.sym37 (F.lit15)))) :=
  leaf (Applies.useFamily27 (Family27.red_spec_call_object_proto_to_string_1_null v0 v1))
theorem red_spec_call_object_proto_to_string_1_other (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_out)
    (h0 : (¬ ((v2 = (F.null_0)) ∨ (v2 = (F.undef_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_to_object_1 v2) v4)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_object_proto_to_string_2_1 v4) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_proto_to_string_1_1 v2) v3) :=
  two (Applies.useFamily27 (Family27.red_spec_call_object_proto_to_string_1_other v0 v1 v2 v3 v4 h0)) d0 d1
theorem red_spec_call_object_proto_to_string_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_string)
    (h0 : (holds (F.object_class_3 v1 v3 v5))) (h1 : (v4 = (F.alt3 (F.lit14) (F.alt3 v5 (F.lit17))))) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_proto_to_string_2_1 (F.out_ter_2 v1 v3)) (F.out_ter_2 v1 v4)) :=
  leaf (Applies.useFamily27 (Family27.red_spec_call_object_proto_to_string_2 v0 v1 v2 v3 v4 v5 h0 h1))
theorem red_spec_call_object_proto_value_of (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_object_1 v2) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_object_proto_value_of_0) v2 v3) v4) :=
  one (Applies.useFamily27 (Family27.red_spec_call_object_proto_value_of v0 v1 v2 v3 v4)) d0
theorem red_spec_call_object_proto_has_own_prop (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E (.seq .t_value)) (v5 : E .t_out) (v6 : E .t_out)
    (h0 : (holds (F.arguments_from_2 v4 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_to_string_1 v2) v6)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_object_proto_has_own_prop_1_2 v6 v3) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_object_proto_has_own_prop_0) v3 v4) v5) :=
  two (Applies.useFamily27 (Family27.red_spec_call_object_proto_has_own_prop v0 v1 v2 v3 v4 v5 v6 h0)) d0 d1
theorem red_spec_call_object_proto_has_own_prop_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_string) (v5 : E .t_out) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_to_object_1 v3) v6)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_object_proto_has_own_prop_2_2 v6 v4) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_proto_has_own_prop_1_2 (F.out_ter_2 v1 v4) v3) v5) :=
  two (Applies.useFamily27 (Family27.red_spec_call_object_proto_has_own_prop_1 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_call_object_proto_has_own_prop_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_out) (v6 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v1 v2 (F.spec_object_get_own_prop_2 v3 v4) v6)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_object_proto_has_own_prop_3_1 v6) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_proto_has_own_prop_2_2 (F.out_ter_2 v1 v3) v4) v5) :=
  two (Applies.useFamily27 (Family27.red_spec_call_object_proto_has_own_prop_2 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_call_object_proto_has_own_prop_3_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx)
     :
    Open cfg need (.expr v0 v2 (F.spec_call_object_proto_has_own_prop_3_1 (F.ret_2 v1 (F.full_descriptor_undef_0))) (F.out_ter_2 v1 (F.false_0))) :=
  leaf (Applies.useFamily27 (Family27.red_spec_call_object_proto_has_own_prop_3_undef v0 v1 v2))
theorem red_spec_call_object_proto_has_own_prop_3_not_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_attributes)
     :
    Open cfg need (.expr v0 v2 (F.spec_call_object_proto_has_own_prop_3_1 (F.dret_2 v1 v3)) (F.out_ter_2 v1 (F.true_0))) :=
  leaf (Applies.useFamily27 (Family27.red_spec_call_object_proto_has_own_prop_3_not_undef v0 v1 v2 v3))
theorem red_spec_call_object_proto_is_prototype_of_not_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_value) (v5 : E .t_out)
    (h0 : (holds (F.arguments_from_2 v3 (F.sym47 v4 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_1_2 v4 v2) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_object_proto_is_prototype_of_0) v2 v3) v5) :=
  one (Applies.useFamily27 (Family27.red_spec_call_object_proto_is_prototype_of_not_object v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_object_proto_is_prototype_of_1_not_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value)
    (h0 : ((F.type_of_1 v2) ≠ (F.type_object_0))) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_1_2 v2 v3) (F.out_ter_2 v0 (F.false_0))) :=
  leaf (Applies.useFamily27 (Family27.red_spec_call_object_proto_is_prototype_of_1_not_object v0 v1 v2 v3 h0))
theorem red_spec_call_object_proto_is_prototype_of_1_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_object_1 v3) v4)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_2_2 v4 v2) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_1_2 v2 v3) v5) :=
  two (Applies.useFamily27 (Family27.red_spec_call_object_proto_is_prototype_of_1_object v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_call_object_proto_is_prototype_of_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_object_loc) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_call_object_proto_is_prototype_of_2_3_2 v4 v3) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_proto_is_prototype_of_2_2_2 (F.out_ter_2 v1 v4) v3) v5) :=
  one (Applies.useFamily28 (Family28.red_spec_call_object_proto_is_prototype_of_2 v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_call_object_proto_is_prototype_of_3 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_out)
    (h0 : (holds (F.object_proto_3 v0 v2 v4))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_4_2 v3 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_3_2 v3 v2) v5) :=
  one (Applies.useFamily28 (Family28.red_spec_call_object_proto_is_prototype_of_3 v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_object_proto_is_prototype_of_4_null (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc)
     :
    Open cfg need (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_4_2 v2 (F.null_0)) (F.out_ter_2 v0 (F.false_0))) :=
  leaf (Applies.useFamily28 (Family28.red_spec_call_object_proto_is_prototype_of_4_null v0 v1 v2))
theorem red_spec_call_object_proto_is_prototype_of_4_equal (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc)
     :
    Open cfg need (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_4_2 v2 v2) (F.out_ter_2 v0 (F.true_0))) :=
  leaf (Applies.useFamily28 (Family28.red_spec_call_object_proto_is_prototype_of_4_equal v0 v1 v2))
theorem red_spec_call_object_proto_is_prototype_of_4_not_equal (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_object_loc) (v4 : E .t_out)
    (h0 : (v3 ≠ v2)) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_3_2 v2 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_4_2 v2 v3) v4) :=
  one (Applies.useFamily28 (Family28.red_spec_call_object_proto_is_prototype_of_4_not_equal v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_call_object_proto_prop_is_enumerable (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_value) (v5 : E (.seq .t_value))
    (h0 : (holds (F.arguments_from_2 v5 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_object_proto_prop_is_enumerable_1_2 v2 v4) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_object_proto_prop_is_enumerable_0) v4 v5) v3) :=
  one (Applies.useFamily28 (Family28.red_spec_call_object_proto_prop_is_enumerable v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_object_proto_prop_is_enumerable_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_string_1 v2) v5)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_object_proto_prop_is_enumerable_2_2 v3 v5) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_object_proto_prop_is_enumerable_1_2 v2 v3) v4) :=
  two (Applies.useFamily28 (Family28.red_spec_call_object_proto_prop_is_enumerable_1 v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_call_object_proto_prop_is_enumerable_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_string) (v5 : E .t_out) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_to_object_1 v3) v6)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_object_proto_prop_is_enumerable_3_2 v6 v4) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_proto_prop_is_enumerable_2_2 v3 (F.out_ter_2 v1 v4)) v5) :=
  two (Applies.useFamily28 (Family28.red_spec_call_object_proto_prop_is_enumerable_2 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_call_object_proto_prop_is_enumerable_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_out) (v6 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v1 v2 (F.spec_object_get_own_prop_2 v3 v4) v6)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_object_proto_prop_is_enumerable_4_1 v6) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_call_object_proto_prop_is_enumerable_3_2 (F.out_ter_2 v1 v3) v4) v5) :=
  two (Applies.useFamily28 (Family28.red_spec_call_object_proto_prop_is_enumerable_3 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_call_object_proto_prop_is_enumerable_4_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx)
     :
    Open cfg need (.expr v1 v2 (F.spec_call_object_proto_prop_is_enumerable_4_1 (F.dret_2 v0 (F.full_descriptor_undef_0))) (F.out_ter_2 v0 (F.false_0))) :=
  leaf (Applies.useFamily28 (Family28.red_spec_call_object_proto_prop_is_enumerable_4_undef v0 v1 v2))
theorem red_spec_call_object_proto_prop_is_enumerable_4_not_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_attributes) (v4 : E .t_bool)
    (h0 : (v4 = (F.attributes_enumerable_1 v3))) :
    Open cfg need (.expr v1 v2 (F.spec_call_object_proto_prop_is_enumerable_4_1 (F.dret_2 v0 v3)) (F.out_ter_2 v0 v4)) :=
  leaf (Applies.useFamily28 (Family28.red_spec_call_object_proto_prop_is_enumerable_4_not_undef v0 v1 v2 v3 v4 h0))
theorem red_spec_call_function_proto_invoked (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value))
     :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_function_proto_0) v2 v3) (F.out_ter_2 v0 (F.undef_0))) :=
  leaf (Applies.useFamily28 (Family28.red_spec_call_function_proto_invoked v0 v1 v2 v3))
theorem red_spec_object_get_1_function (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_out) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_get_1_4 (F.builtin_get_default_0) v2 v3 v4) v5)) (d1 : Open cfg need (.expr v0 v1 (F.spec_function_get_1_3 v3 v4 v5) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_object_get_1_4 (F.builtin_get_function_0) v2 v3 v4) v6) :=
  two (Applies.useFamily28 (Family28.red_spec_object_get_1_function v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_function_get_1_error (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_value) (v6 : E .t_out)
    (h0 : (holds (F.spec_function_get_error_case_3 v1 v4 v5))) (d0 : Open cfg need (.expr v1 v2 (F.spec_error_1 (F.native_error_type_0)) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_function_get_1_3 v3 v4 (F.out_ter_2 v1 v5)) v6) :=
  one (Applies.useFamily28 (Family28.red_spec_function_get_1_error v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_function_get_1_normal (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_value)
    (h0 : (¬ (holds (F.spec_function_get_error_case_3 v1 v4 v5)))) :
    Open cfg need (.expr v0 v2 (F.spec_function_get_1_3 v3 v4 (F.out_ter_2 v1 v5)) (F.out_ter_2 v1 v5)) :=
  leaf (Applies.useFamily28 (Family28.red_spec_function_get_1_normal v0 v1 v2 v3 v4 v5 h0))
theorem red_spec_call_function_not_callable (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_out) (v3 : E .t_value) (v4 : E (.seq .t_value))
    (h0 : (¬ (holds (F.is_callable_2 v0 v3)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v2)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_function_proto_call_0) v3 v4) v2) :=
  one (Applies.useFamily28 (Family28.red_spec_call_function_not_callable v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_call_function_callable (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_out) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E (.seq .t_value)) (v6 : E .t_value) (v7 : E (.seq .t_value))
    (h0 : (v4 = (F.value_object_1 v3))) (h1 : (holds (F.is_callable_2 v0 v3))) (h2 : (holds (F.arguments_first_and_rest_2 v5 (F.sym42 v6 v7)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_3 v3 v6 v7) v2)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_function_proto_call_0) v4 v5) v2) :=
  one (Applies.useFamily28 (Family28.red_spec_call_function_callable v0 v1 v2 v3 v4 v5 v6 v7 h0 h1 h2)) d0
theorem red_spec_object_has_instance_1_function_prim (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_prim)
     :
    Open cfg need (.expr v0 v1 (F.spec_object_has_instance_1_3 (F.builtin_has_instance_function_0) v2 (F.value_prim_1 v3)) (F.out_ter_2 v0 (F.false_0))) :=
  leaf (Applies.useFamily28 (Family28.red_spec_object_has_instance_1_function_prim v0 v1 v2 v3))
theorem red_spec_object_has_instance_1_function_object (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_object_loc) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit30)) v0)) (d1 : Open cfg need (.expr v1 v2 (F.spec_function_has_instance_1_2 v4 v0) v5)) :
    Open cfg need (.expr v1 v2 (F.spec_object_has_instance_1_3 (F.builtin_has_instance_function_0) v3 (F.value_object_1 v4)) v5) :=
  two (Applies.useFamily28 (Family28.red_spec_object_has_instance_1_function_object v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_function_has_instance_1_prim (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_out)
    (h0 : ((F.type_of_1 v4) ≠ (F.type_object_0))) (d0 : Open cfg need (.expr v1 v2 (F.spec_error_1 (F.native_error_type_0)) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_function_has_instance_1_2 v3 (F.out_ter_2 v1 v4)) v5) :=
  one (Applies.useFamily28 (Family28.red_spec_function_has_instance_1_prim v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_function_has_instance_1_object (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_object_loc) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_function_has_instance_2_2 v4 v3) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_function_has_instance_1_2 v3 (F.out_ter_2 v1 (F.value_object_1 v4))) v5) :=
  one (Applies.useFamily28 (Family28.red_spec_function_has_instance_1_object v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_function_has_instance_2 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_out)
    (h0 : (holds (F.object_proto_3 v0 v3 v4))) (d0 : Open cfg need (.expr v0 v1 (F.spec_function_has_instance_3_2 v2 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_function_has_instance_2_2 v2 v3) v5) :=
  one (Applies.useFamily28 (Family28.red_spec_function_has_instance_2 v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_function_has_instance_3_null (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc)
     :
    Open cfg need (.expr v0 v1 (F.spec_function_has_instance_3_2 v2 (F.null_0)) (F.out_ter_2 v0 (F.false_0))) :=
  leaf (Applies.useFamily28 (Family28.red_spec_function_has_instance_3_null v0 v1 v2))
theorem red_spec_function_has_instance_3_eq (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value)
    (h0 : (v3 = v2)) :
    Open cfg need (.expr v0 v1 (F.spec_function_has_instance_3_2 v2 v3) (F.out_ter_2 v0 (F.true_0))) :=
  leaf (Applies.useFamily28 (Family28.red_spec_function_has_instance_3_eq v0 v1 v2 v3 h0))
theorem red_spec_function_has_instance_3_neq (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_object_loc) (v4 : E .t_out)
    (h0 : (v3 ≠ v2)) (d0 : Open cfg need (.expr v0 v1 (F.spec_function_has_instance_2_2 v2 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_function_has_instance_3_2 v2 v3) v4) :=
  one (Applies.useFamily29 (Family29.red_spec_function_has_instance_3_neq v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_function_proto_to_string_not_callable (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_out)
    (h0 : (¬ (holds (F.is_callable_2 v0 v2)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_function_proto_to_string_0) v2 v3) v4) :=
  one (Applies.useFamily29 (Family29.red_spec_function_proto_to_string_not_callable v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_function_apply_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E (.seq .t_value))
    (h0 : (¬ (holds (F.is_callable_2 v0 v2)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_function_proto_apply_0) v2 v4) v3) :=
  one (Applies.useFamily29 (Family29.red_spec_function_apply_1 v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_function_apply_1_2 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_object_loc) (v5 : E (.seq .t_value)) (v6 : E .t_value) (v7 : E .t_value)
    (h0 : (holds (F.is_callable_2 v0 v2))) (h1 : (v2 = (F.value_object_1 v4))) (h2 : (holds (F.arguments_from_2 v5 (F.sym47 v6 (F.sym47 v7 (F.nil_0)))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_function_proto_apply_3 v4 v6 v7) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_function_proto_apply_0) v2 v5) v3) :=
  one (Applies.useFamily29 (Family29.red_spec_function_apply_1_2 v0 v1 v2 v3 v4 v5 v6 v7 h0 h1 h2)) d0
theorem red_spec_function_apply_2 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E .t_value) (v5 : E .t_out)
    (h0 : ((v4 = (F.null_0)) ∨ (v4 = (F.undef_0)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_3 v2 v3 (F.nil_0)) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_function_proto_apply_3 v2 v3 v4) v5) :=
  one (Applies.useFamily29 (Family29.red_spec_function_apply_2 v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_function_apply_3 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E .t_value) (v6 : E .t_out)
    (h0 : (Guard.badArgArray v4.val = true)) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_function_proto_apply_3 v2 v3 v4) v6) :=
  one (Applies.useFamily29 (Family29.red_spec_function_apply_3 v0 v1 v2 v3 v4 v6 h0)) d0
theorem red_spec_function_apply_4 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E .t_value) (v5 : E .t_object_loc) (v6 : E .t_out) (v7 : E .t_out)
    (h0 : (v4 = (F.value_object_1 v5))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_get_2 v5 (F.lit27)) v6)) (d1 : Open cfg need (.expr v0 v1 (F.spec_function_proto_apply_1_4 v2 v3 v5 v6) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_function_proto_apply_3 v2 v3 v4) v7) :=
  two (Applies.useFamily29 (Family29.red_spec_function_apply_4 v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0 d1
theorem red_spec_function_apply_5 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_object_loc) (v6 : E .t_value) (v7 : E (.reply .t_int)) (v8 : E .t_out)
    (d0 : Open cfg need (.spec v1 v2 (F.spec_to_uint32_1 v6) v7)) (d1 : Open cfg need (.expr v1 v2 (F.spec_function_proto_apply_2_4 v3 v4 v5 v7) v8)) :
    Open cfg need (.expr v0 v2 (F.spec_function_proto_apply_1_4 v3 v4 v5 (F.out_ter_2 v1 v6)) v8) :=
  two (Applies.useFamily29 (Family29.red_spec_function_apply_5 v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_spec_function_apply_6 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_object_loc) (v6 : E .t_int) (v7 : E (.reply (.seq .t_value))) (v8 : E .t_out)
    (d0 : Open cfg need (.spec v1 v2 (F.spec_function_proto_apply_get_args_3 v5 (F.sym44) v6) v7)) (d1 : Open cfg need (.expr v1 v2 (F.spec_function_proto_apply_3_3 v3 v4 v7) v8)) :
    Open cfg need (.expr v0 v2 (F.spec_function_proto_apply_2_4 v3 v4 v5 (F.ret_2 v1 v6)) v8) :=
  two (Applies.useFamily29 (Family29.red_spec_function_apply_6 v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_spec_function_apply_7 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E (.seq .t_value)) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_call_3 v3 v4 v5) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_function_proto_apply_3_3 v3 v4 (F.ret_2 v1 v5)) v6) :=
  one (Applies.useFamily29 (Family29.red_spec_function_apply_7 v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_spec_function_bind_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E (.seq .t_value))
    (h0 : (¬ (holds (F.is_callable_2 v0 v2)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_function_proto_bind_0) v2 v4) v3) :=
  one (Applies.useFamily29 (Family29.red_spec_function_bind_1 v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_function_bind_2 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E (.seq .t_value)) (v6 : E .t_out) (v7 : E (.seq .t_value))
    (h0 : (holds (F.is_callable_2 v0 v2))) (h1 : (v2 = (F.value_object_1 v3))) (h2 : (holds (F.arguments_first_and_rest_2 v7 (F.sym42 v4 v5)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_function_proto_bind_1_3 v3 v4 v5) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_function_proto_bind_0) v2 v7) v6) :=
  one (Applies.useFamily29 (Family29.red_spec_function_bind_2 v0 v1 v2 v3 v4 v5 v6 v7 h0 h1 h2)) d0
theorem red_spec_function_bind_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_object_loc) (v5 : E .t_value) (v6 : E (.seq .t_value)) (v7 : E .t_object) (v8 : E .t_object) (v9 : E .t_object) (v10 : E .t_object) (v11 : E .t_object) (v12 : E .t_object) (v13 : E .t_object) (v14 : E .t_out)
    (h0 : (v7 = (F.object_new_2 (F.prealloc_object_proto_0) (F.lit12)))) (h1 : (v8 = (F.object_with_get_2 v7 (F.builtin_get_function_0)))) (h2 : (v9 = (F.object_with_details_8 v8 (F.None_0) (F.None_0) (F.None_0) (F.Some_1 v4) (F.Some_1 v5) (F.Some_1 v6) (F.None_0)))) (h3 : (v10 = (F.object_set_class_2 v9 (F.lit10)))) (h4 : (v11 = (F.object_set_proto_2 v10 (F.prealloc_function_proto_0)))) (h5 : (v12 = (F.object_with_invokation_4 v11 (F.Some_1 (F.construct_after_bind_0)) (F.Some_1 (F.call_after_bind_0)) (F.Some_1 (F.builtin_has_instance_after_bind_0))))) (h6 : (v13 = (F.object_set_extensible_2 v12 (F.true_0)))) (h7 : ((F.sym42 v3 v1) = (F.object_alloc_2 v0 v13))) (d0 : Open cfg need (.expr v1 v2 (F.spec_function_proto_bind_2_3 v3 v4 v6) v14)) :
    Open cfg need (.expr v0 v2 (F.spec_function_proto_bind_1_3 v4 v5 v6) v14) :=
  one (Applies.useFamily29 (Family29.red_spec_function_bind_3 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 h0 h1 h2 h3 h4 h5 h6 h7)) d0
theorem red_spec_function_bind_4 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_object_loc) (v4 : E (.seq .t_value)) (v5 : E (.reply .t_int)) (v6 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_function_proto_bind_length_2 v3 v4) v5)) (d1 : Open cfg need (.expr v0 v1 (F.spec_function_proto_bind_3_2 v2 v5) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_function_proto_bind_2_3 v2 v3 v4) v6) :=
  two (Applies.useFamily29 (Family29.red_spec_function_bind_4 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_function_bind_5 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_function_proto_bind_4_2 v3 v4) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_function_proto_bind_3_2 v3 (F.ret_2 v1 v4)) v5) :=
  one (Applies.useFamily29 (Family29.red_spec_function_bind_5 v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_function_bind_6 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_attributes) (v6 : E .t_out)
    (h0 : (v5 = (F.attributes_data_intro_4 (F.JsNumber_of_int_1 v4) (F.false_0) (F.false_0) (F.false_0)))) (h1 : (holds (F.object_set_property_5 v0 v3 (F.lit27) v5 v1))) (d0 : Open cfg need (.expr v1 v2 (F.spec_function_proto_bind_5_1 v3) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_function_proto_bind_4_2 v3 v4) v6) :=
  one (Applies.useFamily29 (Family29.red_spec_function_bind_6 v0 v1 v2 v3 v4 v5 v6 h0 h1)) d0
theorem red_spec_function_bind_7 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_out) (v4 : E .t_out) (v5 : E .t_value) (v6 : E .t_attributes)
    (h0 : (v5 = (F.value_object_1 (F.prealloc_throw_type_error_0)))) (h1 : (v6 = (F.attributes_accessor_intro_4 v5 v5 (F.false_0) (F.false_0)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_define_own_prop_4 v2 (F.lit21) v6 (F.false_0)) v4)) (d1 : Open cfg need (.expr v0 v1 (F.spec_function_proto_bind_6_2 v2 v4) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_function_proto_bind_5_1 v2) v3) :=
  two (Applies.useFamily29 (Family29.red_spec_function_bind_7 v0 v1 v2 v3 v4 v5 v6 h0 h1)) d0 d1
theorem red_spec_function_bind_8 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_out) (v5 : E .t_out) (v6 : E .t_value) (v7 : E .t_attributes) (v8 : E .t_bool)
    (h0 : (v6 = (F.value_object_1 (F.prealloc_throw_type_error_0)))) (h1 : (v7 = (F.attributes_accessor_intro_4 v6 v6 (F.false_0) (F.false_0)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 (F.lit19) v7 (F.false_0)) v5)) (d1 : Open cfg need (.expr v1 v2 (F.spec_function_proto_bind_7_2 v3 v5) v4)) :
    Open cfg need (.expr v0 v2 (F.spec_function_proto_bind_6_2 v3 (F.out_ter_2 v1 v8)) v4) :=
  two (Applies.useFamily29 (Family29.red_spec_function_bind_8 v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1)) d0 d1
theorem red_spec_function_bind_9 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_bool)
     :
    Open cfg need (.expr v0 v2 (F.spec_function_proto_bind_7_2 v3 (F.out_ter_2 v1 v4)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily29 (Family29.red_spec_function_bind_9 v0 v1 v2 v3 v4))
theorem red_spec_call_1_after_bind_full (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E (.seq .t_value)) (v5 : E .t_out) (v6 : E (.seq .t_value)) (v7 : E .t_value) (v8 : E .t_object_loc) (v9 : E (.seq .t_value))
    (h0 : (holds (F.object_method_4 (F.object_bound_args__0) v0 v2 (F.Some_1 v6)))) (h1 : (holds (F.object_method_4 (F.object_bound_this__0) v0 v2 (F.Some_1 v7)))) (h2 : (holds (F.object_method_4 (F.object_target_function__0) v0 v2 (F.Some_1 v8)))) (h3 : (v9 = (F.LibList_append_2 v6 v4))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_3 v8 v7 v9) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_1_4 (F.call_after_bind_0) v2 v3 v4) v5) :=
  one (Applies.useFamily29 (Family29.red_spec_call_1_after_bind_full v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 h0 h1 h2 h3)) d0
theorem red_spec_construct_1_after_bind (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_value)) (v4 : E .t_out) (v5 : E .t_object_loc)
    (h0 : (holds (F.object_method_4 (F.object_target_function__0) v0 v2 (F.Some_1 v5)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_construct_1_after_bind_3 v2 v3 v5) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_construct_1_3 (F.construct_after_bind_0) v2 v3) v4) :=
  one (Applies.useFamily29 (Family29.red_spec_construct_1_after_bind v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_construct_1_after_bind_1_some (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_value)) (v4 : E .t_construct) (v5 : E .t_out) (v6 : E .t_object_loc) (v7 : E (.seq .t_value)) (v8 : E (.seq .t_value))
    (h0 : (holds (F.object_method_4 (F.object_construct__0) v0 v6 (F.Some_1 v4)))) (h1 : (holds (F.object_method_4 (F.object_bound_args__0) v0 v2 (F.Some_1 v7)))) (h2 : (v8 = (F.LibList_append_2 v7 v3))) (d0 : Open cfg need (.expr v0 v1 (F.spec_construct_1_3 v4 v6 v8) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_construct_1_after_bind_3 v2 v3 v6) v5) :=
  one (Applies.useFamily29 (Family29.red_spec_construct_1_after_bind_1_some v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1 h2)) d0
theorem red_spec_construct_1_after_bind_1_none (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_value)) (v4 : E .t_object_loc) (v5 : E .t_out)
    (h0 : (holds (F.object_method_4 (F.object_construct__0) v0 v4 (F.None_0)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_construct_1_after_bind_3 v2 v3 v4) v5) :=
  one (Applies.useFamily29 (Family29.red_spec_construct_1_after_bind_1_none v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_object_has_instance_after_bind (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_function_has_instance_after_bind_1_2 v2 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_object_has_instance_1_3 (F.builtin_has_instance_after_bind_0) v2 v3) v4) :=
  one (Applies.useFamily29 (Family29.red_spec_object_has_instance_after_bind v0 v1 v2 v3 v4)) d0
theorem red_spec_function_has_instance_after_bind_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_out)
    (h0 : (holds (F.object_method_4 (F.object_target_function__0) v0 v2 (F.Some_1 v3)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_function_has_instance_after_bind_2_2 v3 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_function_has_instance_after_bind_1_2 v2 v4) v5) :=
  one (Applies.useFamily30 (Family30.red_spec_function_has_instance_after_bind_1 v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_function_has_instance_after_bind_2_none (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E .t_out)
    (h0 : (holds (F.object_method_4 (F.object_has_instance__0) v0 v2 (F.None_0)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_function_has_instance_after_bind_2_2 v2 v3) v4) :=
  one (Applies.useFamily30 (Family30.red_spec_function_has_instance_after_bind_2_none v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_function_has_instance_after_bind_2_some (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_builtin_has_instance) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_out)
    (h0 : (holds (F.object_method_4 (F.object_has_instance__0) v0 v3 (F.Some_1 v2)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_object_has_instance_1_3 v2 v3 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_function_has_instance_after_bind_2_2 v3 v4) v5) :=
  one (Applies.useFamily30 (Family30.red_spec_function_has_instance_after_bind_2_some v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_to_construct_array (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_array_0) v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_array_0) v2 v3) v4) :=
  one (Applies.useFamily30 (Family30.red_spec_call_to_construct_array v0 v1 v2 v3 v4)) d0
theorem red_spec_call_array_new_no_args (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_value)) (v3 : E .t_out)
    (h0 : (v2 = (F.nil_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_array_new_1_1 v2) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_array_0) v2) v3) :=
  one (Applies.useFamily30 (Family30.red_spec_call_array_new_no_args v0 v1 v2 v3 h0)) d0
theorem red_spec_call_array_new_multiple_args (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_value)) (v3 : E .t_value) (v4 : E .t_value) (v5 : E (.seq .t_value)) (v6 : E .t_out)
    (h0 : (v2 = (F.sym47 v3 (F.sym47 v4 v5)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_array_new_1_1 v2) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_array_0) v2) v6) :=
  one (Applies.useFamily30 (Family30.red_spec_call_array_new_multiple_args v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_call_array_new_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E (.seq .t_value)) (v4 : E .t_object) (v5 : E .t_object) (v6 : E .t_object_loc) (v7 : E .t_out)
    (h0 : (v5 = (F.object_new_2 (F.prealloc_array_proto_0) (F.lit7)))) (h1 : (v4 = (F.object_for_array_2 v5 (F.builtin_define_own_prop_array_0)))) (h2 : ((F.sym42 v6 v1) = (F.object_alloc_2 v0 v4))) (d0 : Open cfg need (.expr v1 v2 (F.spec_call_array_new_2_2 v6 v3) v7)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_new_1_1 v3) v7) :=
  one (Applies.useFamily30 (Family30.red_spec_call_array_new_1 v0 v1 v2 v3 v4 v5 v6 v7 h0 h1 h2)) d0
theorem red_spec_call_array_new_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.seq .t_value)) (v5 : E .t_out)
    (h0 : (holds (F.object_set_property_5 v0 v3 (F.lit27) (F.attributes_data_intro_4 (F.JsNumber_of_int_1 (F.length_1 v4)) (F.true_0) (F.false_0) (F.false_0)) v1))) (d0 : Open cfg need (.expr v1 v2 (F.spec_call_array_new_3_3 v3 v4 (F.sym44)) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_new_2_2 v3 v4) v5) :=
  one (Applies.useFamily30 (Family30.red_spec_call_array_new_2 v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_array_new_3_nonempty (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E (.seq .t_value)) (v6 : E .t_int) (v7 : E .t_out)
    (h0 : (holds (F.object_set_property_5 v0 v3 (F.JsNumber_to_string_1 (F.JsNumber_of_int_1 v6)) (F.attributes_data_intro_4 v4 (F.true_0) (F.true_0) (F.true_0)) v1))) (d0 : Open cfg need (.expr v1 v2 (F.spec_call_array_new_3_3 v3 v5 (F.sym40 v6 (F.sym45))) v7)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_new_3_3 v3 (F.sym47 v4 v5) v6) v7) :=
  one (Applies.useFamily30 (Family30.red_spec_call_array_new_3_nonempty v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_call_array_new_3_empty (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int)
     :
    Open cfg need (.expr v0 v1 (F.spec_call_array_new_3_3 v2 (F.nil_0) v3) (F.out_ter_2 v0 v2)) :=
  leaf (Applies.useFamily30 (Family30.red_spec_call_array_new_3_empty v0 v1 v2 v3))
theorem red_spec_call_array_new_single_arg (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_value)) (v3 : E .t_value) (v4 : E .t_out)
    (h0 : (v2 = (F.sym47 v3 (F.nil_0)))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_array_new_single_1_1 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_array_0) v2) v4) :=
  one (Applies.useFamily30 (Family30.red_spec_call_array_new_single_arg v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_call_array_new_single_allocate (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_object) (v5 : E .t_object) (v6 : E .t_object_loc) (v7 : E .t_out)
    (h0 : (v5 = (F.object_new_2 (F.prealloc_array_proto_0) (F.lit7)))) (h1 : (v4 = (F.object_for_array_2 v5 (F.builtin_define_own_prop_array_0)))) (h2 : ((F.sym42 v6 v1) = (F.object_alloc_2 v0 v4))) (d0 : Open cfg need (.expr v1 v2 (F.spec_call_array_new_single_2_2 v6 v3) v7)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_new_single_1_1 v3) v7) :=
  one (Applies.useFamily30 (Family30.red_spec_call_array_new_single_allocate v0 v1 v2 v3 v4 v5 v6 v7 h0 h1 h2)) d0
theorem red_spec_call_array_new_single_not_prim_number (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_object_loc) (v5 : E .t_value)
    (h0 : (Guard.singleItem v5.val = true)) (h1 : (holds (F.object_set_property_5 v0 v4 (F.lit3) (F.attributes_data_intro_4 v5 (F.true_0) (F.true_0) (F.true_0)) v1))) (h2 : (holds (F.object_set_property_5 v1 v4 (F.lit27) (F.attributes_data_intro_4 (F.JsNumber_of_int_1 (F.sym45)) (F.true_0) (F.false_0) (F.false_0)) v2))) :
    Open cfg need (.expr v0 v3 (F.spec_call_array_new_single_2_2 v4 v5) (F.out_ter_2 v2 v4)) :=
  leaf (Applies.useFamily30 (Family30.red_spec_call_array_new_single_not_prim_number v0 v1 v2 v3 v4 v5 h0 h1 h2))
theorem red_spec_call_array_new_single_prim_number (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E .t_out) (v5 : E .t_number) (v6 : E (.reply .t_int))
    (h0 : (v3 = (F.value_prim_1 (F.prim_number_1 v5)))) (d0 : Open cfg need (.spec v0 v1 (F.spec_to_uint32_1 v5) v6)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_array_new_single_3_3 v2 v5 v6) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_array_new_single_2_2 v2 v3) v4) :=
  two (Applies.useFamily30 (Family30.red_spec_call_array_new_single_prim_number v0 v1 v2 v3 v4 v5 v6 h0)) d0 d1
theorem red_spec_call_array_new_single_number_correct (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_number) (v5 : E .t_int) (v6 : E .t_out)
    (h0 : (Guard.lengthMatch v5.val v4.val = some true)) (d0 : Open cfg need (.expr v1 v2 (F.spec_call_array_new_single_4_2 v3 v5) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_new_single_3_3 v3 v4 (F.ret_2 v1 v5)) v6) :=
  one (Applies.useFamily30 (Family30.red_spec_call_array_new_single_number_correct v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_call_array_new_single_set_length (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int)
    (h0 : (holds (F.object_set_property_5 v0 v3 (F.lit27) (F.attributes_data_intro_4 (F.JsNumber_of_int_1 v4) (F.true_0) (F.false_0) (F.false_0)) v1))) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_new_single_4_2 v3 v4) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily30 (Family30.red_spec_call_array_new_single_set_length v0 v1 v2 v3 v4 h0))
theorem red_spec_call_array_new_single_number_incorrect (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_number) (v5 : E .t_int) (v6 : E .t_out)
    (h0 : (Guard.lengthMatch v5.val v4.val = some false)) (d0 : Open cfg need (.expr v1 v2 (F.spec_error_1 (F.native_error_range_0)) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_new_single_3_3 v3 v4 (F.ret_2 v1 v5)) v6) :=
  one (Applies.useFamily30 (Family30.red_spec_call_array_new_single_number_incorrect v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_call_array_is_array_fetch_arg (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E (.seq .t_value)) (v5 : E .t_value)
    (h0 : (holds (F.arguments_from_2 v4 (F.sym47 v5 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_array_is_array_1_1 v5) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_array_is_array_0) v2 v4) v3) :=
  one (Applies.useFamily30 (Family30.red_spec_call_array_is_array_fetch_arg v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_array_is_array_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value)
    (h0 : ((F.type_of_1 v2) ≠ (F.type_object_0))) :
    Open cfg need (.expr v0 v1 (F.spec_call_array_is_array_1_1 v2) (F.out_ter_2 v0 (F.false_0))) :=
  leaf (Applies.useFamily30 (Family30.red_spec_call_array_is_array_1 v0 v1 v2 h0))
theorem red_spec_call_array_is_array_2_branch (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_out)
    (h0 : (v2 = (F.value_object_1 v3))) (h1 : (holds (F.object_method_4 (F.object_class__0) v0 v3 v4))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_array_is_array_2_3_1 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_array_is_array_1_1 v2) v5) :=
  one (Applies.useFamily30 (Family30.red_spec_call_array_is_array_2_branch v0 v1 v2 v3 v4 v5 h0 h1)) d0
theorem red_spec_call_array_is_array_2 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_string)
    (h0 : (v2 = (F.lit7))) :
    Open cfg need (.expr v0 v1 (F.spec_call_array_is_array_2_3_1 v2) (F.out_ter_2 v0 (F.true_0))) :=
  leaf (Applies.useFamily30 (Family30.red_spec_call_array_is_array_2 v0 v1 v2 h0))
theorem red_spec_call_array_is_array_3 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_string)
    (h0 : (v2 ≠ (F.lit7))) :
    Open cfg need (.expr v0 v1 (F.spec_call_array_is_array_2_3_1 v2) (F.out_ter_2 v0 (F.false_0))) :=
  leaf (Applies.useFamily30 (Family30.red_spec_call_array_is_array_3 v0 v1 v2 h0))
theorem red_spec_call_array_proto_to_string (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_object_1 v2) v4)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_array_proto_to_string_1 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_array_proto_to_string_0) v2 v3) v5) :=
  two (Applies.useFamily30 (Family30.red_spec_call_array_proto_to_string v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_call_array_proto_to_string_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit26)) v5)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_array_proto_to_string_1_2 v3 v5) v4)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_to_string_1 (F.out_ter_2 v1 v3)) v4) :=
  two (Applies.useFamily30 (Family30.red_spec_call_array_proto_to_string_1 v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_call_array_proto_to_string_2_false (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_out) (v5 : E .t_value)
    (h0 : (¬ (holds (F.is_callable_2 v1 v5)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_call_prealloc_3 (F.prealloc_object_proto_to_string_0) v3 (F.nil_0)) v4)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_to_string_1_2 v3 (F.out_ter_2 v1 v5)) v4) :=
  one (Applies.useFamily31 (Family31.red_spec_call_array_proto_to_string_2_false v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_array_proto_to_string_2_true (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_out) (v5 : E .t_value) (v6 : E .t_object_loc)
    (h0 : (holds (F.is_callable_2 v1 v5))) (h1 : (v5 = (F.value_object_1 v6))) (d0 : Open cfg need (.expr v1 v2 (F.spec_call_3 v6 v3 (F.nil_0)) v4)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_to_string_1_2 v3 (F.out_ter_2 v1 v5)) v4) :=
  one (Applies.useFamily31 (Family31.red_spec_call_array_proto_to_string_2_true v0 v1 v2 v3 v4 v5 v6 h0 h1)) d0
theorem red_spec_call_array_proto_join (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_object_1 v2) v4)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_array_proto_join_2 v4 v3) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_array_proto_join_0) v2 v3) v5) :=
  two (Applies.useFamily31 (Family31.red_spec_call_array_proto_join v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_call_array_proto_join_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_out) (v5 : E .t_out) (v6 : E (.seq .t_value))
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v5)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_array_proto_join_1_3 v3 v5 v6) v4)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_join_2 (F.out_ter_2 v1 v3) v6) v4) :=
  two (Applies.useFamily31 (Family31.red_spec_call_array_proto_join_1 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_call_array_proto_join_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_out) (v6 : E (.reply .t_int)) (v7 : E (.seq .t_value))
    (d0 : Open cfg need (.spec v1 v2 (F.spec_to_uint32_1 v4) v6)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_array_proto_join_2_3 v3 v6 v7) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_join_1_3 v3 (F.out_ter_2 v1 v4) v7) v5) :=
  two (Applies.useFamily31 (Family31.red_spec_call_array_proto_join_2 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_spec_call_array_proto_join_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_out) (v6 : E (.seq .t_value)) (v7 : E .t_value)
    (h0 : (holds (F.arguments_from_2 v6 (F.sym47 v7 (F.nil_0))))) (d0 : Open cfg need (.expr v1 v2 (F.spec_call_array_proto_join_3_3 v3 v4 v7) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_join_2_3 v3 (F.ret_2 v1 v4) v6) v5) :=
  one (Applies.useFamily31 (Family31.red_spec_call_array_proto_join_3 v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_call_array_proto_join_3_undef (v0 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_out) (v6 : E .t_out) (v7 : E .t_value)
    (h0 : (v7 = (F.undef_0))) (d0 : Open cfg need (.expr v0 v2 (F.spec_to_string_1 (F.lit2)) v6)) (d1 : Open cfg need (.expr v0 v2 (F.spec_call_array_proto_join_4_3 v3 v4 v6) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_join_3_3 v3 v4 v7) v5) :=
  two (Applies.useFamily31 (Family31.red_spec_call_array_proto_join_3_undef v0 v2 v3 v4 v5 v6 v7 h0)) d0 d1
theorem red_spec_call_array_proto_join_3_other (v0 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_out) (v6 : E .t_out) (v7 : E .t_value)
    (h0 : (v7 ≠ (F.undef_0))) (d0 : Open cfg need (.expr v0 v2 (F.spec_to_string_1 v7) v6)) (d1 : Open cfg need (.expr v0 v2 (F.spec_call_array_proto_join_4_3 v3 v4 v6) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_join_3_3 v3 v4 v7) v5) :=
  two (Applies.useFamily31 (Family31.red_spec_call_array_proto_join_3_other v0 v2 v3 v4 v5 v6 v7 h0)) d0 d1
theorem red_spec_call_array_proto_join_4 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_string)
    (h0 : (v4 = (F.sym44))) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_join_4_3 v3 v4 (F.out_ter_2 v1 v5)) (F.out_ter_2 v1 (F.lit1))) :=
  leaf (Applies.useFamily31 (Family31.red_spec_call_array_proto_join_4 v0 v1 v2 v3 v4 v5 h0))
theorem red_spec_call_array_proto_join_5 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_string) (v6 : E .t_out) (v7 : E (.reply .t_string))
    (h0 : (v4 ≠ (F.sym44))) (d0 : Open cfg need (.spec v1 v2 (F.spec_call_array_proto_join_vtsfj_2 v3 (F.sym36 (F.sym44))) v7)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_array_proto_join_5_4 v3 v4 v5 v7) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_join_4_3 v3 v4 (F.out_ter_2 v1 v5)) v6) :=
  two (Applies.useFamily31 (Family31.red_spec_call_array_proto_join_5 v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0 d1
theorem red_spec_call_array_proto_join_6 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_string) (v6 : E .t_string) (v7 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_call_array_proto_join_elements_5 v3 (F.sym36 (F.sym45)) v4 v5 v6) v7)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_join_5_4 v3 v4 v5 (F.ret_2 v1 v6)) v7) :=
  one (Applies.useFamily31 (Family31.red_spec_call_array_proto_join_6 v0 v1 v2 v3 v4 v5 v6 v7)) d0
theorem red_spec_call_array_proto_join_elements_exit (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_int) (v5 : E .t_string) (v6 : E .t_string)
    (h0 : (¬ (holds (F.sym48 v3 v4)))) :
    Open cfg need (.expr v0 v1 (F.spec_call_array_proto_join_elements_5 v2 v3 v4 v5 v6) (F.out_ter_2 v0 v6)) :=
  leaf (Applies.useFamily31 (Family31.red_spec_call_array_proto_join_elements_exit v0 v1 v2 v3 v4 v5 v6 h0))
theorem red_spec_call_array_proto_join_elements_continue (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_int) (v5 : E .t_string) (v6 : E .t_string) (v7 : E .t_string) (v8 : E .t_out)
    (h0 : (holds (F.sym48 v3 v4))) (h1 : (v7 = (F.alt3 v6 v5))) (d0 : Open cfg need (.expr v0 v1 (F.spec_call_array_proto_join_elements_1_5 v2 v3 v4 v5 v7) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_call_array_proto_join_elements_5 v2 v3 v4 v5 v6) v8) :=
  one (Applies.useFamily31 (Family31.red_spec_call_array_proto_join_elements_continue v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1)) d0
theorem red_spec_call_array_proto_join_elements_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_int) (v5 : E .t_string) (v6 : E .t_string) (v7 : E (.reply .t_string)) (v8 : E .t_out)
    (d0 : Open cfg need (.spec v0 v1 (F.spec_call_array_proto_join_vtsfj_2 v2 v3) v7)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_array_proto_join_elements_2_6 v2 v3 v4 v5 v6 v7) v8)) :
    Open cfg need (.expr v0 v1 (F.spec_call_array_proto_join_elements_1_5 v2 v3 v4 v5 v6) v8) :=
  two (Applies.useFamily31 (Family31.red_spec_call_array_proto_join_elements_1 v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_spec_call_array_proto_join_elements_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_int) (v6 : E .t_string) (v7 : E .t_string) (v8 : E .t_string) (v9 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_call_array_proto_join_elements_5 v3 (F.sym40 v4 (F.sym45)) v5 v6 (F.alt3 v7 v8)) v9)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_join_elements_2_6 v3 v4 v5 v6 v7 (F.ret_2 v1 v8)) v9) :=
  one (Applies.useFamily31 (Family31.red_spec_call_array_proto_join_elements_2 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0
theorem red_spec_call_array_proto_pop (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_out) (v5 : E (.seq .t_value))
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_object_1 v2) v4)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_array_proto_pop_1_1 v4) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_array_proto_pop_0) v2 v5) v3) :=
  two (Applies.useFamily31 (Family31.red_spec_call_array_proto_pop v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_call_array_proto_pop_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v5)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_array_proto_pop_2_2 v3 v5) v4)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_pop_1_1 (F.out_ter_2 v1 v3)) v4) :=
  two (Applies.useFamily31 (Family31.red_spec_call_array_proto_pop_1 v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_call_array_proto_pop_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_out) (v6 : E (.reply .t_int))
    (d0 : Open cfg need (.spec v1 v2 (F.spec_to_uint32_1 v4) v6)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_array_proto_pop_3_2 v3 v6) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_pop_2_2 v3 (F.out_ter_2 v1 v4)) v5) :=
  two (Applies.useFamily31 (Family31.red_spec_call_array_proto_pop_2 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_call_array_proto_pop_3_empty (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_call_array_proto_pop_3_empty_1_1 v3) v4)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_pop_3_2 v3 (F.ret_2 v1 (show E .t_int from (F.sym44)))) v4) :=
  one (Applies.useFamily31 (Family31.red_spec_call_array_proto_pop_3_empty v0 v1 v2 v3 v4)) d0
theorem red_spec_call_array_proto_pop_3_empty_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_out) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_put_4 v2 (F.lit27) (F.JsNumber_zero_0) (F.throw_true_0)) v4)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_array_proto_pop_3_empty_2_1 v4) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_array_proto_pop_3_empty_1_1 v2) v3) :=
  two (Applies.useFamily31 (Family31.red_spec_call_array_proto_pop_3_empty_1 v0 v1 v2 v3 v4)) d0 d1
theorem red_spec_call_array_proto_pop_3_empty_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_res)
    (h0 : (normalCompletion v3)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_pop_3_empty_2_1 (F.out_ter_2 v1 v3)) (F.out_ter_2 v1 (F.undef_0))) :=
  leaf (Applies.useFamily31 (Family31.red_spec_call_array_proto_pop_3_empty_2 v0 v1 v2 v3 h0))
theorem red_spec_call_array_proto_pop_3_nonempty (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_out)
    (h0 : (v4 ≠ (F.sym44))) (d0 : Open cfg need (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_1_2 v3 v4) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_pop_3_2 v3 (F.ret_2 v1 v4)) v5) :=
  one (Applies.useFamily31 (Family31.red_spec_call_array_proto_pop_3_nonempty v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_call_array_proto_pop_3_nonempty_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_string_1 (F.sym36 (F.sym43 v3 (F.sym45)))) v5)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_array_proto_pop_3_nonempty_2_2 v2 v5) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_array_proto_pop_3_nonempty_1_2 v2 v3) v4) :=
  two (Applies.useFamily31 (Family31.red_spec_call_array_proto_pop_3_nonempty_1 v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_call_array_proto_pop_3_nonempty_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_out) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_2 v3 v4) v6)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_3_3 v3 v4 v6) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_pop_3_nonempty_2_2 v3 (F.out_ter_2 v1 v4)) v5) :=
  two (Applies.useFamily31 (Family31.red_spec_call_array_proto_pop_3_nonempty_2 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_call_array_proto_pop_3_nonempty_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_value) (v6 : E .t_out) (v7 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_delete_1_4 (F.builtin_delete_default_0) v3 v4 (F.throw_true_0)) v7)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_4_4 v3 v4 v5 v7) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_pop_3_nonempty_3_3 v3 v4 (F.out_ter_2 v1 v5)) v6) :=
  two (Applies.useFamily32 (Family32.red_spec_call_array_proto_pop_3_nonempty_3 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_spec_call_array_proto_pop_3_nonempty_4 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_value) (v6 : E .t_out) (v7 : E .t_out) (v8 : E .t_res)
    (h0 : (normalCompletion v8)) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_put_4 v3 (F.lit27) v4 (F.throw_true_0)) v7)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_5_2 v5 v7) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_pop_3_nonempty_4_4 v3 v4 v5 (F.out_ter_2 v1 v8)) v6) :=
  two (Applies.useFamily32 (Family32.red_spec_call_array_proto_pop_3_nonempty_4 v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0 d1
theorem red_spec_call_array_proto_pop_3_nonempty_5 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_res)
    (h0 : (normalCompletion v4)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_pop_3_nonempty_5_2 v3 (F.out_ter_2 v1 v4)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily32 (Family32.red_spec_call_array_proto_pop_3_nonempty_5 v0 v1 v2 v3 v4 h0))
theorem red_spec_call_array_proto_push (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_object_1 v2) v5)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_array_proto_push_1_2 v5 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_array_proto_push_0) v2 v3) v4) :=
  two (Applies.useFamily32 (Family32.red_spec_call_array_proto_push v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_call_array_proto_push_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.seq .t_value)) (v5 : E .t_out) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v6)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_array_proto_push_2_3 v3 v4 v6) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_push_1_2 (F.out_ter_2 v1 v3) v4) v5) :=
  two (Applies.useFamily32 (Family32.red_spec_call_array_proto_push_1 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_call_array_proto_push_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.seq .t_value)) (v5 : E .t_value) (v6 : E (.reply .t_int)) (v7 : E .t_out)
    (d0 : Open cfg need (.spec v1 v2 (F.spec_to_uint32_1 v5) v6)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_array_proto_push_3_3 v3 v4 v6) v7)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_push_2_3 v3 v4 (F.out_ter_2 v1 v5)) v7) :=
  two (Applies.useFamily32 (Family32.red_spec_call_array_proto_push_2 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_spec_call_array_proto_push_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E (.seq .t_value)) (v5 : E .t_int) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_call_array_proto_push_4_3 v3 v4 v5) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_push_3_3 v3 v4 (F.ret_2 v1 v5)) v6) :=
  one (Applies.useFamily32 (Family32.red_spec_call_array_proto_push_3 v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_spec_call_array_proto_push_4_empty (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_call_array_proto_push_5_2 v2 (F.JsNumber_of_int_1 v3)) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_array_proto_push_4_3 v2 (F.nil_0) v3) v4) :=
  one (Applies.useFamily32 (Family32.red_spec_call_array_proto_push_4_empty v0 v1 v2 v3 v4)) d0
theorem red_spec_call_array_proto_push_4_nonempty (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E (.seq .t_value)) (v5 : E .t_int) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_call_array_proto_push_4_nonempty_1_4 v2 v4 v5 v3) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_call_array_proto_push_4_3 v2 (F.sym47 v3 v4) v5) v6) :=
  one (Applies.useFamily32 (Family32.red_spec_call_array_proto_push_4_nonempty v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_spec_call_array_proto_push_4_nonempty_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E (.seq .t_value)) (v5 : E .t_int) (v6 : E .t_out) (v7 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_string_1 (F.JsNumber_of_int_1 v5)) v7)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_array_proto_push_4_nonempty_2_5 v2 v4 v5 v3 v7) v6)) :
    Open cfg need (.expr v0 v1 (F.spec_call_array_proto_push_4_nonempty_1_4 v2 v4 v5 v3) v6) :=
  two (Applies.useFamily32 (Family32.red_spec_call_array_proto_push_4_nonempty_1 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_spec_call_array_proto_push_4_nonempty_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_value) (v6 : E (.seq .t_value)) (v7 : E .t_int) (v8 : E .t_out) (v9 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_put_4 v3 v4 v5 (F.throw_true_0)) v9)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_array_proto_push_4_nonempty_3_5 v3 v6 v7 v5 v9) v8)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_push_4_nonempty_2_5 v3 v6 v7 v5 (F.out_ter_2 v1 v4)) v8) :=
  two (Applies.useFamily32 (Family32.red_spec_call_array_proto_push_4_nonempty_2 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0 d1
theorem red_spec_call_array_proto_push_4_nonempty_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E (.seq .t_value)) (v6 : E .t_int) (v7 : E .t_out) (v8 : E .t_res)
    (h0 : (normalCompletion v8)) (d0 : Open cfg need (.expr v1 v2 (F.spec_call_array_proto_push_4_3 v3 v5 (F.sym40 v6 (F.sym45))) v7)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_push_4_nonempty_3_5 v3 v5 v6 v4 (F.out_ter_2 v1 v8)) v7) :=
  one (Applies.useFamily32 (Family32.red_spec_call_array_proto_push_4_nonempty_3 v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0
theorem red_spec_call_array_proto_push_5 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E .t_out) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_put_4 v2 (F.lit27) v3 (F.throw_true_0)) v5)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_array_proto_push_6_2 v3 v5) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_array_proto_push_5_2 v2 v3) v4) :=
  two (Applies.useFamily32 (Family32.red_spec_call_array_proto_push_5 v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_call_array_proto_push_6 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_res)
    (h0 : (normalCompletion v4)) :
    Open cfg need (.expr v0 v2 (F.spec_call_array_proto_push_6_2 v3 (F.out_ter_2 v1 v4)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily32 (Family32.red_spec_call_array_proto_push_6 v0 v1 v2 v3 v4 h0))
theorem red_spec_call_string_non_empty (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_value)) (v3 : E .t_out) (v4 : E .t_out) (v5 : E .t_value) (v6 : E .t_value)
    (h0 : (holds (F.arguments_from_2 v2 (F.sym47 v5 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_to_string_1 v5) v4)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_string_non_empty_1 v4) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_string_0) v6 v2) v3) :=
  two (Applies.useFamily32 (Family32.red_spec_call_string_non_empty v0 v1 v2 v3 v4 v5 v6 h0)) d0 d1
theorem red_spec_call_string_non_empty_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_string)
     :
    Open cfg need (.expr v0 v2 (F.spec_call_string_non_empty_1 (F.out_ter_2 v1 v3)) (F.out_ter_2 v1 v3)) :=
  leaf (Applies.useFamily32 (Family32.red_spec_call_string_non_empty_1 v0 v1 v2 v3))
theorem red_spec_call_string_empty (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value)
     :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_string_0) v2 (F.nil_0)) (F.out_ter_2 v0 (F.lit1))) :=
  leaf (Applies.useFamily32 (Family32.red_spec_call_string_empty v0 v1 v2))
theorem red_spec_construct_string_non_empty (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_out)
    (h0 : (v3 ≠ (F.nil_0))) (h1 : (holds (F.arguments_from_2 v3 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_construct_string_1_1 v2) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_string_0) v3) v4) :=
  one (Applies.useFamily32 (Family32.red_spec_construct_string_non_empty v0 v1 v2 v3 v4 h0 h1)) d0
theorem red_spec_construct_string_empty (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_construct_string_2_1 (F.out_ter_2 v0 (F.lit1))) v2)) :
    Open cfg need (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_string_0) (F.nil_0)) v2) :=
  one (Applies.useFamily32 (Family32.red_spec_construct_string_empty v0 v1 v2)) d0
theorem red_spec_construct_string_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_string_1 v2) v3)) (d1 : Open cfg need (.expr v0 v1 (F.spec_construct_string_2_1 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_construct_string_1_1 v2) v4) :=
  two (Applies.useFamily32 (Family32.red_spec_construct_string_1 v0 v1 v2 v3 v4)) d0 d1
theorem red_spec_construct_string_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_state) (v4 : E .t_execution_ctx) (v5 : E .t_object_loc) (v6 : E .t_string) (v7 : E .t_object)
    (h0 : ((F.object_proto__1 v7) = (F.prealloc_string_proto_0))) (h1 : ((F.object_class__1 v7) = (F.lit13))) (h2 : ((F.object_extensible__1 v7) = (F.true_0))) (h3 : ((F.object_prim_value__1 v7) = (F.Some_1 (show E .t_value from v6)))) (h4 : ((F.object_get_own_prop__1 v7) = (F.builtin_get_own_prop_string_0))) (h5 : ((F.sym42 v5 v2) = (F.object_alloc_2 v1 v7))) (h6 : (holds (F.object_set_property_5 v2 v5 (F.lit27) (F.attributes_data_intro_constant_1 (F.JsNumber_of_int_1 (F.String_length_1 v6))) v3))) (h7 : (canonicalStringBox v6 v7)) :
    Open cfg need (.expr v0 v4 (F.spec_construct_string_2_1 (F.out_ter_2 v1 v6)) (F.out_ter_2 v3 v5)) :=
  leaf (Applies.useFamily32 (Family32.red_spec_construct_string_2 v0 v1 v2 v3 v4 v5 v6 v7 h0 h1 h2 h3 h4 h5 h6 h7))
theorem red_spec_call_string_proto_to_string (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_string_proto_value_of_0) v2 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_string_proto_to_string_0) v2 v3) v4) :=
  one (Applies.useFamily32 (Family32.red_spec_call_string_proto_to_string v0 v1 v2 v3 v4)) d0
theorem red_spec_call_string_proto_value_of_prim_string (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value))
    (h0 : ((F.type_of_1 v2) = (F.type_string_0))) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_string_proto_value_of_0) v2 v3) (F.out_ter_2 v0 v2)) :=
  leaf (Applies.useFamily32 (Family32.red_spec_call_string_proto_value_of_prim_string v0 v1 v2 v3 h0))
theorem red_spec_call_string_proto_value_of_obj_string (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E (.seq .t_value))
    (h0 : (holds (F.object_class_3 v0 v2 (F.lit13)))) (h1 : (holds (F.object_prim_value_3 v0 v2 v3))) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_string_proto_value_of_0) (F.value_object_1 v2) v4) (F.out_ter_2 v0 v3)) :=
  leaf (Applies.useFamily32 (Family32.red_spec_call_string_proto_value_of_obj_string v0 v1 v2 v3 v4 h0 h1))
theorem red_spec_call_string_proto_value_of_obj_other (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_value)) (v4 : E .t_out)
    (h0 : (¬ (holds (F.object_class_3 v0 v2 (F.lit13))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_string_proto_value_of_0) (F.value_object_1 v2) v3) v4) :=
  one (Applies.useFamily33 (Family33.red_spec_call_string_proto_value_of_obj_other v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_call_string_proto_value_of_bad_type (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_out)
    (h0 : ((F.type_of_1 v2) ≠ (F.type_string_0))) (h1 : ((F.type_of_1 v2) ≠ (F.type_object_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_string_proto_value_of_0) v2 v3) v4) :=
  one (Applies.useFamily33 (Family33.red_spec_call_string_proto_value_of_bad_type v0 v1 v2 v3 v4 h0 h1)) d0
theorem red_spec_call_bool (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_value) (v5 : E (.seq .t_value))
    (h0 : (holds (F.arguments_from_2 v5 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_to_boolean_1 v2) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_bool_0) v4 v5) v3) :=
  one (Applies.useFamily33 (Family33.red_spec_call_bool v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_construct_bool (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_out) (v5 : E (.seq .t_value))
    (h0 : (holds (F.arguments_from_2 v5 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_to_boolean_1 v2) v4)) (d1 : Open cfg need (.expr v0 v1 (F.spec_construct_bool_1_1 v4) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_bool_0) v5) v3) :=
  two (Applies.useFamily33 (Family33.red_spec_construct_bool v0 v1 v2 v3 v4 v5 h0)) d0 d1
theorem red_spec_construct_bool_1 (v0 : E .t_object) (v1 : E .t_object_loc) (v2 : E .t_bool) (v3 : E .t_state) (v4 : E .t_state) (v5 : E .t_state) (v6 : E .t_execution_ctx)
    (h0 : ((F.sym42 v1 v3) = (F.object_alloc_2 v4 (F.object_with_primitive_value_2 (F.object_new_2 (F.prealloc_bool_proto_0) (F.lit8)) v2)))) :
    Open cfg need (.expr v5 v6 (F.spec_construct_bool_1_1 (F.out_ter_2 v4 v2)) (F.out_ter_2 v3 v1)) :=
  leaf (Applies.useFamily33 (Family33.red_spec_construct_bool_1 v0 v1 v2 v3 v4 v5 v6 h0))
theorem red_spec_call_bool_proto_to_string_bool (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_string) (v6 : E .t_bool)
    (h0 : (holds (F.value_viewable_as_4 (F.lit8) v0 v2 v6))) (h1 : (v4 = (F.convert_bool_to_string_1 v6))) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_bool_proto_to_string_0) v2 v3) (F.out_ter_2 v0 (F.value_prim_1 (F.prim_string_1 v4)))) :=
  leaf (Applies.useFamily33 (Family33.red_spec_call_bool_proto_to_string_bool v0 v1 v2 v3 v4 v6 h0 h1))
theorem red_spec_call_bool_proto_to_string_not_bool (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_out)
    (h0 : (∀ (local0 : E .t_bool), (¬ (holds (F.value_viewable_as_4 (F.lit8) v0 v2 local0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_bool_proto_to_string_0) v2 v3) v4) :=
  one (Applies.useFamily33 (Family33.red_spec_call_bool_proto_to_string_not_bool v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_call_bool_proto_value_of_bool (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_bool)
    (h0 : (holds (F.value_viewable_as_4 (F.lit8) v0 v2 v4))) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_bool_proto_value_of_0) v2 v3) (F.out_ter_2 v0 v4)) :=
  leaf (Applies.useFamily33 (Family33.red_spec_call_bool_proto_value_of_bool v0 v1 v2 v3 v4 h0))
theorem red_spec_call_bool_proto_value_of_not_bool (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_out)
    (h0 : (∀ (local0 : E .t_bool), (¬ (holds (F.value_viewable_as_4 (F.lit8) v0 v2 local0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_bool_proto_value_of_0) v2 v3) v4) :=
  one (Applies.useFamily33 (Family33.red_spec_call_bool_proto_value_of_not_bool v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_call_number_nil (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value)
     :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_number_0) v2 (F.nil_0)) (F.out_ter_2 v0 (F.JsNumber_zero_0))) :=
  leaf (Applies.useFamily33 (Family33.red_spec_call_number_nil v0 v1 v2))
theorem red_spec_call_number_not_nil (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_value) (v5 : E (.seq .t_value))
    (h0 : (v5 ≠ (F.nil_0))) (h1 : (holds (F.arguments_from_2 v5 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_to_number_1 v2) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_number_0) v4 v5) v3) :=
  one (Applies.useFamily33 (Family33.red_spec_call_number_not_nil v0 v1 v2 v3 v4 v5 h0 h1)) d0
theorem red_spec_construct_number_nil (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_construct_number_1_1 (F.out_ter_2 v0 (F.JsNumber_zero_0))) v2)) :
    Open cfg need (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_number_0) (F.nil_0)) v2) :=
  one (Applies.useFamily33 (Family33.red_spec_construct_number_nil v0 v1 v2)) d0
theorem red_spec_construct_number_not_nil (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_out) (v5 : E (.seq .t_value))
    (h0 : (v5 ≠ (F.nil_0))) (h1 : (holds (F.arguments_from_2 v5 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_to_number_1 v2) v4)) (d1 : Open cfg need (.expr v0 v1 (F.spec_construct_number_1_1 v4) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_number_0) v5) v3) :=
  two (Applies.useFamily33 (Family33.red_spec_construct_number_not_nil v0 v1 v2 v3 v4 v5 h0 h1)) d0 d1
theorem red_spec_construct_number_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_state) (v4 : E .t_object) (v5 : E .t_object_loc) (v6 : E .t_number)
    (h0 : ((F.sym42 v5 v3) = (F.object_alloc_2 v1 (F.object_with_primitive_value_2 (F.object_new_2 (F.prealloc_number_proto_0) (F.lit11)) v6)))) :
    Open cfg need (.expr v0 v2 (F.spec_construct_number_1_1 (F.out_ter_2 v1 v6)) (F.out_ter_2 v3 v5)) :=
  leaf (Applies.useFamily33 (Family33.red_spec_construct_number_1 v0 v1 v2 v3 v4 v5 v6 h0))
theorem red_spec_call_number_proto_value_of_number (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_number)
    (h0 : (holds (F.value_viewable_as_4 (F.lit11) v0 v2 v4))) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_number_proto_value_of_0) v2 v3) (F.out_ter_2 v0 v4)) :=
  leaf (Applies.useFamily33 (Family33.red_spec_call_number_proto_value_of_number v0 v1 v2 v3 v4 h0))
theorem red_spec_call_number_proto_value_of_not_number (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_out)
    (h0 : (∀ (local0 : E .t_number), (¬ (holds (F.value_viewable_as_4 (F.lit11) v0 v2 local0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_number_proto_value_of_0) v2 v3) v4) :=
  one (Applies.useFamily33 (Family33.red_spec_call_number_proto_value_of_not_number v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_error (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_native_error) (v3 : E .t_out) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_native_error_proto_1 v2) (F.undef_0)) v3)) (d1 : Open cfg need (.expr v0 v1 (F.spec_error_1_1 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_error_1 v2) v4) :=
  two (Applies.useFamily33 (Family33.red_spec_error v0 v1 v2 v3 v4)) d0 d1
theorem red_spec_error_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc)
     :
    Open cfg need (.expr v0 v2 (F.spec_error_1_1 (F.out_ter_2 v1 v3)) (F.out_ter_2 v1 (F.res_throw_1 v3))) :=
  leaf (Applies.useFamily33 (Family33.red_spec_error_1 v0 v1 v2 v3))
theorem red_spec_error_or_cst_true (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_native_error) (v3 : E .t_value) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 v2) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_error_or_cst_3 (F.true_0) v2 v3) v4) :=
  one (Applies.useFamily33 (Family33.red_spec_error_or_cst_true v0 v1 v2 v3 v4)) d0
theorem red_spec_error_or_cst_false (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_native_error) (v3 : E .t_value)
     :
    Open cfg need (.expr v0 v1 (F.spec_error_or_cst_3 (F.false_0) v2 v3) (F.out_ter_2 v0 v3)) :=
  leaf (Applies.useFamily33 (Family33.red_spec_error_or_cst_false v0 v1 v2 v3))
theorem red_spec_error_or_void_true (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_native_error) (v3 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 v2) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_error_or_void_2 (F.true_0) v2) v3) :=
  one (Applies.useFamily33 (Family33.red_spec_error_or_void_true v0 v1 v2 v3)) d0
theorem red_spec_error_or_void_false (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_native_error)
     :
    Open cfg need (.expr v0 v1 (F.spec_error_or_void_2 (F.false_0) v2) (F.out_void_1 v0)) :=
  leaf (Applies.useFamily33 (Family33.red_spec_error_or_void_false v0 v1 v2))
theorem red_spec_build_error (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object) (v3 : E .t_value) (v4 : E .t_value) (v5 : E .t_object_loc) (v6 : E .t_state) (v7 : E .t_out)
    (h0 : (v2 = (F.object_new_2 v3 (F.lit9)))) (h1 : ((F.sym42 v5 v6) = (F.object_alloc_2 v0 v2))) (d0 : Open cfg need (.expr v6 v1 (F.spec_build_error_1_2 v5 v4) v7)) :
    Open cfg need (.expr v0 v1 (F.spec_build_error_2 v3 v4) v7) :=
  one (Applies.useFamily33 (Family33.red_spec_build_error v0 v1 v2 v3 v4 v5 v6 v7 h0 h1)) d0
theorem red_spec_build_error_1_no_msg (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value)
    (h0 : (v3 = (F.undef_0))) :
    Open cfg need (.expr v0 v1 (F.spec_build_error_1_2 v2 v3) (F.out_ter_2 v0 v2)) :=
  leaf (Applies.useFamily33 (Family33.red_spec_build_error_1_no_msg v0 v1 v2 v3 h0))
theorem red_spec_build_error_1_msg (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E .t_out) (v5 : E .t_out)
    (h0 : (v3 ≠ (F.undef_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_to_string_1 v3) v4)) (d1 : Open cfg need (.expr v0 v1 (F.spec_build_error_2_2 v2 v4) v5)) :
    Open cfg need (.expr v0 v1 (F.spec_build_error_1_2 v2 v3) v5) :=
  two (Applies.useFamily34 (Family34.red_spec_build_error_1_msg v0 v1 v2 v3 v4 v5 h0)) d0 d1
theorem red_spec_build_error_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_object_loc) (v5 : E .t_string)
    (h0 : (holds (F.object_set_property_5 v1 v4 (F.lit28) (F.attributes_data_intro_4 v5 (F.true_0) (F.false_0) (F.true_0)) v2))) :
    Open cfg need (.expr v0 v3 (F.spec_build_error_2_2 v4 (F.out_ter_2 v1 v5)) (F.out_ter_2 v2 v4)) :=
  leaf (Applies.useFamily34 (Family34.red_spec_build_error_2 v0 v1 v2 v3 v4 v5 h0))
theorem red_spec_call_error (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_value) (v5 : E (.seq .t_value))
    (h0 : (holds (F.arguments_from_2 v5 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_error_proto_0) v2) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_error_0) v4 v5) v3) :=
  one (Applies.useFamily34 (Family34.red_spec_call_error v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_construct_error (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E (.seq .t_value))
    (h0 : (holds (F.arguments_from_2 v4 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_error_proto_0) v2) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_error_0) v4) v3) :=
  one (Applies.useFamily34 (Family34.red_spec_construct_error v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_call_error_proto_to_string (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_value)) (v3 : E .t_value) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_call_error_proto_to_string_1_1 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_error_proto_to_string_0) v3 v2) v4) :=
  one (Applies.useFamily34 (Family34.red_spec_call_error_proto_to_string v0 v1 v2 v3 v4)) d0
theorem red_spec_call_error_proto_to_string_1_not_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out)
    (h0 : ((F.type_of_1 v2) ≠ (F.type_object_0))) (d0 : Open cfg need (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_error_proto_to_string_1_1 v2) v3) :=
  one (Applies.useFamily34 (Family34.red_spec_call_error_proto_to_string_1_not_object v0 v1 v2 v3 h0)) d0
theorem red_spec_call_error_proto_to_string_1_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_out) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit29)) v3)) (d1 : Open cfg need (.expr v0 v1 (F.spec_call_error_proto_to_string_2_2 v2 v3) v4)) :
    Open cfg need (.expr v0 v1 (F.spec_call_error_proto_to_string_1_1 v2) v4) :=
  two (Applies.useFamily34 (Family34.red_spec_call_error_proto_to_string_1_object v0 v1 v2 v3 v4)) d0 d1
theorem red_spec_call_error_proto_to_string_2_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_call_error_proto_to_string_3_2 v3 (F.out_ter_2 v1 (F.lit9))) v4)) :
    Open cfg need (.expr v0 v2 (F.spec_call_error_proto_to_string_2_2 v3 (F.out_ter_2 v1 (F.undef_0))) v4) :=
  one (Applies.useFamily34 (Family34.red_spec_call_error_proto_to_string_2_undef v0 v1 v2 v3 v4)) d0
theorem red_spec_call_error_proto_to_string_2_not_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_out) (v6 : E .t_out)
    (h0 : (v4 ≠ (F.undef_0))) (d0 : Open cfg need (.expr v1 v2 (F.spec_to_string_1 v4) v5)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_error_proto_to_string_3_2 v3 v5) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_call_error_proto_to_string_2_2 v3 (F.out_ter_2 v1 v4)) v6) :=
  two (Applies.useFamily34 (Family34.red_spec_call_error_proto_to_string_2_not_undef v0 v1 v2 v3 v4 v5 v6 h0)) d0 d1
theorem red_spec_call_error_proto_to_string_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_out) (v6 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit28)) v5)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_error_proto_to_string_4_3 v3 v4 v5) v6)) :
    Open cfg need (.expr v0 v2 (F.spec_call_error_proto_to_string_3_2 v3 (F.out_ter_2 v1 v4)) v6) :=
  two (Applies.useFamily34 (Family34.red_spec_call_error_proto_to_string_3 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_call_error_proto_to_string_4_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_call_error_proto_to_string_5_3 v3 v4 (F.out_ter_2 v1 (F.lit1))) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_call_error_proto_to_string_4_3 v3 v4 (F.out_ter_2 v1 (F.undef_0))) v5) :=
  one (Applies.useFamily34 (Family34.red_spec_call_error_proto_to_string_4_undef v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_call_error_proto_to_string_4_not_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_value) (v6 : E .t_out) (v7 : E .t_out)
    (h0 : (v5 ≠ (F.undef_0))) (d0 : Open cfg need (.expr v1 v2 (F.spec_to_string_1 v5) v6)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_error_proto_to_string_5_3 v3 v4 v6) v7)) :
    Open cfg need (.expr v0 v2 (F.spec_call_error_proto_to_string_4_3 v3 v4 (F.out_ter_2 v1 v5)) v7) :=
  two (Applies.useFamily34 (Family34.red_spec_call_error_proto_to_string_4_not_undef v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0 d1
theorem red_spec_call_error_proto_to_string_5_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_out)
    (d0 : Open cfg need (.expr v1 v2 (F.spec_call_error_proto_to_string_6_3 v3 v4 (F.out_ter_2 v1 (F.lit1))) v5)) :
    Open cfg need (.expr v0 v2 (F.spec_call_error_proto_to_string_5_3 v3 v4 (F.out_ter_2 v1 (F.undef_0))) v5) :=
  one (Applies.useFamily34 (Family34.red_spec_call_error_proto_to_string_5_undef v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_call_error_proto_to_string_5_not_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_value) (v6 : E .t_out) (v7 : E .t_out)
    (h0 : (v5 ≠ (F.undef_0))) (d0 : Open cfg need (.expr v1 v2 (F.spec_to_string_1 v5) v6)) (d1 : Open cfg need (.expr v1 v2 (F.spec_call_error_proto_to_string_6_3 v3 v4 v6) v7)) :
    Open cfg need (.expr v0 v2 (F.spec_call_error_proto_to_string_5_3 v3 v4 (F.out_ter_2 v1 v5)) v7) :=
  two (Applies.useFamily34 (Family34.red_spec_call_error_proto_to_string_5_not_undef v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0 d1
theorem red_spec_call_error_proto_to_string_6 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_string) (v6 : E .t_string)
    (h0 : (v6 = (choose (v4 = (F.lit1)) v5 (choose (v5 = (F.lit1)) v4 (F.string_concat_2 (F.string_concat_2 v4 (F.lit4)) v5))))) :
    Open cfg need (.expr v0 v2 (F.spec_call_error_proto_to_string_6_3 v3 v4 (F.out_ter_2 v1 v5)) (F.out_ter_2 v1 v6)) :=
  leaf (Applies.useFamily34 (Family34.red_spec_call_error_proto_to_string_6 v0 v1 v2 v3 v4 v5 v6 h0))
theorem red_spec_call_native_error (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_native_error) (v5 : E .t_value) (v6 : E (.seq .t_value))
    (h0 : (holds (F.arguments_from_2 v6 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_native_error_proto_1 v4) v2) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_native_error_1 v4) v5 v6) v3) :=
  one (Applies.useFamily34 (Family34.red_spec_call_native_error v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_construct_native_error (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E .t_native_error) (v5 : E (.seq .t_value))
    (h0 : (holds (F.arguments_from_2 v5 (F.sym47 v2 (F.nil_0))))) (d0 : Open cfg need (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_native_error_proto_1 v4) v2) v3)) :
    Open cfg need (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_native_error_1 v4) v5) v3) :=
  one (Applies.useFamily34 (Family34.red_spec_construct_native_error v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_construct_implementation (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_prealloc) (v3 : E (.seq .t_value)) (v4 : E .t_out)
    (h0 : (holds (F.implementation_prealloc_1 v2))) :
    Open cfg need (.expr v0 v1 (F.spec_construct_prealloc_2 v2 v3) v4) :=
  leaf (Applies.useFamily34 (Family34.red_spec_construct_implementation v0 v1 v2 v3 v4 h0))
theorem red_spec_call_implementation (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_prealloc) (v3 : E .t_value) (v4 : E (.seq .t_value)) (v5 : E .t_out)
    (h0 : (holds (F.implementation_prealloc_1 v2))) :
    Open cfg need (.expr v0 v1 (F.spec_call_prealloc_3 v2 v3 v4) v5) :=
  leaf (Applies.useFamily34 (Family34.red_spec_call_implementation v0 v1 v2 v3 v4 v5 h0))
theorem red_spec_abort (α : Ty) (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.request α)) (v4 : E .t_out)
    (h0 : ((F.out_of_ext_spec_1 v2) = (F.Some_1 v4))) (h1 : (holds (F.abort_1 v4))) (h2 : (¬ (holds (F.abort_intercepted_spec_1 v2)))) :
    Open cfg need (.spec v0 v1 v2 (abnormal α v4)) :=
  leaf (Applies.useFamily34 (Family34.red_spec_abort α v0 v1 v2 v4 h0 h1 h2))
theorem red_spec_to_int32 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E (.reply .t_int))
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_number_1 v2) v3)) (d1 : Open cfg need (.spec v0 v1 (F.spec_to_int32_1_1 v3) v4)) :
    Open cfg need (.spec v0 v1 (F.spec_to_int32_1 v2) v4) :=
  two (Applies.useFamily34 (Family34.red_spec_to_int32 v0 v1 v2 v3 v4)) d0 d1
theorem red_spec_to_int32_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_number)
     :
    Open cfg need (.spec v0 v2 (F.spec_to_int32_1_1 (F.out_ter_2 v1 v3)) (F.ret_2 v1 (F.JsNumber_to_int32_1 v3))) :=
  leaf (Applies.useFamily34 (Family34.red_spec_to_int32_1 v0 v1 v2 v3))
theorem red_spec_to_uint32 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E .t_out) (v4 : E (.reply .t_int))
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_number_1 v2) v3)) (d1 : Open cfg need (.spec v0 v1 (F.spec_to_uint32_1_1 v3) v4)) :
    Open cfg need (.spec v0 v1 (F.spec_to_uint32_1 v2) v4) :=
  two (Applies.useFamily34 (Family34.red_spec_to_uint32 v0 v1 v2 v3 v4)) d0 d1
theorem red_spec_to_uint32_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_number)
     :
    Open cfg need (.spec v0 v2 (F.spec_to_uint32_1_1 (F.out_ter_2 v1 v3)) (F.ret_2 v1 (F.JsNumber_to_uint32_1 v3))) :=
  leaf (Applies.useFamily34 (Family34.red_spec_to_uint32_1 v0 v1 v2 v3))
theorem red_spec_convert_twice (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_ext_expr) (v3 : E .t_ext_expr) (v4 : E .t_out) (v5 : E (.reply (.pair .t_value .t_value)))
    (d0 : Open cfg need (.expr v0 v1 v2 v4)) (d1 : Open cfg need (.spec v0 v1 (F.spec_convert_twice_1_2 v4 v3) v5)) :
    Open cfg need (.spec v0 v1 (F.spec_convert_twice_2 v2 v3) v5) :=
  two (Applies.useFamily35 (Family35.red_spec_convert_twice v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_convert_twice_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_ext_expr) (v5 : E .t_out) (v6 : E (.reply (.pair .t_value .t_value)))
    (d0 : Open cfg need (.expr v1 v2 v4 v5)) (d1 : Open cfg need (.spec v1 v2 (F.spec_convert_twice_2_2 v3 v5) v6)) :
    Open cfg need (.spec v0 v2 (F.spec_convert_twice_1_2 (F.out_ter_2 v1 v3) v4) v6) :=
  two (Applies.useFamily35 (Family35.red_spec_convert_twice_1 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_convert_twice_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E .t_value)
     :
    Open cfg need (.spec v0 v2 (F.spec_convert_twice_2_2 v3 (F.out_ter_2 v1 v4)) (F.ret_2 v1 (F.sym42 v3 v4))) :=
  leaf (Applies.useFamily35 (Family35.red_spec_convert_twice_2 v0 v1 v2 v3 v4))
theorem red_spec_expr_get_value_conv (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_expr) (v3 : E .t_conv) (v4 : E (.reply .t_value)) (v5 : E (.reply .t_value))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1 v2) v5)) (d1 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_conv_1_2 v3 v5) v4)) :
    Open cfg need (.spec v0 v1 (F.spec_expr_get_value_conv_2 v3 v2) v4) :=
  two (Applies.useFamily35 (Family35.red_spec_expr_get_value_conv v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_expr_get_value_conv_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_conv) (v4 : E .t_value) (v5 : E .t_out) (v6 : E (.reply .t_value))
    (d0 : Open cfg need (.expr v1 v2 (F.alt0 v3 v4) v5)) (d1 : Open cfg need (.spec v0 v2 (F.spec_expr_get_value_conv_2_1 v5) v6)) :
    Open cfg need (.spec v0 v2 (F.spec_expr_get_value_conv_1_2 v3 (F.ret_2 v1 v4)) v6) :=
  two (Applies.useFamily35 (Family35.red_spec_expr_get_value_conv_1 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_expr_get_value_conv_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value)
     :
    Open cfg need (.spec v0 v2 (F.spec_expr_get_value_conv_2_1 (F.out_ter_2 v1 v3)) (F.vret_2 v1 v3)) :=
  leaf (Applies.useFamily35 (Family35.red_spec_expr_get_value_conv_2 v0 v1 v2 v3))
theorem red_spec_list_expr (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_expr)) (v3 : E (.reply (.seq .t_value)))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_list_expr_1_2 (F.nil_0) v2) v3)) :
    Open cfg need (.spec v0 v1 (F.spec_list_expr_1 v2) v3) :=
  one (Applies.useFamily35 (Family35.red_spec_list_expr v0 v1 v2 v3)) d0
theorem red_spec_list_expr_1_nil (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_value))
     :
    Open cfg need (.spec v0 v1 (F.spec_list_expr_1_2 v2 (F.nil_0)) (F.ret_2 v0 v2)) :=
  leaf (Applies.useFamily35 (Family35.red_spec_list_expr_1_nil v0 v1 v2))
theorem red_spec_list_expr_1_cons (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.seq .t_value)) (v3 : E (.seq .t_expr)) (v4 : E .t_expr) (v5 : E (.reply .t_value)) (v6 : E (.reply (.seq .t_value)))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1 v4) v5)) (d1 : Open cfg need (.spec v0 v1 (F.spec_list_expr_2_3 v2 v5 v3) v6)) :
    Open cfg need (.spec v0 v1 (F.spec_list_expr_1_2 v2 (F.sym47 v4 v3)) v6) :=
  two (Applies.useFamily35 (Family35.red_spec_list_expr_1_cons v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_list_expr_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E (.seq .t_value)) (v5 : E (.seq .t_expr)) (v6 : E (.reply (.seq .t_value)))
    (d0 : Open cfg need (.spec v1 v2 (F.spec_list_expr_1_2 (F.sym38 v4 v3) v5) v6)) :
    Open cfg need (.spec v0 v2 (F.spec_list_expr_2_3 v4 (F.ret_2 v1 v3) v5) v6) :=
  one (Applies.useFamily35 (Family35.red_spec_list_expr_2 v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_spec_to_descriptor_not_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.reply .t_descriptor))
    (h0 : ((F.type_of_1 v2) ≠ (F.type_object_0))) (d0 : Open cfg need (.spec v0 v1 (F.spec_error_spec_1 (F.native_error_type_0)) v3)) :
    Open cfg need (.spec v0 v1 (F.spec_to_descriptor_1 v2) v3) :=
  one (Applies.useFamily35 (Family35.red_spec_to_descriptor_not_object v0 v1 v2 v3 h0)) d0
theorem red_spec_to_descriptor_object (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_descriptor) (v4 : E (.reply .t_descriptor))
    (h0 : (v3 = (F.descriptor_intro_empty_0))) (d0 : Open cfg need (.spec v0 v1 (F.spec_to_descriptor_1a_2 v2 v3) v4)) :
    Open cfg need (.spec v0 v1 (F.spec_to_descriptor_1 v2) v4) :=
  one (Applies.useFamily35 (Family35.red_spec_to_descriptor_object v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_to_descriptor_1a (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_out) (v3 : E .t_object_loc) (v4 : E .t_descriptor) (v5 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit24)) v2)) (d1 : Open cfg need (.spec v0 v1 (F.spec_to_descriptor_1b_3 v2 v3 v4) v5)) :
    Open cfg need (.spec v0 v1 (F.spec_to_descriptor_1a_2 v3 v4) v5) :=
  two (Applies.useFamily35 (Family35.red_spec_to_descriptor_1a v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_to_descriptor_1b_false (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_descriptor) (v5 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.spec v1 v2 (F.spec_to_descriptor_2a_2 v3 v4) v5)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_1b_3 (F.out_ter_2 v1 (F.false_0)) v3 v4) v5) :=
  one (Applies.useFamily35 (Family35.red_spec_to_descriptor_1b_false v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_to_descriptor_1b_true (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_out) (v4 : E .t_object_loc) (v5 : E .t_descriptor) (v6 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit24)) v3)) (d1 : Open cfg need (.spec v1 v2 (F.spec_to_descriptor_1c_3 v3 v4 v5) v6)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_1b_3 (F.out_ter_2 v1 (F.true_0)) v4 v5) v6) :=
  two (Applies.useFamily35 (Family35.red_spec_to_descriptor_1b_true v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_to_descriptor_1c (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_bool) (v6 : E .t_descriptor) (v7 : E .t_descriptor) (v8 : E (.reply .t_descriptor))
    (h0 : (v5 = (F.convert_value_to_boolean_1 v4))) (h1 : (v7 = (F.descriptor_with_enumerable_2 v6 (F.Some_1 v5)))) (d0 : Open cfg need (.spec v1 v2 (F.spec_to_descriptor_2a_2 v3 v7) v8)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_1c_3 (F.out_ter_2 v1 v4) v3 v6) v8) :=
  one (Applies.useFamily35 (Family35.red_spec_to_descriptor_1c v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1)) d0
theorem red_spec_to_descriptor_2a (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_out) (v3 : E .t_object_loc) (v4 : E .t_descriptor) (v5 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit22)) v2)) (d1 : Open cfg need (.spec v0 v1 (F.spec_to_descriptor_2b_3 v2 v3 v4) v5)) :
    Open cfg need (.spec v0 v1 (F.spec_to_descriptor_2a_2 v3 v4) v5) :=
  two (Applies.useFamily35 (Family35.red_spec_to_descriptor_2a v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_to_descriptor_2b_false (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_descriptor) (v5 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.spec v1 v2 (F.spec_to_descriptor_3a_2 v3 v4) v5)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_2b_3 (F.out_ter_2 v1 (F.false_0)) v3 v4) v5) :=
  one (Applies.useFamily35 (Family35.red_spec_to_descriptor_2b_false v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_to_descriptor_2b_true (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_out) (v4 : E .t_object_loc) (v5 : E .t_descriptor) (v6 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit22)) v3)) (d1 : Open cfg need (.spec v1 v2 (F.spec_to_descriptor_2c_3 v3 v4 v5) v6)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_2b_3 (F.out_ter_2 v1 (F.true_0)) v4 v5) v6) :=
  two (Applies.useFamily35 (Family35.red_spec_to_descriptor_2b_true v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_to_descriptor_2c (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_bool) (v6 : E .t_descriptor) (v7 : E .t_descriptor) (v8 : E (.reply .t_descriptor))
    (h0 : (v5 = (F.convert_value_to_boolean_1 v4))) (h1 : (v7 = (F.descriptor_with_configurable_2 v6 (F.Some_1 v5)))) (d0 : Open cfg need (.spec v1 v2 (F.spec_to_descriptor_3a_2 v3 v7) v8)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_2c_3 (F.out_ter_2 v1 v4) v3 v6) v8) :=
  one (Applies.useFamily35 (Family35.red_spec_to_descriptor_2c v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1)) d0
theorem red_spec_to_descriptor_3a (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_out) (v3 : E .t_object_loc) (v4 : E .t_descriptor) (v5 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit34)) v2)) (d1 : Open cfg need (.spec v0 v1 (F.spec_to_descriptor_3b_3 v2 v3 v4) v5)) :
    Open cfg need (.spec v0 v1 (F.spec_to_descriptor_3a_2 v3 v4) v5) :=
  two (Applies.useFamily35 (Family35.red_spec_to_descriptor_3a v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_to_descriptor_3b_false (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_descriptor) (v5 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.spec v1 v2 (F.spec_to_descriptor_4a_2 v3 v4) v5)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_3b_3 (F.out_ter_2 v1 (F.false_0)) v3 v4) v5) :=
  one (Applies.useFamily35 (Family35.red_spec_to_descriptor_3b_false v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_to_descriptor_3b_true (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_out) (v4 : E .t_object_loc) (v5 : E .t_descriptor) (v6 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit34)) v3)) (d1 : Open cfg need (.spec v1 v2 (F.spec_to_descriptor_3c_3 v3 v4 v5) v6)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_3b_3 (F.out_ter_2 v1 (F.true_0)) v4 v5) v6) :=
  two (Applies.useFamily35 (Family35.red_spec_to_descriptor_3b_true v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_to_descriptor_3c (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_descriptor) (v6 : E .t_descriptor) (v7 : E (.reply .t_descriptor))
    (h0 : (v6 = (F.descriptor_with_value_2 v5 (F.Some_1 v4)))) (d0 : Open cfg need (.spec v1 v2 (F.spec_to_descriptor_4a_2 v3 v6) v7)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_3c_3 (F.out_ter_2 v1 v4) v3 v5) v7) :=
  one (Applies.useFamily35 (Family35.red_spec_to_descriptor_3c v0 v1 v2 v3 v4 v5 v6 v7 h0)) d0
theorem red_spec_to_descriptor_4a (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_out) (v3 : E .t_object_loc) (v4 : E .t_descriptor) (v5 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit35)) v2)) (d1 : Open cfg need (.spec v0 v1 (F.spec_to_descriptor_4b_3 v2 v3 v4) v5)) :
    Open cfg need (.spec v0 v1 (F.spec_to_descriptor_4a_2 v3 v4) v5) :=
  two (Applies.useFamily36 (Family36.red_spec_to_descriptor_4a v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_to_descriptor_4b_false (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_descriptor) (v5 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.spec v1 v2 (F.spec_to_descriptor_5a_2 v3 v4) v5)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_4b_3 (F.out_ter_2 v1 (F.false_0)) v3 v4) v5) :=
  one (Applies.useFamily36 (Family36.red_spec_to_descriptor_4b_false v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_to_descriptor_4b_true (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_out) (v4 : E .t_object_loc) (v5 : E .t_descriptor) (v6 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit35)) v3)) (d1 : Open cfg need (.spec v1 v2 (F.spec_to_descriptor_4c_3 v3 v4 v5) v6)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_4b_3 (F.out_ter_2 v1 (F.true_0)) v4 v5) v6) :=
  two (Applies.useFamily36 (Family36.red_spec_to_descriptor_4b_true v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_to_descriptor_4c (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_bool) (v6 : E .t_descriptor) (v7 : E .t_descriptor) (v8 : E (.reply .t_descriptor))
    (h0 : (v5 = (F.convert_value_to_boolean_1 v4))) (h1 : (v7 = (F.descriptor_with_writable_2 v6 (F.Some_1 v5)))) (d0 : Open cfg need (.spec v1 v2 (F.spec_to_descriptor_5a_2 v3 v7) v8)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_4c_3 (F.out_ter_2 v1 v4) v3 v6) v8) :=
  one (Applies.useFamily36 (Family36.red_spec_to_descriptor_4c v0 v1 v2 v3 v4 v5 v6 v7 v8 h0 h1)) d0
theorem red_spec_to_descriptor_5a (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_out) (v3 : E .t_object_loc) (v4 : E .t_descriptor) (v5 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit25)) v2)) (d1 : Open cfg need (.spec v0 v1 (F.spec_to_descriptor_5b_3 v2 v3 v4) v5)) :
    Open cfg need (.spec v0 v1 (F.spec_to_descriptor_5a_2 v3 v4) v5) :=
  two (Applies.useFamily36 (Family36.red_spec_to_descriptor_5a v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_to_descriptor_5b_false (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_descriptor) (v5 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.spec v1 v2 (F.spec_to_descriptor_6a_2 v3 v4) v5)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_5b_3 (F.out_ter_2 v1 (F.false_0)) v3 v4) v5) :=
  one (Applies.useFamily36 (Family36.red_spec_to_descriptor_5b_false v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_to_descriptor_5b_true (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_out) (v4 : E .t_object_loc) (v5 : E .t_descriptor) (v6 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit25)) v3)) (d1 : Open cfg need (.spec v1 v2 (F.spec_to_descriptor_5c_3 v3 v4 v5) v6)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_5b_3 (F.out_ter_2 v1 (F.true_0)) v4 v5) v6) :=
  two (Applies.useFamily36 (Family36.red_spec_to_descriptor_5b_true v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_to_descriptor_5c_error (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_descriptor) (v6 : E (.reply .t_descriptor))
    (h0 : (((F.is_callable_2 v1 v4) = (F.false_0)) ∧ (v4 ≠ (F.undef_0)))) (d0 : Open cfg need (.spec v1 v2 (F.spec_error_spec_1 (F.native_error_type_0)) v6)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_5c_3 (F.out_ter_2 v1 v4) v3 v5) v6) :=
  one (Applies.useFamily36 (Family36.red_spec_to_descriptor_5c_error v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_to_descriptor_5c_ok (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_descriptor) (v6 : E .t_descriptor) (v7 : E (.reply .t_descriptor))
    (h0 : (¬ (((F.is_callable_2 v1 v4) = (F.false_0)) ∧ (v4 ≠ (F.undef_0))))) (h1 : (v6 = (F.descriptor_with_get_2 v5 (F.Some_1 v4)))) (d0 : Open cfg need (.spec v1 v2 (F.spec_to_descriptor_6a_2 v3 v6) v7)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_5c_3 (F.out_ter_2 v1 v4) v3 v5) v7) :=
  one (Applies.useFamily36 (Family36.red_spec_to_descriptor_5c_ok v0 v1 v2 v3 v4 v5 v6 v7 h0 h1)) d0
theorem red_spec_to_descriptor_6a (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_out) (v3 : E .t_object_loc) (v4 : E .t_descriptor) (v5 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit32)) v2)) (d1 : Open cfg need (.spec v0 v1 (F.spec_to_descriptor_6b_3 v2 v3 v4) v5)) :
    Open cfg need (.spec v0 v1 (F.spec_to_descriptor_6a_2 v3 v4) v5) :=
  two (Applies.useFamily36 (Family36.red_spec_to_descriptor_6a v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_to_descriptor_6b_false (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_descriptor) (v5 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.spec v1 v2 (F.spec_to_descriptor_7_2 v3 v4) v5)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_6b_3 (F.out_ter_2 v1 (F.false_0)) v3 v4) v5) :=
  one (Applies.useFamily36 (Family36.red_spec_to_descriptor_6b_false v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_to_descriptor_6b_true (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_out) (v4 : E .t_object_loc) (v5 : E .t_descriptor) (v6 : E (.reply .t_descriptor))
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit32)) v3)) (d1 : Open cfg need (.spec v1 v2 (F.spec_to_descriptor_6c_3 v3 v4 v5) v6)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_6b_3 (F.out_ter_2 v1 (F.true_0)) v4 v5) v6) :=
  two (Applies.useFamily36 (Family36.red_spec_to_descriptor_6b_true v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_to_descriptor_6c_error (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_descriptor) (v6 : E (.reply .t_descriptor))
    (h0 : (((F.is_callable_2 v1 v4) = (F.false_0)) ∧ (v4 ≠ (F.undef_0)))) (d0 : Open cfg need (.spec v1 v2 (F.spec_error_spec_1 (F.native_error_type_0)) v6)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_6c_3 (F.out_ter_2 v1 v4) v3 v5) v6) :=
  one (Applies.useFamily36 (Family36.red_spec_to_descriptor_6c_error v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_to_descriptor_6c_ok (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_descriptor) (v6 : E .t_descriptor) (v7 : E (.reply .t_descriptor))
    (h0 : (¬ (((F.is_callable_2 v1 v4) = (F.false_0)) ∧ (v4 ≠ (F.undef_0))))) (h1 : (v6 = (F.descriptor_with_set_2 v5 (F.Some_1 v4)))) (d0 : Open cfg need (.spec v1 v2 (F.spec_to_descriptor_7_2 v3 v6) v7)) :
    Open cfg need (.spec v0 v2 (F.spec_to_descriptor_6c_3 (F.out_ter_2 v1 v4) v3 v5) v7) :=
  one (Applies.useFamily36 (Family36.red_spec_to_descriptor_6c_ok v0 v1 v2 v3 v4 v5 v6 v7 h0 h1)) d0
theorem red_spec_to_descriptor_7_error (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_descriptor) (v4 : E (.reply .t_descriptor))
    (h0 : (holds (F.descriptor_inconsistent_1 v3))) (d0 : Open cfg need (.spec v0 v1 (F.spec_error_spec_1 (F.native_error_type_0)) v4)) :
    Open cfg need (.spec v0 v1 (F.spec_to_descriptor_7_2 v2 v3) v4) :=
  one (Applies.useFamily36 (Family36.red_spec_to_descriptor_7_error v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_to_descriptor_7_ok (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_descriptor)
    (h0 : (¬ (holds (F.descriptor_inconsistent_1 v3)))) :
    Open cfg need (.spec v0 v1 (F.spec_to_descriptor_7_2 v2 v3) (F.ret_2 v0 v3)) :=
  leaf (Applies.useFamily36 (Family36.red_spec_to_descriptor_7_ok v0 v1 v2 v3 h0))
theorem red_spec_object_get_own_prop (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_builtin_get_own_prop) (v5 : E (.reply .t_full_descriptor))
    (h0 : (holds (F.object_method_4 (F.object_get_own_prop__0) v0 v2 v4))) (d0 : Open cfg need (.spec v0 v1 (F.spec_object_get_own_prop_1_3 v4 v2 v3) v5)) :
    Open cfg need (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v5) :=
  one (Applies.useFamily36 (Family36.red_spec_object_get_own_prop v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_object_get_own_prop_1_default (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E (.opt .t_attributes)) (v5 : E (.reply .t_full_descriptor))
    (h0 : (holds (F.object_property_4 v0 v2 v3 v4))) (d0 : Open cfg need (.spec v0 v1 (F.spec_object_get_own_prop_2_3 v2 v3 v4) v5)) :
    Open cfg need (.spec v0 v1 (F.spec_object_get_own_prop_1_3 (F.builtin_get_own_prop_default_0) v2 v3) v5) :=
  one (Applies.useFamily36 (Family36.red_spec_object_get_own_prop_1_default v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_object_get_own_prop_2_none (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string)
     :
    Open cfg need (.spec v0 v1 (F.spec_object_get_own_prop_2_3 v2 v3 (F.None_0)) (F.dret_2 v0 (F.full_descriptor_undef_0))) :=
  leaf (Applies.useFamily36 (Family36.red_spec_object_get_own_prop_2_none v0 v1 v2 v3))
theorem red_spec_object_get_own_prop_2_some_data (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_attributes)
     :
    Open cfg need (.spec v0 v1 (F.spec_object_get_own_prop_2_3 v2 v3 (F.Some_1 v4)) (F.ret_2 v0 (F.full_descriptor_some_1 v4))) :=
  leaf (Applies.useFamily36 (Family36.red_spec_object_get_own_prop_2_some_data v0 v1 v2 v3 v4))
theorem red_spec_object_get_own_prop_args_obj (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E (.reply .t_full_descriptor)) (v5 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_object_get_own_prop_1_3 (F.builtin_get_own_prop_default_0) v2 v3) v5)) (d1 : Open cfg need (.spec v0 v1 (F.spec_args_obj_get_own_prop_1_3 v2 v3 v5) v4)) :
    Open cfg need (.spec v0 v1 (F.spec_object_get_own_prop_1_3 (F.builtin_get_own_prop_args_obj_0) v2 v3) v4) :=
  two (Applies.useFamily36 (Family36.red_spec_object_get_own_prop_args_obj v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_object_get_own_prop_args_obj_1_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string)
     :
    Open cfg need (.spec v0 v2 (F.spec_args_obj_get_own_prop_1_3 v3 v4 (F.ret_2 v1 (F.full_descriptor_undef_0))) (F.ret_2 v1 (F.full_descriptor_undef_0))) :=
  leaf (Applies.useFamily36 (Family36.red_spec_object_get_own_prop_args_obj_1_undef v0 v1 v2 v3 v4))
theorem red_spec_object_get_own_prop_args_obj_1_attrs (v0 : E .t_object_loc) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_attributes) (v7 : E (.reply .t_full_descriptor)) (v8 : E (.reply .t_full_descriptor))
    (h0 : (holds (F.object_method_4 (F.object_parameter_map__0) v2 v4 (F.Some_1 v0)))) (d0 : Open cfg need (.spec v2 v3 (F.spec_object_get_own_prop_2 v0 v5) v8)) (d1 : Open cfg need (.spec v2 v3 (F.spec_args_obj_get_own_prop_2_5 v4 v5 v0 v6 v8) v7)) :
    Open cfg need (.spec v1 v3 (F.spec_args_obj_get_own_prop_1_3 v4 v5 (F.ret_2 v2 (F.full_descriptor_some_1 v6))) v7) :=
  two (Applies.useFamily36 (Family36.red_spec_object_get_own_prop_args_obj_1_attrs v0 v1 v2 v3 v4 v5 v6 v7 v8 h0)) d0 d1
theorem red_spec_object_get_own_prop_args_obj_2_attrs (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_execution_ctx) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_object_loc) (v7 : E .t_attributes) (v8 : E .t_attributes) (v9 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.expr v1 v3 (F.spec_object_get_2 v6 v5) v0)) (d1 : Open cfg need (.spec v1 v3 (F.spec_args_obj_get_own_prop_3_2 v7 v0) v9)) :
    Open cfg need (.spec v2 v3 (F.spec_args_obj_get_own_prop_2_5 v4 v5 v6 v7 (F.ret_2 v1 (F.full_descriptor_some_1 v8))) v9) :=
  two (Applies.useFamily36 (Family36.red_spec_object_get_own_prop_args_obj_2_attrs v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)) d0 d1
theorem red_spec_object_get_own_prop_args_obj_3 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_attributes_data) (v3 : E .t_state) (v4 : E .t_value) (v5 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v3 v1 (F.spec_args_obj_get_own_prop_4_1 (F.attributes_data_with_value_2 v2 v4)) v5)) :
    Open cfg need (.spec v0 v1 (F.spec_args_obj_get_own_prop_3_2 (F.attributes_data_of_1 v2) (F.out_ter_2 v3 v4)) v5) :=
  one (Applies.useFamily37 (Family37.red_spec_object_get_own_prop_args_obj_3 v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_object_get_own_prop_args_obj_2_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_object_loc) (v6 : E .t_attributes) (v7 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v0 v2 (F.spec_args_obj_get_own_prop_4_1 v6) v7)) :
    Open cfg need (.spec v1 v2 (F.spec_args_obj_get_own_prop_2_5 v3 v4 v5 v6 (F.ret_2 v0 (F.full_descriptor_undef_0))) v7) :=
  one (Applies.useFamily37 (Family37.red_spec_object_get_own_prop_args_obj_2_undef v0 v1 v2 v3 v4 v5 v6 v7)) d0
theorem red_spec_object_get_own_prop_args_obj_4 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_attributes)
     :
    Open cfg need (.spec v0 v1 (F.spec_args_obj_get_own_prop_4_1 v2) (F.ret_2 v0 (F.full_descriptor_some_1 v2))) :=
  leaf (Applies.useFamily37 (Family37.red_spec_object_get_own_prop_args_obj_4 v0 v1 v2))
theorem red_spec_object_get_own_prop_string (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E (.reply .t_full_descriptor)) (v5 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_object_get_own_prop_1_3 (F.builtin_get_own_prop_default_0) v2 v3) v5)) (d1 : Open cfg need (.spec v0 v1 (F.spec_string_get_own_prop_1_3 v2 v3 v5) v4)) :
    Open cfg need (.spec v0 v1 (F.spec_object_get_own_prop_1_3 (F.builtin_get_own_prop_string_0) v2 v3) v4) :=
  two (Applies.useFamily37 (Family37.red_spec_object_get_own_prop_string v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_object_get_own_prop_string_1_attrs (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_attributes)
     :
    Open cfg need (.spec v0 v2 (F.spec_string_get_own_prop_1_3 v3 v4 (F.ret_2 v1 (F.full_descriptor_some_1 v5))) (F.ret_2 v1 (F.full_descriptor_some_1 v5))) :=
  leaf (Applies.useFamily37 (Family37.red_spec_object_get_own_prop_string_1_attrs v0 v1 v2 v3 v4 v5))
theorem red_spec_object_get_own_prop_string_1_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E (.reply .t_int)) (v6 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v1 v2 (F.spec_to_int32_1 v4) v5)) (d1 : Open cfg need (.spec v1 v2 (F.spec_string_get_own_prop_2_3 v3 v4 v5) v6)) :
    Open cfg need (.spec v0 v2 (F.spec_string_get_own_prop_1_3 v3 v4 (F.ret_2 v1 (F.full_descriptor_undef_0))) v6) :=
  two (Applies.useFamily37 (Family37.red_spec_object_get_own_prop_string_1_undef v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_object_get_own_prop_string_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_int) (v6 : E .t_out) (v7 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.expr v1 v2 (F.spec_to_string_1 (F.abs_1 v5)) v6)) (d1 : Open cfg need (.spec v1 v2 (F.spec_string_get_own_prop_3_3 v3 v4 v6) v7)) :
    Open cfg need (.spec v0 v2 (F.spec_string_get_own_prop_2_3 v3 v4 (F.ret_2 v1 v5)) v7) :=
  two (Applies.useFamily37 (Family37.red_spec_object_get_own_prop_string_2 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_spec_object_get_own_prop_string_3_different (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_string)
    (h0 : (v4 ≠ v5)) :
    Open cfg need (.spec v0 v2 (F.spec_string_get_own_prop_3_3 v3 v4 (F.out_ter_2 v1 v5)) (F.ret_2 v1 (F.full_descriptor_undef_0))) :=
  leaf (Applies.useFamily37 (Family37.red_spec_object_get_own_prop_string_3_different v0 v1 v2 v3 v4 v5 h0))
theorem red_spec_object_get_own_prop_string_3_same (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_string) (v6 : E (.reply .t_full_descriptor))
    (h0 : (holds (F.object_prim_value_3 v1 v3 v4))) (d0 : Open cfg need (.spec v1 v2 (F.spec_string_get_own_prop_4_2 v5 v4) v6)) :
    Open cfg need (.spec v0 v2 (F.spec_string_get_own_prop_3_3 v3 v5 (F.out_ter_2 v1 v5)) v6) :=
  one (Applies.useFamily37 (Family37.red_spec_object_get_own_prop_string_3_same v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_object_get_own_prop_string_4 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_string) (v3 : E .t_string) (v4 : E (.reply .t_int)) (v5 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_to_int32_1 v2) v4)) (d1 : Open cfg need (.spec v0 v1 (F.spec_string_get_own_prop_5_2 v3 v4) v5)) :
    Open cfg need (.spec v0 v1 (F.spec_string_get_own_prop_4_2 v2 v3) v5) :=
  two (Applies.useFamily37 (Family37.red_spec_object_get_own_prop_string_4 v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_object_get_own_prop_string_5 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_string) (v4 : E .t_int) (v5 : E .t_int) (v6 : E (.reply .t_full_descriptor))
    (h0 : (v5 = (F.String_length_1 v3))) (d0 : Open cfg need (.spec v1 v2 (F.spec_string_get_own_prop_6_3 v3 v4 v5) v6)) :
    Open cfg need (.spec v0 v2 (F.spec_string_get_own_prop_5_2 v3 (F.ret_2 v1 v4)) v6) :=
  one (Applies.useFamily37 (Family37.red_spec_object_get_own_prop_string_5 v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_object_get_own_prop_string_6_outofbounds (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_string) (v3 : E .t_int) (v4 : E .t_int)
    (h0 : (holds (F.sym49 v4 v3))) (h1 : (Guard.stringWindow v2.val v3.val v4.val = true)) :
    Open cfg need (.spec v0 v1 (F.spec_string_get_own_prop_6_3 v2 v3 v4) (F.ret_2 v0 (F.full_descriptor_undef_0))) :=
  leaf (Applies.useFamily37 (Family37.red_spec_object_get_own_prop_string_6_outofbounds v0 v1 v2 v3 v4 h0 h1))
theorem red_spec_object_get_own_prop_string_6_inbounds (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_string) (v3 : E .t_int) (v4 : E .t_int)
    (h0 : (holds (F.sym50 v4 v3))) (h1 : (Guard.stringWindow v2.val v3.val v4.val = true)) :
    Open cfg need (.spec v0 v1 (F.spec_string_get_own_prop_6_3 v2 v3 v4) (F.ret_2 v0 (F.full_descriptor_some_1 (F.attributes_data_intro_4 (F.string_sub_3 v2 v3 (F.sym45)) (F.false_0) (F.true_0) (F.false_0))))) :=
  leaf (Applies.useFamily37 (Family37.red_spec_object_get_own_prop_string_6_inbounds v0 v1 v2 v3 v4 h0 h1))
theorem red_spec_ref_get_value_value (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value)
     :
    Open cfg need (.spec v0 v1 (F.spec_get_value_1 v2) (F.ret_2 v0 v2)) :=
  leaf (Applies.useFamily37 (Family37.red_spec_ref_get_value_value v0 v1 v2))
theorem red_spec_ref_get_value_ref_a (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_ref) (v3 : E (.reply .t_value))
    (h0 : (holds (F.ref_is_unresolvable_1 v2))) (d0 : Open cfg need (.spec v0 v1 (F.spec_error_spec_1 (F.native_error_ref_0)) v3)) :
    Open cfg need (.spec v0 v1 (F.spec_get_value_1 v2) v3) :=
  one (Applies.useFamily37 (Family37.red_spec_ref_get_value_ref_a v0 v1 v2 v3 h0)) d0
theorem red_spec_ref_get_value_ref_b_has_primitive_base (v0 : E .t_value) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_ref) (v4 : E .t_out) (v5 : E (.reply .t_value))
    (h0 : (holds (F.ref_is_property_1 v3))) (h1 : ((F.ref_base_1 v3) = (F.ref_base_type_value_1 v0))) (h2 : (holds (F.ref_has_primitive_base_1 v3))) (d0 : Open cfg need (.expr v1 v2 (F.spec_prim_value_get_2 v0 (F.ref_name_1 v3)) v4)) (d1 : Open cfg need (.spec v1 v2 (F.spec_get_value_ref_b_1_1 v4) v5)) :
    Open cfg need (.spec v1 v2 (F.spec_get_value_1 v3) v5) :=
  two (Applies.useFamily37 (Family37.red_spec_ref_get_value_ref_b_has_primitive_base v0 v1 v2 v3 v4 v5 h0 h1 h2)) d0 d1
theorem red_spec_ref_get_value_ref_b_has_not_primitive_base (v0 : E .t_object_loc) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_ref) (v4 : E .t_out) (v5 : E (.reply .t_value))
    (h0 : (holds (F.ref_is_property_1 v3))) (h1 : ((F.ref_base_1 v3) = (F.ref_base_type_value_1 v0))) (h2 : (¬ (holds (F.ref_has_primitive_base_1 v3)))) (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_2 v0 (F.ref_name_1 v3)) v4)) (d1 : Open cfg need (.spec v1 v2 (F.spec_get_value_ref_b_1_1 v4) v5)) :
    Open cfg need (.spec v1 v2 (F.spec_get_value_1 v3) v5) :=
  two (Applies.useFamily37 (Family37.red_spec_ref_get_value_ref_b_has_not_primitive_base v0 v1 v2 v3 v4 v5 h0 h1 h2)) d0 d1
theorem red_spec_ref_get_value_ref_b_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value)
     :
    Open cfg need (.spec v0 v2 (F.spec_get_value_ref_b_1_1 (F.out_ter_2 v1 v3)) (F.ret_2 v1 v3)) :=
  leaf (Applies.useFamily37 (Family37.red_spec_ref_get_value_ref_b_1 v0 v1 v2 v3))
theorem red_spec_ref_get_value_ref_c (v0 : E .t_env_loc) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_ref) (v4 : E .t_out) (v5 : E (.reply .t_value))
    (h0 : ((F.ref_base_1 v3) = (F.ref_base_type_env_loc_1 v0))) (d0 : Open cfg need (.expr v1 v2 (F.spec_env_record_get_binding_value_3 v0 (F.ref_name_1 v3) (F.ref_strict_1 v3)) v4)) (d1 : Open cfg need (.spec v1 v2 (F.spec_get_value_ref_c_1_1 v4) v5)) :
    Open cfg need (.spec v1 v2 (F.spec_get_value_1 v3) v5) :=
  two (Applies.useFamily37 (Family37.red_spec_ref_get_value_ref_c v0 v1 v2 v3 v4 v5 h0)) d0 d1
theorem red_spec_ref_get_value_ref_c_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value)
     :
    Open cfg need (.spec v0 v2 (F.spec_get_value_ref_c_1_1 (F.out_ter_2 v1 v3)) (F.ret_2 v1 v3)) :=
  leaf (Applies.useFamily37 (Family37.red_spec_ref_get_value_ref_c_1 v0 v1 v2 v3))
theorem red_spec_expr_get_value (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_expr) (v3 : E .t_out) (v4 : E (.reply .t_value))
    (d0 : Open cfg need (.expr v0 v1 v2 v3)) (d1 : Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1_1 v3) v4)) :
    Open cfg need (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) :=
  two (Applies.useFamily37 (Family37.red_spec_expr_get_value v0 v1 v2 v3 v4)) d0 d1
theorem red_spec_expr_get_value_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_resvalue) (v4 : E (.reply .t_value))
    (d0 : Open cfg need (.spec v1 v2 (F.spec_get_value_1 v3) v4)) :
    Open cfg need (.spec v0 v2 (F.spec_expr_get_value_1_1 (F.out_ter_2 v1 v3)) v4) :=
  one (Applies.useFamily37 (Family37.red_spec_expr_get_value_1 v0 v1 v2 v3 v4)) d0
theorem red_spec_lexical_env_get_identifier_ref_nil (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_string) (v3 : E .t_bool) (v4 : E .t_ref)
    (h0 : (v4 = (F.ref_create_value_3 (F.undef_0) v2 v3))) :
    Open cfg need (.spec v0 v1 (F.spec_lexical_env_get_identifier_ref_3 (F.nil_0) v2 v3) (F.ret_2 v0 v4)) :=
  leaf (Applies.useFamily37 (Family37.red_spec_lexical_env_get_identifier_ref_nil v0 v1 v2 v3 v4 h0))
theorem red_spec_lexical_env_get_identifier_ref_cons (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_env_loc) (v3 : E (.seq .t_env_loc)) (v4 : E .t_string) (v5 : E .t_bool) (v6 : E (.reply .t_ref))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_lexical_env_get_identifier_ref_1_4 v2 v3 v4 v5) v6)) :
    Open cfg need (.spec v0 v1 (F.spec_lexical_env_get_identifier_ref_3 (F.sym47 v2 v3) v4 v5) v6) :=
  one (Applies.useFamily37 (Family37.red_spec_lexical_env_get_identifier_ref_cons v0 v1 v2 v3 v4 v5 v6)) d0
theorem red_spec_lexical_env_get_identifier_ref_cons_1 (v0 : E .t_out) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_env_loc) (v4 : E (.seq .t_env_loc)) (v5 : E .t_string) (v6 : E .t_bool) (v7 : E (.reply .t_ref))
    (d0 : Open cfg need (.expr v1 v2 (F.spec_env_record_has_binding_2 v3 v5) v0)) (d1 : Open cfg need (.spec v1 v2 (F.spec_lexical_env_get_identifier_ref_2_5 v3 v4 v5 v6 v0) v7)) :
    Open cfg need (.spec v1 v2 (F.spec_lexical_env_get_identifier_ref_1_4 v3 v4 v5 v6) v7) :=
  two (Applies.useFamily38 (Family38.red_spec_lexical_env_get_identifier_ref_cons_1 v0 v1 v2 v3 v4 v5 v6 v7)) d0 d1
theorem red_spec_lexical_env_get_identifier_ref_cons_2_true (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_env_loc) (v3 : E (.seq .t_env_loc)) (v4 : E .t_string) (v5 : E .t_bool) (v6 : E .t_state) (v7 : E .t_ref)
    (h0 : (v7 = (F.ref_create_env_loc_3 v2 v4 v5))) :
    Open cfg need (.spec v0 v1 (F.spec_lexical_env_get_identifier_ref_2_5 v2 v3 v4 v5 (F.out_ter_2 v6 (F.true_0))) (F.ret_2 v6 v7)) :=
  leaf (Applies.useFamily38 (Family38.red_spec_lexical_env_get_identifier_ref_cons_2_true v0 v1 v2 v3 v4 v5 v6 v7 h0))
theorem red_spec_lexical_env_get_identifier_ref_cons_2_false (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_env_loc) (v3 : E (.seq .t_env_loc)) (v4 : E .t_string) (v5 : E .t_bool) (v6 : E .t_state) (v7 : E (.reply .t_ref))
    (d0 : Open cfg need (.spec v6 v1 (F.spec_lexical_env_get_identifier_ref_3 v3 v4 v5) v7)) :
    Open cfg need (.spec v0 v1 (F.spec_lexical_env_get_identifier_ref_2_5 v2 v3 v4 v5 (F.out_ter_2 v6 (F.false_0))) v7) :=
  one (Applies.useFamily38 (Family38.red_spec_lexical_env_get_identifier_ref_cons_2_false v0 v1 v2 v3 v4 v5 v6 v7)) d0
theorem red_spec_error_spec (α : Ty) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_native_error) (v4 : E .t_out) (v5 : E (.reply α))
    (d0 : Open cfg need (.expr v1 v2 (F.spec_error_1 v3) v4)) (d1 : Open cfg need (.spec v1 v2 (F.spec_error_spec_1_1 v4) v5)) :
    Open cfg need (.spec v1 v2 (F.spec_error_spec_1 v3) v5) :=
  two (Applies.useFamily38 (Family38.red_spec_error_spec α v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_object_get_prop (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_builtin_get_prop) (v5 : E (.reply .t_full_descriptor))
    (h0 : (holds (F.object_method_4 (F.object_get_prop__0) v0 v2 v4))) (d0 : Open cfg need (.spec v0 v1 (F.spec_object_get_prop_1_3 v4 v2 v3) v5)) :
    Open cfg need (.spec v0 v1 (F.spec_object_get_prop_2 v2 v3) v5) :=
  one (Applies.useFamily38 (Family38.red_spec_object_get_prop v0 v1 v2 v3 v4 v5 h0)) d0
theorem red_spec_object_get_prop_1_default (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E (.reply .t_full_descriptor)) (v5 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v4)) (d1 : Open cfg need (.spec v0 v1 (F.spec_object_get_prop_2_3 v2 v3 v4) v5)) :
    Open cfg need (.spec v0 v1 (F.spec_object_get_prop_1_3 (F.builtin_get_prop_default_0) v2 v3) v5) :=
  two (Applies.useFamily38 (Family38.red_spec_object_get_prop_1_default v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_object_get_prop_2_not_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_attributes)
     :
    Open cfg need (.spec v0 v2 (F.spec_object_get_prop_2_3 v3 v4 (F.ret_2 v1 (F.full_descriptor_some_1 v5))) (F.ret_2 v1 (F.full_descriptor_some_1 v5))) :=
  leaf (Applies.useFamily38 (Family38.red_spec_object_get_prop_2_not_undef v0 v1 v2 v3 v4 v5))
theorem red_spec_object_get_prop_2_undef (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_value) (v6 : E (.reply .t_full_descriptor))
    (h0 : (holds (F.object_proto_3 v1 v3 v5))) (d0 : Open cfg need (.spec v1 v2 (F.spec_object_get_prop_3_3 v3 v4 v5) v6)) :
    Open cfg need (.spec v0 v2 (F.spec_object_get_prop_2_3 v3 v4 (F.ret_2 v1 (F.full_descriptor_undef_0))) v6) :=
  one (Applies.useFamily38 (Family38.red_spec_object_get_prop_2_undef v0 v1 v2 v3 v4 v5 v6 h0)) d0
theorem red_spec_object_get_prop_3_null (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string)
     :
    Open cfg need (.spec v0 v1 (F.spec_object_get_prop_3_3 v2 v3 (F.null_0)) (F.dret_2 v0 (F.full_descriptor_undef_0))) :=
  leaf (Applies.useFamily38 (Family38.red_spec_object_get_prop_3_null v0 v1 v2 v3))
theorem red_spec_object_get_prop_3_not_null (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_object_loc) (v5 : E (.reply .t_full_descriptor))
    (d0 : Open cfg need (.spec v0 v1 (F.spec_object_get_prop_2 v4 v3) v5)) :
    Open cfg need (.spec v0 v1 (F.spec_object_get_prop_3_3 v2 v3 v4) v5) :=
  one (Applies.useFamily38 (Family38.red_spec_object_get_prop_3_not_null v0 v1 v2 v3 v4 v5)) d0
theorem red_spec_function_apply_get_args_false (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_int)
    (h0 : (¬ (holds (F.sym48 v3 v4)))) :
    Open cfg need (.spec v0 v1 (F.spec_function_proto_apply_get_args_3 v2 v3 v4) (F.ret_2 v0 (F.nil_0 (a := .t_value)))) :=
  leaf (Applies.useFamily38 (Family38.red_spec_function_apply_get_args_false v0 v1 v2 v3 v4 h0))
theorem red_spec_function_apply_get_args_true (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_int) (v5 : E .t_out) (v6 : E (.reply (.seq .t_value)))
    (h0 : (holds (F.sym48 v3 v4))) (d0 : Open cfg need (.expr v0 v1 (F.spec_to_string_1 (F.JsNumber_of_int_1 v3)) v5)) (d1 : Open cfg need (.spec v0 v1 (F.spec_function_proto_apply_get_args_1_4 v2 v3 v4 v5) v6)) :
    Open cfg need (.spec v0 v1 (F.spec_function_proto_apply_get_args_3 v2 v3 v4) v6) :=
  two (Applies.useFamily38 (Family38.red_spec_function_apply_get_args_true v0 v1 v2 v3 v4 v5 v6 h0)) d0 d1
theorem red_spec_function_apply_get_args_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_int) (v6 : E .t_string) (v7 : E .t_out) (v8 : E (.reply (.seq .t_value)))
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_2 v3 v6) v7)) (d1 : Open cfg need (.spec v1 v2 (F.spec_function_proto_apply_get_args_2_4 v3 v4 v5 v7) v8)) :
    Open cfg need (.spec v0 v2 (F.spec_function_proto_apply_get_args_1_4 v3 v4 v5 (F.out_ter_2 v1 v6)) v8) :=
  two (Applies.useFamily38 (Family38.red_spec_function_apply_get_args_1 v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_spec_function_apply_get_args_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_int) (v6 : E .t_value) (v7 : E (.reply (.seq .t_value))) (v8 : E (.reply (.seq .t_value)))
    (d0 : Open cfg need (.spec v1 v2 (F.spec_function_proto_apply_get_args_3 v3 (F.sym40 v4 (F.sym45)) v5) v7)) (d1 : Open cfg need (.spec v1 v2 (F.spec_function_proto_apply_get_args_3_2 v6 v7) v8)) :
    Open cfg need (.spec v0 v2 (F.spec_function_proto_apply_get_args_2_4 v3 v4 v5 (F.out_ter_2 v1 v6)) v8) :=
  two (Applies.useFamily38 (Family38.red_spec_function_apply_get_args_2 v0 v1 v2 v3 v4 v5 v6 v7 v8)) d0 d1
theorem red_spec_function_apply_get_args_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_value) (v4 : E (.seq .t_value))
     :
    Open cfg need (.spec v0 v2 (F.spec_function_proto_apply_get_args_3_2 v3 (F.ret_2 v1 v4)) (F.ret_2 v1 (F.sym47 v3 v4))) :=
  leaf (Applies.useFamily38 (Family38.red_spec_function_apply_get_args_3 v0 v1 v2 v3 v4))
theorem red_spec_function_bind_length_true (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_value)) (v4 : E (.reply .t_int))
    (h0 : (holds (F.object_method_4 (F.object_class__0) v0 v2 (F.lit10)))) (d0 : Open cfg need (.spec v0 v1 (F.spec_function_proto_bind_length_1_2 v2 v3) v4)) :
    Open cfg need (.spec v0 v1 (F.spec_function_proto_bind_length_2 v2 v3) v4) :=
  one (Applies.useFamily38 (Family38.red_spec_function_bind_length_true v0 v1 v2 v3 v4 h0)) d0
theorem red_spec_function_bind_length_false (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_value)) (v4 : E .t_string)
    (h0 : (holds (F.object_method_4 (F.object_class__0) v0 v2 v4))) (h1 : (v4 ≠ (F.lit10))) :
    Open cfg need (.spec v0 v1 (F.spec_function_proto_bind_length_2 v2 v3) (F.ret_2 v0 (F.sym36 (F.sym44)))) :=
  leaf (Applies.useFamily38 (Family38.red_spec_function_bind_length_false v0 v1 v2 v3 v4 h0 h1))
theorem red_spec_function_bind_length_1 (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E (.seq .t_value)) (v4 : E .t_out) (v5 : E (.reply .t_int))
    (d0 : Open cfg need (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit27)) v4)) (d1 : Open cfg need (.spec v0 v1 (F.spec_function_proto_bind_length_2_2 v3 v4) v5)) :
    Open cfg need (.spec v0 v1 (F.spec_function_proto_bind_length_1_2 v2 v3) v5) :=
  two (Applies.useFamily38 (Family38.red_spec_function_bind_length_1 v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_function_bind_length_2 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E (.seq .t_value)) (v4 : E (.reply .t_int)) (v5 : E (.reply .t_int)) (v6 : E .t_number)
    (d0 : Open cfg need (.spec v1 v2 (F.spec_to_int32_1 v6) v5)) (d1 : Open cfg need (.spec v1 v2 (F.spec_function_proto_bind_length_3_2 v5 v3) v4)) :
    Open cfg need (.spec v0 v2 (F.spec_function_proto_bind_length_2_2 v3 (F.out_ter_2 v1 v6)) v4) :=
  two (Applies.useFamily38 (Family38.red_spec_function_bind_length_2 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_function_bind_length_3_zero (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_int) (v4 : E (.seq .t_value))
    (h0 : (holds (F.sym48 v3 (F.length_1 v4)))) :
    Open cfg need (.spec v0 v2 (F.spec_function_proto_bind_length_3_2 (F.ret_2 v1 v3) v4) (F.ret_2 v1 (F.sym36 (F.sym44)))) :=
  leaf (Applies.useFamily38 (Family38.red_spec_function_bind_length_3_zero v0 v1 v2 v3 v4 h0))
theorem red_spec_function_bind_length_3_L (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_int) (v4 : E (.seq .t_value))
    (h0 : (¬ (holds (F.sym48 v3 (F.length_1 v4))))) :
    Open cfg need (.spec v0 v2 (F.spec_function_proto_bind_length_3_2 (F.ret_2 v1 v3) v4) (F.ret_2 v1 (F.sym36 (F.sym43 v3 (F.length_1 v4))))) :=
  leaf (Applies.useFamily38 (Family38.red_spec_function_bind_length_3_L v0 v1 v2 v3 v4 h0))
theorem red_spec_call_array_proto_join_vtsfj (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_out) (v5 : E (.reply .t_string))
    (d0 : Open cfg need (.expr v0 v1 (F.spec_to_string_1 v3) v4)) (d1 : Open cfg need (.spec v0 v1 (F.spec_call_array_proto_join_vtsfj_1_2 v2 v4) v5)) :
    Open cfg need (.spec v0 v1 (F.spec_call_array_proto_join_vtsfj_2 v2 v3) v5) :=
  two (Applies.useFamily38 (Family38.red_spec_call_array_proto_join_vtsfj v0 v1 v2 v3 v4 v5)) d0 d1
theorem red_spec_call_array_proto_join_vtsfj_1 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_out) (v6 : E (.reply .t_string))
    (d0 : Open cfg need (.expr v1 v2 (F.spec_object_get_2 v3 v4) v5)) (d1 : Open cfg need (.spec v1 v2 (F.spec_call_array_proto_join_vtsfj_2_2 v3 v5) v6)) :
    Open cfg need (.spec v0 v2 (F.spec_call_array_proto_join_vtsfj_1_2 v3 (F.out_ter_2 v1 v4)) v6) :=
  two (Applies.useFamily38 (Family38.red_spec_call_array_proto_join_vtsfj_1 v0 v1 v2 v3 v4 v5 v6)) d0 d1
theorem red_spec_call_array_proto_join_vtsfj_2_undef_null (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value)
    (h0 : ((v4 = (F.undef_0)) ∨ (v4 = (F.null_0)))) :
    Open cfg need (.spec v0 v2 (F.spec_call_array_proto_join_vtsfj_2_2 v3 (F.out_ter_2 v1 v4)) (F.ret_2 v1 (F.lit1))) :=
  leaf (Applies.useFamily38 (Family38.red_spec_call_array_proto_join_vtsfj_2_undef_null v0 v1 v2 v3 v4 h0))
theorem red_spec_call_array_proto_join_vtsfj_2_other (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_out) (v6 : E (.reply .t_string))
    (h0 : (¬ ((v4 = (F.undef_0)) ∨ (v4 = (F.null_0))))) (d0 : Open cfg need (.expr v1 v2 (F.spec_to_string_1 v4) v5)) (d1 : Open cfg need (.spec v1 v2 (F.spec_call_array_proto_join_vtsfj_3_1 v5) v6)) :
    Open cfg need (.spec v0 v2 (F.spec_call_array_proto_join_vtsfj_2_2 v3 (F.out_ter_2 v1 v4)) v6) :=
  two (Applies.useFamily39 (Family39.red_spec_call_array_proto_join_vtsfj_2_other v0 v1 v2 v3 v4 v5 v6 h0)) d0 d1
theorem red_spec_call_array_proto_join_vtsfj_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_string)
     :
    Open cfg need (.spec v0 v2 (F.spec_call_array_proto_join_vtsfj_3_1 (F.out_ter_2 v1 v4)) (F.ret_2 v1 v4)) :=
  leaf (Applies.useFamily39 (Family39.red_spec_call_array_proto_join_vtsfj_3 v0 v1 v2 v3 v4))
end JsProof.JSCert.Typed.Execution.Open
