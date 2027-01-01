import JBase
namespace JsProof.JSCert
set_option maxHeartbeats 0
set_option maxRecDepth 5000
inductive Family00 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_javascript_intro (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "prog") (v3 : B m "prog") (v4 : B m "out") (v5 : B m "out") :
      (v0.val = (m.op "state_initial" [])) →
      (v3.val = (m.op "add_infos_prog" [(m.op "strictness_false" []), v2.val])) →
      (v1.val = (m.op "execution_ctx_initial" [(m.op "prog_intro_strictness" [v3.val])])) →
      Family00 m (.javascript v2.val v4.val) [(.expr v0.val v1.val (m.op "spec_binding_inst" [(m.op "codetype_global" []), (m.op "None" []), v3.val, (m.op "nil" [])]) v5.val), (.prog v0.val v1.val (m.op "javascript_1" [v5.val, v3.val]) v4.val)]
  | red_prog_abort (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "ext_prog") (v3 : B m "out") :
      ((m.op "out_of_ext_prog" [v2.val]) = (m.op "Some" [v3.val])) →
      (m.holds (m.op "abort" [v3.val])) →
      (¬ (m.holds (m.op "abort_intercepted_prog" [v2.val]))) →
      Family00 m (.prog v0.val v1.val v2.val v3.val) []
  | red_javascript_intro_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "prog") (v4 : B m "out") :
      Family00 m (.prog v0.val v2.val (m.op "javascript_1" [(m.op "out_void" [v1.val]), v3.val]) v4.val) [(.prog v1.val v2.val v3.val v4.val)]
  | red_prog_nil (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "strictness_flag") :
      Family00 m (.prog v0.val v1.val (m.op "prog_intro" [v2.val, (m.op "nil" [])]) (m.op "out_ter" [v0.val, (m.op "resvalue_empty" [])])) []
  | red_prog_cons (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "strictness_flag") (v3 : B m "element") (v4 : B m "list element") (v5 : B m "out") (v6 : B m "out") :
      Family00 m (.prog v0.val v1.val (m.op "prog_intro" [v2.val, (m.op "&" [v4.val, v3.val])]) v6.val) [(.prog v0.val v1.val (m.op "prog_intro" [v2.val, v4.val]) v5.val), (.prog v0.val v1.val (m.op "prog_1" [v5.val, v3.val]) v6.val)]
  | red_prog_1_funcdecl (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") (v4 : B m "string") (v5 : B m "list string") (v6 : B m "funcbody") :
      Family00 m (.prog v0.val v2.val (m.op "prog_1" [(m.op "out_ter" [v1.val, v3.val]), (m.op "element_func_decl" [v4.val, v5.val, v6.val])]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_prog_1_stat (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "stat") (v4 : B m "resvalue") (v5 : B m "out") (v6 : B m "out") :
      Family00 m (.prog v0.val v2.val (m.op "prog_1" [(m.op "out_ter" [v1.val, v4.val]), (m.op "element_stat" [v3.val])]) v6.val) [(.stat v1.val v2.val v3.val v5.val), (.prog v1.val v2.val (m.op "prog_2" [v4.val, v5.val]) v6.val)]
  | red_prog_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "res") (v4 : B m "res") (v5 : B m "resvalue") :
      (v4.val = (m.op "res_overwrite_value_if_empty" [v5.val, v3.val])) →
      Family00 m (.prog v0.val v2.val (m.op "prog_2" [v5.val, (m.op "out_ter" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, v4.val])) []
  | red_stat_abort (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "ext_stat") (v3 : B m "out") :
      ((m.op "out_of_ext_stat" [v2.val]) = (m.op "Some" [v3.val])) →
      (m.holds (m.op "abort" [v3.val])) →
      (¬ (m.holds (m.op "abort_intercepted_stat" [v2.val]))) →
      Family00 m (.stat v0.val v1.val v2.val v3.val) []
  | red_stat_block_nil (v0 : B m "state") (v1 : B m "execution_ctx") :
      Family00 m (.stat v0.val v1.val (m.op "stat_block" [(m.op "nil" [])]) (m.op "out_ter" [v0.val, (m.op "resvalue_empty" [])])) []
  | red_stat_block_cons (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "stat") (v3 : B m "list stat") (v4 : B m "out") (v5 : B m "out") :
      Family00 m (.stat v0.val v1.val (m.op "stat_block" [(m.op "++" [v3.val, (m.op "::" [v2.val, (m.op "nil" [])])])]) v5.val) [(.stat v0.val v1.val (m.op "stat_block" [v3.val]) v4.val), (.stat v0.val v1.val (m.op "stat_block_1" [v4.val, v2.val]) v5.val)]
  | red_stat_block_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "stat") (v4 : B m "resvalue") (v5 : B m "out") (v6 : B m "out") :
      Family00 m (.stat v0.val v2.val (m.op "stat_block_1" [(m.op "out_ter" [v1.val, v4.val]), v3.val]) v5.val) [(.stat v1.val v2.val v3.val v6.val), (.stat v1.val v2.val (m.op "stat_block_2" [v4.val, v6.val]) v5.val)]
  | red_stat_block_2_throw (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "res") (v4 : B m "resvalue") :
      ((m.op "res_type" [v3.val]) = (m.op "restype_throw" [])) →
      Family00 m (.stat v0.val v2.val (m.op "stat_block_2" [v4.val, (m.op "out_ter" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_stat_block_2_not_throw (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "res") (v4 : B m "res") (v5 : B m "resvalue") :
      ((m.op "res_type" [v3.val]) ≠ (m.op "restype_throw" [])) →
      (v4.val = (m.op "res_overwrite_value_if_empty" [v5.val, v3.val])) →
      Family00 m (.stat v0.val v2.val (m.op "stat_block_2" [v5.val, (m.op "out_ter" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, v4.val])) []
  | red_stat_var_decl_nil (v0 : B m "state") (v1 : B m "execution_ctx") :
      Family00 m (.stat v0.val v1.val (m.op "stat_var_decl" [(m.op "nil" [])]) (m.op "out_ter" [v0.val, (m.op "res_empty" [])])) []
  | red_stat_var_decl_cons (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "out") (v3 : B m "out") (v4 : B m "(string * option expr)") (v5 : B m "list (string * option expr)") :
      Family00 m (.stat v0.val v1.val (m.op "stat_var_decl" [(m.op "::" [v4.val, v5.val])]) v2.val) [(.stat v0.val v1.val (m.op "stat_var_decl_item" [v4.val]) v3.val), (.stat v0.val v1.val (m.op "stat_var_decl_1" [v3.val, v5.val]) v2.val)]
  | red_stat_var_decl_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "list (string * option expr)") (v4 : B m "out") (v5 : B m "resvalue") :
      Family00 m (.stat v1.val v2.val (m.op "stat_var_decl_1" [(m.op "out_ter" [v0.val, v5.val]), v3.val]) v4.val) [(.stat v0.val v2.val (m.op "stat_var_decl" [v3.val]) v4.val)]
  | red_stat_var_decl_item_none (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "prop_name") :
      Family00 m (.stat v0.val v1.val (m.op "stat_var_decl_item" [(m.op "," [v2.val, (m.op "None" [])])]) (m.op "out_ter" [v0.val, v2.val])) []
  | red_stat_var_decl_item_some (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "prop_name") (v3 : B m "expr") (v4 : B m "specret ref") (v5 : B m "out") :
      Family00 m (.stat v0.val v1.val (m.op "stat_var_decl_item" [(m.op "," [v2.val, (m.op "Some" [v3.val])])]) v5.val) [(.spec v0.val v1.val (m.op "spec_identifier_resolution" [v1.val, v2.val]) v4.val), (.stat v0.val v1.val (m.op "stat_var_decl_item_1" [v2.val, v4.val, v3.val]) v5.val)]
  | red_stat_var_decl_item_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "prop_name") (v4 : B m "expr") (v5 : B m "ref") (v6 : B m "specret value") (v7 : B m "out") :
      Family00 m (.stat v1.val v2.val (m.op "stat_var_decl_item_1" [v3.val, (m.op "ret" [v0.val, v5.val]), v4.val]) v7.val) [(.spec v0.val v2.val (m.op "spec_expr_get_value" [v4.val]) v6.val), (.stat v0.val v2.val (m.op "stat_var_decl_item_2" [v3.val, v5.val, v6.val]) v7.val)]
  | red_stat_var_decl_item_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "ref") (v4 : B m "value") (v5 : B m "out") (v6 : B m "out") (v7 : B m "prop_name") :
      Family00 m (.stat v1.val v2.val (m.op "stat_var_decl_item_2" [v7.val, v3.val, (m.op "ret" [v0.val, v4.val])]) v5.val) [(.expr v0.val v2.val (m.op "spec_put_value" [v3.val, v4.val]) v6.val), (.stat v0.val v2.val (m.op "stat_var_decl_item_3" [v7.val, v6.val]) v5.val)]
  | red_stat_var_decl_item_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "prop_name") :
      Family00 m (.stat v1.val v2.val (m.op "stat_var_decl_item_3" [v3.val, (m.op "out_void" [v0.val])]) (m.op "out_ter" [v0.val, v3.val])) []
  | red_stat_expr (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "expr") (v3 : B m "out") (v4 : B m "specret value") :
      Family00 m (.stat v0.val v1.val (m.op "stat_expr" [v2.val]) v3.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value" [v2.val]) v4.val), (.stat v0.val v1.val (m.op "stat_expr_1" [v4.val]) v3.val)]
  | red_stat_expr_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") :
      Family00 m (.stat v0.val v2.val (m.op "stat_expr_1" [(m.op "ret" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, v3.val])) []
inductive Family01 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_stat_if (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "expr") (v3 : B m "stat") (v4 : B m "option stat") (v5 : B m "specret value") (v6 : B m "out") :
      Family01 m (.stat v0.val v1.val (m.op "stat_if" [v2.val, v3.val, v4.val]) v6.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value_conv" [(m.op "spec_to_boolean" []), v2.val]) v5.val), (.stat v0.val v1.val (m.op "stat_if_1" [v5.val, v3.val, v4.val]) v6.val)]
  | red_stat_if_1_true (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "stat") (v4 : B m "option stat") (v5 : B m "out") :
      Family01 m (.stat v0.val v2.val (m.op "stat_if_1" [(m.op "vret" [v1.val, (m.op "true" [])]), v3.val, v4.val]) v5.val) [(.stat v1.val v2.val v3.val v5.val)]
  | red_stat_if_1_false (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "stat") (v4 : B m "stat") (v5 : B m "out") :
      Family01 m (.stat v0.val v2.val (m.op "stat_if_1" [(m.op "vret" [v1.val, (m.op "false" [])]), v3.val, (m.op "Some" [v4.val])]) v5.val) [(.stat v1.val v2.val v4.val v5.val)]
  | red_stat_if_1_false_implicit (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "stat") :
      Family01 m (.stat v0.val v2.val (m.op "stat_if_1" [(m.op "vret" [v1.val, (m.op "false" [])]), v3.val, (m.op "None" [])]) (m.op "out_ter" [v1.val, (m.op "resvalue_empty" [])])) []
  | red_stat_do_while (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "stat") (v4 : B m "expr") (v5 : B m "out") :
      Family01 m (.stat v0.val v1.val (m.op "stat_do_while" [v2.val, v3.val, v4.val]) v5.val) [(.stat v0.val v1.val (m.op "stat_do_while_1" [v2.val, v3.val, v4.val, (m.op "resvalue_empty" [])]) v5.val)]
  | red_stat_do_while_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "stat") (v4 : B m "expr") (v5 : B m "resvalue") (v6 : B m "out") (v7 : B m "out") :
      Family01 m (.stat v0.val v1.val (m.op "stat_do_while_1" [v2.val, v3.val, v4.val, v5.val]) v7.val) [(.stat v0.val v1.val v3.val v6.val), (.stat v0.val v1.val (m.op "stat_do_while_2" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_stat_do_while_2 (v0 : B m "resvalue") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "label_set") (v5 : B m "stat") (v6 : B m "expr") (v7 : B m "resvalue") (v8 : B m "res") (v9 : B m "out") :
      (v0.val = (choose ((m.op "res_value" [v8.val]) = (m.op "resvalue_empty" [])) v7.val (m.op "res_value" [v8.val]))) →
      Family01 m (.stat v1.val v3.val (m.op "stat_do_while_2" [v4.val, v5.val, v6.val, v7.val, (m.op "out_ter" [v2.val, v8.val])]) v9.val) [(.stat v2.val v3.val (m.op "stat_do_while_3" [v4.val, v5.val, v6.val, v0.val, v8.val]) v9.val)]
  | red_stat_do_while_3_continue (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "stat") (v4 : B m "expr") (v5 : B m "resvalue") (v6 : B m "res") (v7 : B m "out") :
      (((m.op "res_type" [v6.val]) = (m.op "restype_continue" [])) ∧ (m.holds (m.op "res_label_in" [v6.val, v2.val]))) →
      Family01 m (.stat v0.val v1.val (m.op "stat_do_while_3" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.stat v0.val v1.val (m.op "stat_do_while_6" [v2.val, v3.val, v4.val, v5.val]) v7.val)]
  | red_stat_do_while_3_not_continue (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "stat") (v4 : B m "expr") (v5 : B m "resvalue") (v6 : B m "res") (v7 : B m "out") :
      (¬ (((m.op "res_type" [v6.val]) = (m.op "restype_continue" [])) ∧ (m.holds (m.op "res_label_in" [v6.val, v2.val])))) →
      Family01 m (.stat v0.val v1.val (m.op "stat_do_while_3" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.stat v0.val v1.val (m.op "stat_do_while_4" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_stat_do_while_4_break (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "stat") (v4 : B m "expr") (v5 : B m "resvalue") (v6 : B m "res") :
      (((m.op "res_type" [v6.val]) = (m.op "restype_break" [])) ∧ (m.holds (m.op "res_label_in" [v6.val, v2.val]))) →
      Family01 m (.stat v0.val v1.val (m.op "stat_do_while_4" [v2.val, v3.val, v4.val, v5.val, v6.val]) (m.op "out_ter" [v0.val, v5.val])) []
  | red_stat_do_while_4_not_break (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "stat") (v4 : B m "expr") (v5 : B m "resvalue") (v6 : B m "res") (v7 : B m "out") :
      (¬ (((m.op "res_type" [v6.val]) = (m.op "restype_break" [])) ∧ (m.holds (m.op "res_label_in" [v6.val, v2.val])))) →
      Family01 m (.stat v0.val v1.val (m.op "stat_do_while_4" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.stat v0.val v1.val (m.op "stat_do_while_5" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_stat_do_while_5_abort (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "stat") (v4 : B m "expr") (v5 : B m "resvalue") (v6 : B m "res") :
      ((m.op "res_type" [v6.val]) ≠ (m.op "restype_normal" [])) →
      Family01 m (.stat v0.val v1.val (m.op "stat_do_while_5" [v2.val, v3.val, v4.val, v5.val, v6.val]) (m.op "out_ter" [v0.val, v6.val])) []
  | red_stat_do_while_5_normal (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "stat") (v4 : B m "expr") (v5 : B m "resvalue") (v6 : B m "res") (v7 : B m "out") :
      ((m.op "res_type" [v6.val]) = (m.op "restype_normal" [])) →
      Family01 m (.stat v0.val v1.val (m.op "stat_do_while_5" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.stat v0.val v1.val (m.op "stat_do_while_6" [v2.val, v3.val, v4.val, v5.val]) v7.val)]
  | red_stat_do_while_6 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "stat") (v4 : B m "expr") (v5 : B m "resvalue") (v6 : B m "specret value") (v7 : B m "out") :
      Family01 m (.stat v0.val v1.val (m.op "stat_do_while_6" [v2.val, v3.val, v4.val, v5.val]) v7.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value_conv" [(m.op "spec_to_boolean" []), v4.val]) v6.val), (.stat v0.val v1.val (m.op "stat_do_while_7" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_stat_do_while_7_false (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "label_set") (v4 : B m "stat") (v5 : B m "expr") (v6 : B m "resvalue") :
      Family01 m (.stat v0.val v2.val (m.op "stat_do_while_7" [v3.val, v4.val, v5.val, v6.val, (m.op "vret" [v1.val, (m.op "false" [])])]) (m.op "out_ter" [v1.val, v6.val])) []
  | red_stat_do_while_7_true (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "label_set") (v4 : B m "stat") (v5 : B m "expr") (v6 : B m "resvalue") (v7 : B m "out") :
      Family01 m (.stat v0.val v2.val (m.op "stat_do_while_7" [v3.val, v4.val, v5.val, v6.val, (m.op "vret" [v1.val, (m.op "true" [])])]) v7.val) [(.stat v1.val v2.val (m.op "stat_do_while_1" [v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_stat_while (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "expr") (v4 : B m "stat") (v5 : B m "out") :
      Family01 m (.stat v0.val v1.val (m.op "stat_while" [v2.val, v3.val, v4.val]) v5.val) [(.stat v0.val v1.val (m.op "stat_while_1" [v2.val, v3.val, v4.val, (m.op "resvalue_empty" [])]) v5.val)]
  | red_stat_while_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "expr") (v4 : B m "stat") (v5 : B m "resvalue") (v6 : B m "specret value") (v7 : B m "out") :
      Family01 m (.stat v0.val v1.val (m.op "stat_while_1" [v2.val, v3.val, v4.val, v5.val]) v7.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value_conv" [(m.op "spec_to_boolean" []), v3.val]) v6.val), (.stat v0.val v1.val (m.op "stat_while_2" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_stat_while_2_false (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "label_set") (v4 : B m "expr") (v5 : B m "stat") (v6 : B m "resvalue") :
      Family01 m (.stat v0.val v2.val (m.op "stat_while_2" [v3.val, v4.val, v5.val, v6.val, (m.op "vret" [v1.val, (m.op "false" [])])]) (m.op "out_ter" [v1.val, v6.val])) []
  | red_stat_while_2_true (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "label_set") (v4 : B m "expr") (v5 : B m "stat") (v6 : B m "resvalue") (v7 : B m "out") (v8 : B m "out") :
      Family01 m (.stat v0.val v2.val (m.op "stat_while_2" [v3.val, v4.val, v5.val, v6.val, (m.op "vret" [v1.val, (m.op "true" [])])]) v8.val) [(.stat v1.val v2.val v5.val v7.val), (.stat v1.val v2.val (m.op "stat_while_3" [v3.val, v4.val, v5.val, v6.val, v7.val]) v8.val)]
  | red_stat_while_3 (v0 : B m "resvalue") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "label_set") (v5 : B m "expr") (v6 : B m "stat") (v7 : B m "resvalue") (v8 : B m "res") (v9 : B m "out") :
      (v7.val = (choose ((m.op "res_value" [v8.val]) ≠ (m.op "resvalue_empty" [])) (m.op "res_value" [v8.val]) v0.val)) →
      Family01 m (.stat v1.val v3.val (m.op "stat_while_3" [v4.val, v5.val, v6.val, v0.val, (m.op "out_ter" [v2.val, v8.val])]) v9.val) [(.stat v2.val v3.val (m.op "stat_while_4" [v4.val, v5.val, v6.val, v7.val, v8.val]) v9.val)]
  | red_stat_while_4_continue (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "expr") (v4 : B m "stat") (v5 : B m "resvalue") (v6 : B m "res") (v7 : B m "out") :
      (((m.op "res_type" [v6.val]) = (m.op "restype_continue" [])) ∧ (m.holds (m.op "res_label_in" [v6.val, v2.val]))) →
      Family01 m (.stat v0.val v1.val (m.op "stat_while_4" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.stat v0.val v1.val (m.op "stat_while_1" [v2.val, v3.val, v4.val, v5.val]) v7.val)]
  | red_stat_while_4_not_continue (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "expr") (v4 : B m "stat") (v5 : B m "resvalue") (v6 : B m "res") (v7 : B m "out") :
      (¬ (((m.op "res_type" [v6.val]) = (m.op "restype_continue" [])) ∧ (m.holds (m.op "res_label_in" [v6.val, v2.val])))) →
      Family01 m (.stat v0.val v1.val (m.op "stat_while_4" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.stat v0.val v1.val (m.op "stat_while_5" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_stat_while_5_break (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "expr") (v4 : B m "stat") (v5 : B m "resvalue") (v6 : B m "res") :
      (((m.op "res_type" [v6.val]) = (m.op "restype_break" [])) ∧ (m.holds (m.op "res_label_in" [v6.val, v2.val]))) →
      Family01 m (.stat v0.val v1.val (m.op "stat_while_5" [v2.val, v3.val, v4.val, v5.val, v6.val]) (m.op "out_ter" [v0.val, v5.val])) []
inductive Family02 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_stat_while_5_not_break (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "expr") (v4 : B m "stat") (v5 : B m "resvalue") (v6 : B m "res") (v7 : B m "out") :
      (¬ (((m.op "res_type" [v6.val]) = (m.op "restype_break" [])) ∧ (m.holds (m.op "res_label_in" [v6.val, v2.val])))) →
      Family02 m (.stat v0.val v1.val (m.op "stat_while_5" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.stat v0.val v1.val (m.op "stat_while_6" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_stat_while_6_abort (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "expr") (v4 : B m "stat") (v5 : B m "resvalue") (v6 : B m "res") :
      ((m.op "res_type" [v6.val]) ≠ (m.op "restype_normal" [])) →
      Family02 m (.stat v0.val v1.val (m.op "stat_while_6" [v2.val, v3.val, v4.val, v5.val, v6.val]) (m.op "out_ter" [v0.val, v6.val])) []
  | red_stat_while_6_normal (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "expr") (v4 : B m "stat") (v5 : B m "resvalue") (v6 : B m "res") (v7 : B m "out") :
      ((m.op "res_type" [v6.val]) = (m.op "restype_normal" [])) →
      Family02 m (.stat v0.val v1.val (m.op "stat_while_6" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.stat v0.val v1.val (m.op "stat_while_1" [v2.val, v3.val, v4.val, v5.val]) v7.val)]
  | red_stat_for_none (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "option expr") (v4 : B m "option expr") (v5 : B m "stat") (v6 : B m "out") :
      Family02 m (.stat v0.val v1.val (m.op "stat_for" [v2.val, (m.op "None" []), v3.val, v4.val, v5.val]) v6.val) [(.stat v0.val v1.val (m.op "stat_for_2" [v2.val, (m.op "resvalue_empty" []), v3.val, v4.val, v5.val]) v6.val)]
  | red_stat_for_some (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "expr") (v4 : B m "option expr") (v5 : B m "option expr") (v6 : B m "stat") (v7 : B m "out") (v8 : B m "specret value") :
      Family02 m (.stat v0.val v1.val (m.op "stat_for" [v2.val, (m.op "Some" [v3.val]), v4.val, v5.val, v6.val]) v7.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value" [v3.val]) v8.val), (.stat v0.val v1.val (m.op "stat_for_1" [v2.val, v8.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_stat_for_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "label_set") (v4 : B m "value") (v5 : B m "option expr") (v6 : B m "option expr") (v7 : B m "stat") (v8 : B m "out") :
      Family02 m (.stat v0.val v2.val (m.op "stat_for_1" [v3.val, (m.op "ret" [v1.val, v4.val]), v5.val, v6.val, v7.val]) v8.val) [(.stat v1.val v2.val (m.op "stat_for_2" [v3.val, (m.op "resvalue_empty" []), v5.val, v6.val, v7.val]) v8.val)]
  | red_stat_for_2_none (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "resvalue") (v4 : B m "option expr") (v5 : B m "stat") (v6 : B m "out") :
      Family02 m (.stat v0.val v1.val (m.op "stat_for_2" [v2.val, v3.val, (m.op "None" []), v4.val, v5.val]) v6.val) [(.stat v0.val v1.val (m.op "stat_for_4" [v2.val, v3.val, (m.op "None" []), v4.val, v5.val]) v6.val)]
  | red_stat_for_2_some (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "resvalue") (v4 : B m "expr") (v5 : B m "option expr") (v6 : B m "stat") (v7 : B m "out") (v8 : B m "specret value") :
      Family02 m (.stat v0.val v1.val (m.op "stat_for_2" [v2.val, v3.val, (m.op "Some" [v4.val]), v5.val, v6.val]) v7.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value_conv" [(m.op "spec_to_boolean" []), v4.val]) v8.val), (.stat v0.val v1.val (m.op "stat_for_3" [v2.val, v3.val, v4.val, v8.val, v5.val, v6.val]) v7.val)]
  | red_stat_for_3_false (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "label_set") (v4 : B m "resvalue") (v5 : B m "expr") (v6 : B m "option expr") (v7 : B m "stat") :
      Family02 m (.stat v0.val v2.val (m.op "stat_for_3" [v3.val, v4.val, v5.val, (m.op "vret" [v1.val, (m.op "false" [])]), v6.val, v7.val]) (m.op "out_ter" [v1.val, v4.val])) []
  | red_stat_for_3_not_false (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "label_set") (v4 : B m "resvalue") (v5 : B m "expr") (v6 : B m "value") (v7 : B m "option expr") (v8 : B m "stat") (v9 : B m "out") :
      (v6.val ≠ (m.op "false" [])) →
      Family02 m (.stat v0.val v2.val (m.op "stat_for_3" [v3.val, v4.val, v5.val, (m.op "vret" [v1.val, v6.val]), v7.val, v8.val]) v9.val) [(.stat v1.val v2.val (m.op "stat_for_4" [v3.val, v4.val, (m.op "Some" [v5.val]), v7.val, v8.val]) v9.val)]
  | red_stat_for_4 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "resvalue") (v4 : B m "option expr") (v5 : B m "option expr") (v6 : B m "stat") (v7 : B m "out") (v8 : B m "out") :
      Family02 m (.stat v0.val v1.val (m.op "stat_for_4" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.stat v0.val v1.val v6.val v8.val), (.stat v0.val v1.val (m.op "stat_for_5" [v2.val, v3.val, v4.val, v8.val, v5.val, v6.val]) v7.val)]
  | red_stat_for_5 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "label_set") (v4 : B m "resvalue") (v5 : B m "resvalue") (v6 : B m "res") (v7 : B m "option expr") (v8 : B m "option expr") (v9 : B m "stat") (v10 : B m "out") :
      (v5.val = (choose ((m.op "res_value" [v6.val]) ≠ (m.op "resvalue_empty" [])) (m.op "res_value" [v6.val]) v4.val)) →
      Family02 m (.stat v0.val v2.val (m.op "stat_for_5" [v3.val, v4.val, v7.val, (m.op "out_ter" [v1.val, v6.val]), v8.val, v9.val]) v10.val) [(.stat v1.val v2.val (m.op "stat_for_6" [v3.val, v5.val, v7.val, v8.val, v9.val, v6.val]) v10.val)]
  | red_stat_for_6_break (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "resvalue") (v4 : B m "res") (v5 : B m "option expr") (v6 : B m "option expr") (v7 : B m "stat") :
      (((m.op "res_type" [v4.val]) = (m.op "restype_break" [])) ∧ (m.holds (m.op "res_label_in" [v4.val, v2.val]))) →
      Family02 m (.stat v0.val v1.val (m.op "stat_for_6" [v2.val, v3.val, v5.val, v6.val, v7.val, v4.val]) (m.op "out_ter" [v0.val, v3.val])) []
  | red_stat_for_6_not_break (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "resvalue") (v4 : B m "res") (v5 : B m "option expr") (v6 : B m "option expr") (v7 : B m "stat") (v8 : B m "out") :
      (((m.op "res_type" [v4.val]) ≠ (m.op "restype_break" [])) ∨ (¬ (m.holds (m.op "res_label_in" [v4.val, v2.val])))) →
      Family02 m (.stat v0.val v1.val (m.op "stat_for_6" [v2.val, v3.val, v5.val, v6.val, v7.val, v4.val]) v8.val) [(.stat v0.val v1.val (m.op "stat_for_7" [v2.val, v3.val, v5.val, v6.val, v7.val, v4.val]) v8.val)]
  | red_stat_for_7_abort (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "resvalue") (v4 : B m "res") (v5 : B m "option expr") (v6 : B m "option expr") (v7 : B m "stat") :
      ((m.op "res_type" [v4.val]) ≠ (m.op "restype_normal" [])) →
      (((m.op "res_type" [v4.val]) ≠ (m.op "restype_continue" [])) ∨ (¬ (m.holds (m.op "res_label_in" [v4.val, v2.val])))) →
      Family02 m (.stat v0.val v1.val (m.op "stat_for_7" [v2.val, v3.val, v5.val, v6.val, v7.val, v4.val]) (m.op "out_ter" [v0.val, v4.val])) []
  | red_stat_for_7_continue (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "resvalue") (v4 : B m "res") (v5 : B m "option expr") (v6 : B m "option expr") (v7 : B m "stat") (v8 : B m "out") :
      (((m.op "res_type" [v4.val]) = (m.op "restype_normal" [])) ∨ (((m.op "res_type" [v4.val]) = (m.op "restype_continue" [])) ∧ (m.holds (m.op "res_label_in" [v4.val, v2.val])))) →
      Family02 m (.stat v0.val v1.val (m.op "stat_for_7" [v2.val, v3.val, v5.val, v6.val, v7.val, v4.val]) v8.val) [(.stat v0.val v1.val (m.op "stat_for_8" [v2.val, v3.val, v5.val, v6.val, v7.val]) v8.val)]
  | red_stat_for_8_none (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "resvalue") (v4 : B m "option expr") (v5 : B m "stat") (v6 : B m "out") :
      Family02 m (.stat v0.val v1.val (m.op "stat_for_8" [v2.val, v3.val, v4.val, (m.op "None" []), v5.val]) v6.val) [(.stat v0.val v1.val (m.op "stat_for_2" [v2.val, v3.val, v4.val, (m.op "None" []), v5.val]) v6.val)]
  | red_stat_for_8_some (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "resvalue") (v4 : B m "option expr") (v5 : B m "expr") (v6 : B m "stat") (v7 : B m "out") (v8 : B m "specret value") :
      Family02 m (.stat v0.val v1.val (m.op "stat_for_8" [v2.val, v3.val, v4.val, (m.op "Some" [v5.val]), v6.val]) v7.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value" [v5.val]) v8.val), (.stat v0.val v1.val (m.op "stat_for_9" [v2.val, v3.val, v4.val, v5.val, v8.val, v6.val]) v7.val)]
  | red_stat_for_9 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "label_set") (v4 : B m "resvalue") (v5 : B m "value") (v6 : B m "option expr") (v7 : B m "expr") (v8 : B m "stat") (v9 : B m "out") :
      Family02 m (.stat v0.val v2.val (m.op "stat_for_9" [v3.val, v4.val, v6.val, v7.val, (m.op "vret" [v1.val, v5.val]), v8.val]) v9.val) [(.stat v1.val v2.val (m.op "stat_for_2" [v3.val, v4.val, v6.val, (m.op "Some" [v7.val]), v8.val]) v9.val)]
  | red_stat_for_var (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label_set") (v3 : B m "list (string * option expr)") (v4 : B m "option expr") (v5 : B m "option expr") (v6 : B m "stat") (v7 : B m "out") (v8 : B m "out") :
      Family02 m (.stat v0.val v1.val (m.op "stat_for_var" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.stat v0.val v1.val (m.op "stat_var_decl" [v3.val]) v8.val), (.stat v0.val v1.val (m.op "stat_for_var_1" [v8.val, v2.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_stat_for_var_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "res") (v4 : B m "label_set") (v5 : B m "option expr") (v6 : B m "option expr") (v7 : B m "stat") (v8 : B m "out") :
      Family02 m (.stat v0.val v2.val (m.op "stat_for_var_1" [(m.op "out_ter" [v1.val, v3.val]), v4.val, v5.val, v6.val, v7.val]) v8.val) [(.stat v1.val v2.val (m.op "stat_for_2" [v4.val, (m.op "resvalue_empty" []), v5.val, v6.val, v7.val]) v8.val)]
  | red_stat_continue (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label") :
      Family02 m (.stat v0.val v1.val (m.op "stat_continue" [v2.val]) (m.op "out_ter" [v0.val, (m.op "res_continue" [v2.val])])) []
  | red_stat_break (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "label") :
      Family02 m (.stat v0.val v1.val (m.op "stat_break" [v2.val]) (m.op "out_ter" [v0.val, (m.op "res_break" [v2.val])])) []
  | red_stat_return_none (v0 : B m "state") (v1 : B m "execution_ctx") :
      Family02 m (.stat v0.val v1.val (m.op "stat_return" [(m.op "None" [])]) (m.op "out_ter" [v0.val, (m.op "res_return" [(m.op "undef" [])])])) []
inductive Family03 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_stat_return_some (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "expr") (v3 : B m "out") (v4 : B m "specret value") :
      Family03 m (.stat v0.val v1.val (m.op "stat_return" [(m.op "Some" [v2.val])]) v3.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value" [v2.val]) v4.val), (.stat v0.val v1.val (m.op "stat_return_1" [v4.val]) v3.val)]
  | red_stat_return_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") :
      Family03 m (.stat v0.val v2.val (m.op "stat_return_1" [(m.op "ret" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, (m.op "res_return" [v3.val])])) []
  | red_stat_with (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "expr") (v3 : B m "stat") (v4 : B m "specret value") (v5 : B m "out") :
      Family03 m (.stat v0.val v1.val (m.op "stat_with" [v2.val, v3.val]) v5.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value_conv" [(m.op "spec_to_object" []), v2.val]) v4.val), (.stat v0.val v1.val (m.op "stat_with_1" [v3.val, v4.val]) v5.val)]
  | red_stat_with_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "stat") (v5 : B m "object_loc") (v6 : B m "out") (v7 : B m "lexical_env") (v8 : B m "lexical_env") (v9 : B m "execution_ctx") :
      (v7.val = (m.op "execution_ctx_lexical_env" [v3.val])) →
      ((m.op "," [v8.val, v2.val]) = (m.op "lexical_env_alloc_object" [v1.val, v7.val, v5.val, (m.op "provide_this_true" [])])) →
      (v9.val = (m.op "execution_ctx_with_lex" [v3.val, v8.val])) →
      Family03 m (.stat v0.val v3.val (m.op "stat_with_1" [v4.val, (m.op "vret" [v1.val, v5.val])]) v6.val) [(.stat v2.val v9.val v4.val v6.val)]
  | red_stat_switch (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "expr") (v3 : B m "out") (v4 : B m "switchbody") (v5 : B m "label_set") (v6 : B m "specret value") :
      Family03 m (.stat v0.val v1.val (m.op "stat_switch" [v5.val, v2.val, v4.val]) v3.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value" [v2.val]) v6.val), (.stat v0.val v1.val (m.op "stat_switch_1" [v6.val, v5.val, v4.val]) v3.val)]
  | red_stat_switch_1_nodefault (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "out") (v5 : B m "out") (v6 : B m "list switchclause") (v7 : B m "label_set") :
      Family03 m (.stat v1.val v2.val (m.op "stat_switch_1" [(m.op "ret" [v0.val, v3.val]), v7.val, (m.op "switchbody_nodefault" [v6.val])]) v4.val) [(.stat v0.val v2.val (m.op "stat_switch_nodefault_1" [v3.val, (m.op "resvalue_empty" []), v6.val]) v5.val), (.stat v0.val v2.val (m.op "stat_switch_2" [v5.val, v7.val]) v4.val)]
  | red_stat_switch_1_default (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "out") (v4 : B m "out") (v5 : B m "value") (v6 : B m "list switchclause") (v7 : B m "list switchclause") (v8 : B m "list stat") (v9 : B m "label_set") :
      Family03 m (.stat v1.val v2.val (m.op "stat_switch_1" [(m.op "ret" [v0.val, v5.val]), v9.val, (m.op "switchbody_withdefault" [v6.val, v8.val, v7.val])]) v3.val) [(.stat v0.val v2.val (m.op "stat_switch_default_A_1" [(m.op "false" []), v5.val, (m.op "resvalue_empty" []), v6.val, v8.val, v7.val]) v4.val), (.stat v0.val v2.val (m.op "stat_switch_2" [v4.val, v9.val]) v3.val)]
  | red_stat_switch_2_break (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "res") (v4 : B m "resvalue") (v5 : B m "label") (v6 : B m "label_set") :
      (v3.val = (m.op "res_intro" [(m.op "restype_break" []), v4.val, v5.val])) →
      (m.holds (m.op "res_label_in" [v3.val, v6.val])) →
      Family03 m (.stat v1.val v2.val (m.op "stat_switch_2" [(m.op "out_ter" [v0.val, v3.val]), v6.val]) (m.op "out_ter" [v0.val, (m.op "res_normal" [v4.val])])) []
  | red_stat_switch_2_normal (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") (v4 : B m "label_set") :
      Family03 m (.stat v0.val v2.val (m.op "stat_switch_2" [(m.op "out_ter" [v1.val, v3.val]), v4.val]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_stat_switch_nodefault_1_nil (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "resvalue") (v4 : B m "out") :
      Family03 m (.stat v0.val v1.val (m.op "stat_switch_nodefault_1" [v2.val, v3.val, (m.op "nil" [])]) v4.val) [(.stat v0.val v1.val (m.op "stat_switch_nodefault_5" [v3.val, (m.op "nil" [])]) v4.val)]
  | red_stat_switch_nodefault_1_cons (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "expr") (v3 : B m "value") (v4 : B m "resvalue") (v5 : B m "list stat") (v6 : B m "list switchclause") (v7 : B m "out") (v8 : B m "specret value") :
      Family03 m (.stat v0.val v1.val (m.op "stat_switch_nodefault_1" [v3.val, v4.val, (m.op "::" [(m.op "switchclause_intro" [v2.val, v5.val]), v6.val])]) v7.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value" [v2.val]) v8.val), (.stat v0.val v1.val (m.op "stat_switch_nodefault_2" [v8.val, v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_stat_switch_nodefault_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "bool") (v4 : B m "value") (v5 : B m "value") (v6 : B m "resvalue") (v7 : B m "list stat") (v8 : B m "list switchclause") (v9 : B m "out") :
      (v3.val = (m.op "strict_equality_test" [v5.val, v4.val])) →
      Family03 m (.stat v0.val v2.val (m.op "stat_switch_nodefault_2" [(m.op "ret" [v1.val, v5.val]), v4.val, v6.val, v7.val, v8.val]) v9.val) [(.stat v1.val v2.val (m.op "stat_switch_nodefault_3" [v3.val, v4.val, v6.val, v7.val, v8.val]) v9.val)]
  | red_stat_switch_nodefault_3_false (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "resvalue") (v4 : B m "list switchclause") (v5 : B m "list stat") (v6 : B m "out") :
      Family03 m (.stat v0.val v1.val (m.op "stat_switch_nodefault_3" [(m.op "false" []), v2.val, v3.val, v5.val, v4.val]) v6.val) [(.stat v0.val v1.val (m.op "stat_switch_nodefault_1" [v2.val, v3.val, v4.val]) v6.val)]
  | red_stat_switch_nodefault_3_true (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "list stat") (v3 : B m "out") (v4 : B m "out") (v5 : B m "list switchclause") (v6 : B m "value") (v7 : B m "resvalue") :
      Family03 m (.stat v0.val v1.val (m.op "stat_switch_nodefault_3" [(m.op "true" []), v6.val, v7.val, v2.val, v5.val]) v3.val) [(.stat v0.val v1.val (m.op "stat_block" [v2.val]) v4.val), (.stat v0.val v1.val (m.op "stat_switch_nodefault_4" [v4.val, v5.val]) v3.val)]
  | red_stat_switch_nodefault_4 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") (v4 : B m "list switchclause") (v5 : B m "out") :
      Family03 m (.stat v0.val v2.val (m.op "stat_switch_nodefault_4" [(m.op "out_ter" [v1.val, v3.val]), v4.val]) v5.val) [(.stat v1.val v2.val (m.op "stat_switch_nodefault_5" [v3.val, v4.val]) v5.val)]
  | red_stat_switch_nodefault_5_nil (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "resvalue") :
      Family03 m (.stat v0.val v1.val (m.op "stat_switch_nodefault_5" [v2.val, (m.op "nil" [])]) (m.op "out_ter" [v0.val, v2.val])) []
  | red_stat_switch_nodefault_5_cons (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "list stat") (v3 : B m "out") (v4 : B m "out") (v5 : B m "list switchclause") (v6 : B m "resvalue") (v7 : B m "expr") :
      Family03 m (.stat v0.val v1.val (m.op "stat_switch_nodefault_5" [v6.val, (m.op "::" [(m.op "switchclause_intro" [v7.val, v2.val]), v5.val])]) v3.val) [(.stat v0.val v1.val (m.op "stat_block" [v2.val]) v4.val), (.stat v0.val v1.val (m.op "stat_switch_nodefault_6" [v6.val, v4.val, v5.val]) v3.val)]
  | red_stat_switch_nodefault_6_normal (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "res") (v4 : B m "resvalue") (v5 : B m "resvalue") (v6 : B m "list switchclause") (v7 : B m "out") :
      (v5.val = (choose ((m.op "res_value" [v3.val]) ≠ (m.op "resvalue_empty" [])) (m.op "res_value" [v3.val]) v4.val)) →
      Family03 m (.stat v0.val v2.val (m.op "stat_switch_nodefault_6" [v4.val, (m.op "out_ter" [v1.val, v3.val]), v6.val]) v7.val) [(.stat v1.val v2.val (m.op "stat_switch_nodefault_5" [v5.val, v6.val]) v7.val)]
  | red_stat_switch_nodefault_6_abrupt (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "res") (v4 : B m "res") (v5 : B m "list switchclause") (v6 : B m "resvalue") :
      (m.holds (m.op "abrupt_res" [v3.val])) →
      ((m.op "res_type" [v3.val]) ≠ (m.op "restype_throw" [])) →
      (v4.val = (m.op "res_overwrite_value_if_empty" [v6.val, v3.val])) →
      Family03 m (.stat v1.val v2.val (m.op "stat_switch_nodefault_6" [v6.val, (m.op "out_ter" [v0.val, v3.val]), v5.val]) (m.op "out_ter" [v0.val, v4.val])) []
  | red_stat_switch_default_A_1_nil_true (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "resvalue") (v4 : B m "list stat") (v5 : B m "list switchclause") (v6 : B m "out") :
      Family03 m (.stat v0.val v1.val (m.op "stat_switch_default_A_1" [(m.op "true" []), v2.val, v3.val, (m.op "nil" []), v4.val, v5.val]) v6.val) [(.stat v0.val v1.val (m.op "stat_switch_default_5" [v2.val, v3.val, v4.val, v5.val]) v6.val)]
  | red_stat_switch_default_A_1_nil_false (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "resvalue") (v4 : B m "list stat") (v5 : B m "list switchclause") (v6 : B m "out") :
      Family03 m (.stat v0.val v1.val (m.op "stat_switch_default_A_1" [(m.op "false" []), v2.val, v3.val, (m.op "nil" []), v4.val, v5.val]) v6.val) [(.stat v0.val v1.val (m.op "stat_switch_default_B_1" [v2.val, v3.val, v4.val, v5.val]) v6.val)]
  | red_stat_switch_default_A_1_cons_true (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "expr") (v3 : B m "out") (v4 : B m "value") (v5 : B m "resvalue") (v6 : B m "list stat") (v7 : B m "list stat") (v8 : B m "list switchclause") (v9 : B m "list switchclause") :
      Family03 m (.stat v0.val v1.val (m.op "stat_switch_default_A_1" [(m.op "true" []), v4.val, v5.val, (m.op "::" [(m.op "switchclause_intro" [v2.val, v6.val]), v8.val]), v7.val, v9.val]) v3.val) [(.stat v0.val v1.val (m.op "stat_switch_default_A_4" [v5.val, v4.val, v6.val, v8.val, v7.val, v9.val]) v3.val)]
  | red_stat_switch_default_A_1_cons_false (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "expr") (v3 : B m "value") (v4 : B m "resvalue") (v5 : B m "list stat") (v6 : B m "list stat") (v7 : B m "list switchclause") (v8 : B m "list switchclause") (v9 : B m "specret value") (v10 : B m "out") :
      Family03 m (.stat v0.val v1.val (m.op "stat_switch_default_A_1" [(m.op "false" []), v3.val, v4.val, (m.op "::" [(m.op "switchclause_intro" [v2.val, v5.val]), v7.val]), v6.val, v8.val]) v10.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value" [v2.val]) v9.val), (.stat v0.val v1.val (m.op "stat_switch_default_A_2" [v9.val, v3.val, v4.val, v5.val, v7.val, v6.val, v8.val]) v10.val)]
  | red_stat_switch_default_A_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "bool") (v4 : B m "value") (v5 : B m "value") (v6 : B m "resvalue") (v7 : B m "list stat") (v8 : B m "list switchclause") (v9 : B m "list stat") (v10 : B m "list switchclause") (v11 : B m "out") :
      (v3.val = (m.op "strict_equality_test" [v5.val, v4.val])) →
      Family03 m (.stat v0.val v2.val (m.op "stat_switch_default_A_2" [(m.op "ret" [v1.val, v5.val]), v4.val, v6.val, v7.val, v8.val, v9.val, v10.val]) v11.val) [(.stat v1.val v2.val (m.op "stat_switch_default_A_3" [v3.val, v4.val, v6.val, v7.val, v8.val, v9.val, v10.val]) v11.val)]
inductive Family04 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_stat_switch_default_A_3_false (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "resvalue") (v4 : B m "list switchclause") (v5 : B m "list stat") (v6 : B m "list stat") (v7 : B m "list switchclause") (v8 : B m "out") :
      Family04 m (.stat v0.val v1.val (m.op "stat_switch_default_A_3" [(m.op "false" []), v2.val, v3.val, v5.val, v4.val, v6.val, v7.val]) v8.val) [(.stat v0.val v1.val (m.op "stat_switch_default_A_1" [(m.op "false" []), v2.val, v3.val, v4.val, v6.val, v7.val]) v8.val)]
  | red_stat_switch_default_A_3_true (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "resvalue") (v4 : B m "list switchclause") (v5 : B m "list stat") (v6 : B m "list stat") (v7 : B m "list switchclause") (v8 : B m "out") :
      Family04 m (.stat v0.val v1.val (m.op "stat_switch_default_A_3" [(m.op "true" []), v2.val, v3.val, v5.val, v4.val, v6.val, v7.val]) v8.val) [(.stat v0.val v1.val (m.op "stat_switch_default_A_4" [v3.val, v2.val, v5.val, v4.val, v6.val, v7.val]) v8.val)]
  | red_stat_switch_default_A_4 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "out") (v3 : B m "resvalue") (v4 : B m "list stat") (v5 : B m "list switchclause") (v6 : B m "list stat") (v7 : B m "list switchclause") (v8 : B m "out") (v9 : B m "value") :
      Family04 m (.stat v0.val v1.val (m.op "stat_switch_default_A_4" [v3.val, v9.val, v4.val, v5.val, v6.val, v7.val]) v8.val) [(.stat v0.val v1.val (m.op "stat_block" [v4.val]) v2.val), (.stat v0.val v1.val (m.op "stat_switch_default_A_5" [v3.val, v2.val, v9.val, v5.val, v6.val, v7.val]) v8.val)]
  | red_stat_switch_default_A_5 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "resvalue") (v5 : B m "resvalue") (v6 : B m "resvalue") (v7 : B m "list switchclause") (v8 : B m "list switchclause") (v9 : B m "list stat") (v10 : B m "out") :
      (v6.val = (choose (v5.val ≠ (m.op "resvalue_empty" [])) v5.val v4.val)) →
      Family04 m (.stat v1.val v2.val (m.op "stat_switch_default_A_5" [v4.val, (m.op "out_ter" [v0.val, v5.val]), v3.val, v7.val, v9.val, v8.val]) v10.val) [(.stat v0.val v2.val (m.op "stat_switch_default_A_1" [(m.op "true" []), v3.val, v6.val, v7.val, v9.val, v8.val]) v10.val)]
  | red_stat_switch_default_A_5_abrupt (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "resvalue") (v5 : B m "res") (v6 : B m "list switchclause") (v7 : B m "list switchclause") (v8 : B m "list stat") :
      (m.holds (m.op "abrupt_res" [v5.val])) →
      ((m.op "res_type" [v5.val]) ≠ (m.op "restype_throw" [])) →
      Family04 m (.stat v1.val v2.val (m.op "stat_switch_default_A_5" [v4.val, (m.op "out_ter" [v0.val, v5.val]), v3.val, v6.val, v8.val, v7.val]) (m.op "out_ter" [v0.val, (m.op "res_overwrite_value_if_empty" [v4.val, v5.val])])) []
  | red_stat_switch_default_B_1_nil (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "resvalue") (v4 : B m "list stat") (v5 : B m "out") :
      Family04 m (.stat v0.val v1.val (m.op "stat_switch_default_B_1" [v2.val, v3.val, v4.val, (m.op "nil" [])]) v5.val) [(.stat v0.val v1.val (m.op "stat_switch_default_5" [v2.val, v3.val, v4.val, (m.op "nil" [])]) v5.val)]
  | red_stat_switch_default_B_1_cons (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "expr") (v3 : B m "out") (v4 : B m "value") (v5 : B m "resvalue") (v6 : B m "list stat") (v7 : B m "list stat") (v8 : B m "list switchclause") (v9 : B m "specret value") :
      Family04 m (.stat v0.val v1.val (m.op "stat_switch_default_B_1" [v4.val, v5.val, v7.val, (m.op "::" [(m.op "switchclause_intro" [v2.val, v6.val]), v8.val])]) v3.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value" [v2.val]) v9.val), (.stat v0.val v1.val (m.op "stat_switch_default_B_2" [v9.val, v4.val, v5.val, v6.val, v7.val, v8.val]) v3.val)]
  | red_stat_switch_default_B_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "bool") (v4 : B m "value") (v5 : B m "value") (v6 : B m "resvalue") (v7 : B m "list stat") (v8 : B m "list switchclause") (v9 : B m "list stat") (v10 : B m "out") :
      (v3.val = (m.op "strict_equality_test" [v5.val, v4.val])) →
      Family04 m (.stat v1.val v2.val (m.op "stat_switch_default_B_2" [(m.op "ret" [v0.val, v5.val]), v4.val, v6.val, v7.val, v9.val, v8.val]) v10.val) [(.stat v0.val v2.val (m.op "stat_switch_default_B_3" [v3.val, v4.val, v6.val, v7.val, v9.val, v8.val]) v10.val)]
  | red_stat_switch_default_B_3_false (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "resvalue") (v4 : B m "list switchclause") (v5 : B m "list stat") (v6 : B m "list stat") (v7 : B m "out") :
      Family04 m (.stat v0.val v1.val (m.op "stat_switch_default_B_3" [(m.op "false" []), v2.val, v3.val, v5.val, v6.val, v4.val]) v7.val) [(.stat v0.val v1.val (m.op "stat_switch_default_B_1" [v2.val, v3.val, v6.val, v4.val]) v7.val)]
  | red_stat_switch_default_B_3_true (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "out") (v3 : B m "resvalue") (v4 : B m "list stat") (v5 : B m "list switchclause") (v6 : B m "list stat") (v7 : B m "out") (v8 : B m "value") :
      Family04 m (.stat v0.val v1.val (m.op "stat_switch_default_B_3" [(m.op "true" []), v8.val, v3.val, v4.val, v6.val, v5.val]) v7.val) [(.stat v0.val v1.val (m.op "stat_block" [v4.val]) v2.val), (.stat v0.val v1.val (m.op "stat_switch_default_B_4" [v2.val, v6.val, v5.val]) v7.val)]
  | red_stat_switch_default_B_4 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") (v4 : B m "list switchclause") (v5 : B m "list stat") (v6 : B m "out") :
      Family04 m (.stat v1.val v2.val (m.op "stat_switch_default_B_4" [(m.op "out_ter" [v0.val, v3.val]), v5.val, v4.val]) v6.val) [(.stat v0.val v2.val (m.op "stat_switch_default_7" [v3.val, v4.val]) v6.val)]
  | red_stat_switch_default_5 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "out") (v3 : B m "out") (v4 : B m "list stat") (v5 : B m "value") (v6 : B m "resvalue") (v7 : B m "list switchclause") :
      Family04 m (.stat v0.val v1.val (m.op "stat_switch_default_5" [v5.val, v6.val, v4.val, v7.val]) v2.val) [(.stat v0.val v1.val (m.op "stat_block" [v4.val]) v3.val), (.stat v0.val v1.val (m.op "stat_switch_default_6" [v3.val, v7.val]) v2.val)]
  | red_stat_switch_default_6 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "out") (v4 : B m "resvalue") (v5 : B m "list switchclause") :
      Family04 m (.stat v1.val v2.val (m.op "stat_switch_default_6" [(m.op "out_ter" [v0.val, v4.val]), v5.val]) v3.val) [(.stat v0.val v2.val (m.op "stat_switch_default_7" [v4.val, v5.val]) v3.val)]
  | red_stat_switch_default_7_nil (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "resvalue") :
      Family04 m (.stat v0.val v1.val (m.op "stat_switch_default_7" [v2.val, (m.op "nil" [])]) (m.op "out_ter" [v0.val, v2.val])) []
  | red_stat_switch_default_7_cons (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "list stat") (v3 : B m "resvalue") (v4 : B m "out") (v5 : B m "out") (v6 : B m "list switchclause") (v7 : B m "expr") :
      Family04 m (.stat v0.val v1.val (m.op "stat_switch_default_7" [v3.val, (m.op "::" [(m.op "switchclause_intro" [v7.val, v2.val]), v6.val])]) v4.val) [(.stat v0.val v1.val (m.op "stat_block" [v2.val]) v5.val), (.stat v0.val v1.val (m.op "stat_switch_default_8" [v3.val, v5.val, v6.val]) v4.val)]
  | red_stat_switch_default_8_normal (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") (v4 : B m "resvalue") (v5 : B m "resvalue") (v6 : B m "list switchclause") (v7 : B m "out") :
      (v5.val = (choose (v4.val ≠ (m.op "resvalue_empty" [])) v4.val v3.val)) →
      Family04 m (.stat v1.val v2.val (m.op "stat_switch_default_8" [v3.val, (m.op "out_ter" [v0.val, v4.val]), v6.val]) v7.val) [(.stat v0.val v2.val (m.op "stat_switch_default_7" [v5.val, v6.val]) v7.val)]
  | red_stat_switch_default_8_abrupt (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "res") (v4 : B m "list switchclause") (v5 : B m "resvalue") :
      (m.holds (m.op "abrupt_res" [v3.val])) →
      ((m.op "res_type" [v3.val]) ≠ (m.op "restype_throw" [])) →
      Family04 m (.stat v1.val v2.val (m.op "stat_switch_default_8" [v5.val, (m.op "out_ter" [v0.val, v3.val]), v4.val]) (m.op "out_ter" [v0.val, (m.op "res_overwrite_value_if_empty" [v5.val, v3.val])])) []
  | red_stat_label (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "string") (v3 : B m "stat") (v4 : B m "out") (v5 : B m "out") :
      Family04 m (.stat v0.val v1.val (m.op "stat_label" [v2.val, v3.val]) v5.val) [(.stat v0.val v1.val v3.val v4.val), (.stat v0.val v1.val (m.op "stat_label_1" [(m.op "label_string" [v2.val]), v4.val]) v5.val)]
  | red_stat_label_1_normal (v0 : B m "state") (v1 : B m "state") (v2 : B m "label") (v3 : B m "execution_ctx") (v4 : B m "res") :
      ((m.op "res_type" [v4.val]) = (m.op "restype_normal" [])) →
      Family04 m (.stat v0.val v3.val (m.op "stat_label_1" [v2.val, (m.op "out_ter" [v1.val, v4.val])]) (m.op "out_ter" [v1.val, v4.val])) []
  | red_stat_label_1_break_eq (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "res") (v4 : B m "resvalue") (v5 : B m "label") :
      (v3.val = (m.op "res_intro" [(m.op "restype_break" []), v4.val, v5.val])) →
      Family04 m (.stat v0.val v2.val (m.op "stat_label_1" [v5.val, (m.op "out_ter" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, (m.op "res_normal" [v4.val])])) []
  | red_stat_throw (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "expr") (v3 : B m "out") (v4 : B m "specret value") :
      Family04 m (.stat v0.val v1.val (m.op "stat_throw" [v2.val]) v3.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value" [v2.val]) v4.val), (.stat v0.val v1.val (m.op "stat_throw_1" [v4.val]) v3.val)]
  | red_stat_throw_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") :
      Family04 m (.stat v0.val v2.val (m.op "stat_throw_1" [(m.op "ret" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, (m.op "res_throw" [v3.val])])) []
  | red_stat_try (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "stat") (v3 : B m "option (string * stat)") (v4 : B m "option stat") (v5 : B m "out") (v6 : B m "out") :
      Family04 m (.stat v0.val v1.val (m.op "stat_try" [v2.val, v3.val, v4.val]) v5.val) [(.stat v0.val v1.val v2.val v6.val), (.stat v0.val v1.val (m.op "stat_try_1" [v6.val, v3.val, v4.val]) v5.val)]
  | red_stat_try_1_no_throw (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "res") (v4 : B m "option (string * stat)") (v5 : B m "option stat") (v6 : B m "out") :
      ((m.op "res_type" [v3.val]) ≠ (m.op "restype_throw" [])) →
      Family04 m (.stat v0.val v2.val (m.op "stat_try_1" [(m.op "out_ter" [v1.val, v3.val]), v4.val, v5.val]) v6.val) [(.stat v1.val v2.val (m.op "stat_try_4" [v3.val, v5.val]) v6.val)]
inductive Family05 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_stat_try_1_throw_no_catch (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "res") (v4 : B m "option stat") (v5 : B m "out") :
      ((m.op "res_type" [v3.val]) = (m.op "restype_throw" [])) →
      Family05 m (.stat v0.val v2.val (m.op "stat_try_1" [(m.op "out_ter" [v1.val, v3.val]), (m.op "None" []), v4.val]) v5.val) [(.stat v1.val v2.val (m.op "stat_try_4" [v3.val, v4.val]) v5.val)]
  | red_stat_try_1_throw_catch (v0 : B m "value") (v1 : B m "state") (v2 : B m "state") (v3 : B m "state") (v4 : B m "execution_ctx") (v5 : B m "lexical_env") (v6 : B m "lexical_env") (v7 : B m "lexical_env") (v8 : B m "env_loc") (v9 : B m "prop_name") (v10 : B m "res") (v11 : B m "stat") (v12 : B m "option stat") (v13 : B m "out") (v14 : B m "out") :
      ((m.op "res_type" [v10.val]) = (m.op "restype_throw" [])) →
      (v5.val = (m.op "execution_ctx_lexical_env" [v4.val])) →
      ((m.op "," [v6.val, v3.val]) = (m.op "lexical_env_alloc_decl" [v2.val, v5.val])) →
      (v6.val = (m.op "::" [v8.val, v7.val])) →
      ((m.op "res_value" [v10.val]) = (m.op "resvalue_value" [v0.val])) →
      Family05 m (.stat v1.val v4.val (m.op "stat_try_1" [(m.op "out_ter" [v2.val, v10.val]), (m.op "Some" [(m.op "," [v9.val, v11.val])]), v12.val]) v14.val) [(.expr v3.val v4.val (m.op "spec_env_record_create_set_mutable_binding" [v8.val, v9.val, (m.op "None" []), v0.val, (m.op "throw_irrelevant" [])]) v13.val), (.stat v3.val v4.val (m.op "stat_try_2" [v13.val, v6.val, v11.val, v12.val]) v14.val)]
  | red_stat_try_2_catch (v0 : B m "execution_ctx") (v1 : B m "state") (v2 : B m "state") (v3 : B m "lexical_env") (v4 : B m "stat") (v5 : B m "option stat") (v6 : B m "out") (v7 : B m "out") :
      Family05 m (.stat v1.val v0.val (m.op "stat_try_2" [(m.op "out_void" [v2.val]), v3.val, v4.val, v5.val]) v6.val) [(.stat v2.val (m.op "execution_ctx_with_lex" [v0.val, v3.val]) v4.val v7.val), (.stat v2.val v0.val (m.op "stat_try_3" [v7.val, v5.val]) v6.val)]
  | red_stat_try_3_catch_result (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "res") (v4 : B m "option stat") (v5 : B m "out") :
      Family05 m (.stat v0.val v2.val (m.op "stat_try_3" [(m.op "out_ter" [v1.val, v3.val]), v4.val]) v5.val) [(.stat v1.val v2.val (m.op "stat_try_4" [v3.val, v4.val]) v5.val)]
  | red_stat_try_4_no_finally (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "res") :
      Family05 m (.stat v0.val v1.val (m.op "stat_try_4" [v2.val, (m.op "None" [])]) (m.op "out_ter" [v0.val, v2.val])) []
  | red_stat_try_4_finally (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "res") (v3 : B m "stat") (v4 : B m "out") (v5 : B m "out") :
      Family05 m (.stat v0.val v1.val (m.op "stat_try_4" [v2.val, (m.op "Some" [v3.val])]) v4.val) [(.stat v0.val v1.val v3.val v5.val), (.stat v0.val v1.val (m.op "stat_try_5" [v2.val, v5.val]) v4.val)]
  | red_stat_try_5_finally_result (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "res") (v4 : B m "resvalue") :
      Family05 m (.stat v0.val v2.val (m.op "stat_try_5" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_stat_debugger (v0 : B m "state") (v1 : B m "execution_ctx") :
      Family05 m (.stat v0.val v1.val (m.op "stat_debugger" []) (m.op "out_ter" [v0.val, (m.op "res_empty" [])])) []
  | red_expr_abort (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "ext_expr") (v3 : B m "out") :
      ((m.op "out_of_ext_expr" [v2.val]) = (m.op "Some" [v3.val])) →
      (m.holds (m.op "abort" [v3.val])) →
      (¬ (m.holds (m.op "abort_intercepted_expr" [v2.val]))) →
      Family05 m (.expr v0.val v1.val v2.val v3.val) []
  | red_expr_this (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") :
      (v2.val = (m.op "execution_ctx_this_binding" [v1.val])) →
      Family05 m (.expr v0.val v1.val (m.op "expr_this" []) (m.op "out_ter" [v0.val, v2.val])) []
  | red_expr_identifier (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "prop_name") (v3 : B m "specret ref") (v4 : B m "out") :
      Family05 m (.expr v0.val v1.val (m.op "expr_identifier" [v2.val]) v4.val) [(.spec v0.val v1.val (m.op "spec_identifier_resolution" [v1.val, v2.val]) v3.val), (.expr v0.val v1.val (m.op "expr_identifier_1" [v3.val]) v4.val)]
  | red_expr_identifier_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "ref") :
      Family05 m (.expr v0.val v2.val (m.op "expr_identifier_1" [(m.op "ret" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_expr_literal (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "literal") (v3 : B m "value") :
      (v3.val = (m.op "convert_literal_to_prim" [v2.val])) →
      Family05 m (.expr v0.val v1.val (m.op "expr_literal" [v2.val]) (m.op "out_ter" [v0.val, v3.val])) []
  | red_expr_array (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "list (option expr)") (v3 : B m "out") (v4 : B m "out") :
      Family05 m (.expr v0.val v1.val (m.op "expr_array" [v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_construct_prealloc" [(m.op "prealloc_array" []), (m.op "nil" [])]) v3.val), (.expr v0.val v1.val (m.op "expr_array_0" [v3.val, v2.val]) v4.val)]
  | red_expr_array_0 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "list (option expr)") (v5 : B m "out") :
      Family05 m (.expr v0.val v2.val (m.op "expr_array_0" [(m.op "out_ter" [v1.val, v3.val]), v4.val]) v5.val) [(.expr v1.val v2.val (m.op "expr_array_1" [v3.val, v4.val]) v5.val)]
  | red_expr_array_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list (option expr)") (v4 : B m "out") (v5 : B m "list (option expr)") (v6 : B m "list (option expr)") (v7 : B m "int") :
      (v3.val = (m.op "LibList.append" [v5.val, v6.val])) →
      ((v5.val = (m.op "nil" [])) ∨ (∃ (local0 : B m "expr") (local1 : B m "list (option expr)"), (v5.val = (m.op "&" [local1.val, (m.op "Some" [local0.val])])))) →
      (m.holds (m.op "Forall" [(m.op "eqSection" [(m.op "None" [])]), v6.val])) →
      (v7.val = (m.op "length" [v6.val])) →
      Family05 m (.expr v0.val v1.val (m.op "expr_array_1" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "expr_array_2" [v2.val, v5.val, v7.val]) v4.val)]
  | red_expr_array_2 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list (option expr)") (v4 : B m "int") (v5 : B m "out") (v6 : B m "out") :
      Family05 m (.expr v0.val v1.val (m.op "expr_array_2" [v2.val, v3.val, v4.val]) v6.val) [(.expr v0.val v1.val (m.op "expr_array_3" [v2.val, v3.val, (m.op "0" [])]) v5.val), (.expr v0.val v1.val (m.op "expr_array_add_length" [v2.val, v4.val, v5.val]) v6.val)]
  | red_expr_array_3_nil (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") :
      Family05 m (.expr v0.val v1.val (m.op "expr_array_3" [v2.val, (m.op "nil" []), v3.val]) (m.op "out_ter" [v0.val, v2.val])) []
  | red_expr_array_3_none (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list (option expr)") (v4 : B m "out") (v5 : B m "list (option expr)") (v6 : B m "list (option expr)") (v7 : B m "int") (v8 : B m "int") :
      ((m.op "::" [(m.op "None" []), v3.val]) = (m.op "LibList.append" [v5.val, v6.val])) →
      ((v6.val = (m.op "nil" [])) ∨ (∃ (local0 : B m "expr") (local1 : B m "list (option expr)"), (v6.val = (m.op "::" [(m.op "Some" [local0.val]), local1.val])))) →
      (m.holds (m.op "Forall" [(m.op "eqSection" [(m.op "None" [])]), v5.val])) →
      (v7.val = (m.op "length" [v5.val])) →
      Family05 m (.expr v0.val v1.val (m.op "expr_array_3" [v2.val, (m.op "::" [(m.op "None" []), v3.val]), v8.val]) v4.val) [(.expr v0.val v1.val (m.op "expr_array_3" [v2.val, v6.val, v7.val]) v4.val)]
  | red_expr_array_3_some_val (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "specret value") (v4 : B m "out") (v5 : B m "list (option expr)") (v6 : B m "expr") (v7 : B m "int") :
      Family05 m (.expr v0.val v1.val (m.op "expr_array_3" [v2.val, (m.op "::" [(m.op "Some" [v6.val]), v5.val]), v7.val]) v4.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value" [v6.val]) v3.val), (.expr v0.val v1.val (m.op "expr_array_3_1" [v2.val, v3.val, v5.val, v7.val]) v4.val)]
  | red_expr_array_3_get_len (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "out") (v6 : B m "out") (v7 : B m "list (option expr)") (v8 : B m "int") :
      Family05 m (.expr v0.val v2.val (m.op "expr_array_3_1" [v3.val, (m.op "ret" [v1.val, v4.val]), v7.val, v8.val]) v6.val) [(.expr v1.val v2.val (m.op "spec_object_get" [v3.val, (m.op "\"length\"" [])]) v5.val), (.expr v1.val v2.val (m.op "expr_array_3_2" [v3.val, v4.val, v5.val, v7.val, v8.val]) v6.val)]
  | red_expr_array_3_convert_len (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "value") (v6 : B m "specret int") (v7 : B m "list (option expr)") (v8 : B m "int") (v9 : B m "out") :
      Family05 m (.expr v1.val v2.val (m.op "expr_array_3_2" [v3.val, v5.val, (m.op "out_ter" [v0.val, v4.val]), v7.val, v8.val]) v9.val) [(.spec v0.val v2.val (m.op "spec_to_uint32" [v4.val]) v6.val), (.expr v0.val v2.val (m.op "expr_array_3_3" [v3.val, v5.val, v6.val, v7.val, v8.val]) v9.val)]
  | red_expr_array_3_add_len (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "int") (v6 : B m "list (option expr)") (v7 : B m "int") (v8 : B m "out") (v9 : B m "out") :
      Family05 m (.expr v1.val v2.val (m.op "expr_array_3_3" [v3.val, v4.val, (m.op "ret" [v0.val, v5.val]), v6.val, v7.val]) v9.val) [(.expr v0.val v2.val (m.op "spec_to_string" [(m.op "JsNumber.of_int" [(m.op "+" [v5.val, v7.val])])]) v8.val), (.expr v0.val v2.val (m.op "expr_array_3_4" [v3.val, v4.val, v8.val, v6.val]) v9.val)]
  | red_expr_array_3_def_own_prop (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "string") (v6 : B m "list (option expr)") (v7 : B m "out") (v8 : B m "out") (v9 : B m "descriptor") :
      (v9.val = (m.op "descriptor_intro_data" [v4.val, (m.op "true" []), (m.op "true" []), (m.op "true" [])])) →
      Family05 m (.expr v0.val v2.val (m.op "expr_array_3_4" [v3.val, v4.val, (m.op "out_ter" [v1.val, v5.val]), v6.val]) v8.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop" [v3.val, v5.val, v9.val, (m.op "false" [])]) v7.val), (.expr v1.val v2.val (m.op "expr_array_3_5" [v3.val, v7.val, v6.val]) v8.val)]
inductive Family06 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_expr_array_3_next (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "list (option expr)") (v5 : B m "out") (v6 : B m "out") (v7 : B m "bool") :
      Family06 m (.expr v0.val v2.val (m.op "expr_array_3_5" [v3.val, (m.op "out_ter" [v1.val, v7.val]), v4.val]) v6.val) [(.expr v1.val v2.val (m.op "expr_array_3" [v3.val, v4.val, (m.op "0" [])]) v6.val)]
  | red_expr_array_add_length (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "out") (v5 : B m "int") :
      Family06 m (.expr v1.val v2.val (m.op "expr_array_add_length" [v3.val, v5.val, (m.op "out_ter" [v0.val, v3.val])]) v4.val) [(.expr v0.val v2.val (m.op "expr_array_add_length_0" [v3.val, v5.val]) v4.val)]
  | red_expr_array_add_length_0 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "out") (v4 : B m "out") (v5 : B m "int") :
      Family06 m (.expr v0.val v1.val (m.op "expr_array_add_length_0" [v2.val, v5.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_object_get" [v2.val, (m.op "\"length\"" [])]) v3.val), (.expr v0.val v1.val (m.op "expr_array_add_length_1" [v2.val, v5.val, v3.val]) v4.val)]
  | red_expr_array_add_length_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "specret int") (v6 : B m "out") (v7 : B m "int") :
      Family06 m (.expr v0.val v2.val (m.op "expr_array_add_length_1" [v3.val, v7.val, (m.op "out_ter" [v1.val, v4.val])]) v6.val) [(.spec v1.val v2.val (m.op "spec_to_uint32" [v4.val]) v5.val), (.expr v1.val v2.val (m.op "expr_array_add_length_2" [v3.val, v5.val, v7.val]) v6.val)]
  | red_expr_array_add_length_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "specret int") (v5 : B m "int") (v6 : B m "out") (v7 : B m "int") :
      Family06 m (.expr v0.val v2.val (m.op "expr_array_add_length_2" [v3.val, (m.op "ret" [v1.val, v5.val]), v7.val]) v6.val) [(.spec v1.val v2.val (m.op "spec_to_uint32" [(m.op "JsNumber.of_int" [(m.op "+" [v5.val, v7.val])])]) v4.val), (.expr v1.val v2.val (m.op "expr_array_add_length_3" [v3.val, v4.val]) v6.val)]
  | red_expr_array_add_length_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "out") (v6 : B m "out") :
      Family06 m (.expr v1.val v2.val (m.op "expr_array_add_length_3" [v3.val, (m.op "ret" [v0.val, v4.val])]) v5.val) [(.expr v0.val v2.val (m.op "spec_object_put" [v3.val, (m.op "\"length\"" []), v4.val, (m.op "throw_false" [])]) v6.val), (.expr v0.val v2.val (m.op "expr_array_add_length_4" [v3.val, v6.val]) v5.val)]
  | red_expr_array_add_length_4 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "res") :
      Family06 m (.expr v0.val v2.val (m.op "expr_array_add_length_4" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_expr_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "propdefs") (v3 : B m "out") (v4 : B m "out") :
      Family06 m (.expr v0.val v1.val (m.op "expr_object" [v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_construct_prealloc" [(m.op "prealloc_object" []), (m.op "nil" [])]) v3.val), (.expr v0.val v1.val (m.op "expr_object_0" [v3.val, v2.val]) v4.val)]
  | red_expr_object_0 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "propdefs") (v5 : B m "out") :
      Family06 m (.expr v0.val v2.val (m.op "expr_object_0" [(m.op "out_ter" [v1.val, v3.val]), v4.val]) v5.val) [(.expr v1.val v2.val (m.op "expr_object_1" [v3.val, v4.val]) v5.val)]
  | red_expr_object_1_nil (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") :
      Family06 m (.expr v0.val v1.val (m.op "expr_object_1" [v2.val, (m.op "nil" [])]) (m.op "out_ter" [v0.val, v2.val])) []
  | red_expr_object_1_cons (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "prop_name") (v3 : B m "object_loc") (v4 : B m "propname") (v5 : B m "propbody") (v6 : B m "propdefs") (v7 : B m "out") :
      (v2.val = (m.op "string_of_propname" [v4.val])) →
      Family06 m (.expr v0.val v1.val (m.op "expr_object_1" [v3.val, (m.op "::" [(m.op "," [v4.val, v5.val]), v6.val])]) v7.val) [(.expr v0.val v1.val (m.op "expr_object_2" [v3.val, v2.val, v5.val, v6.val]) v7.val)]
  | red_expr_object_2_val (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "expr") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "propdefs") (v6 : B m "specret value") (v7 : B m "out") :
      Family06 m (.expr v0.val v1.val (m.op "expr_object_2" [v3.val, v4.val, (m.op "propbody_val" [v2.val]), v5.val]) v7.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value" [v2.val]) v6.val), (.expr v0.val v1.val (m.op "expr_object_3_val" [v3.val, v4.val, v6.val, v5.val]) v7.val)]
  | red_expr_object_3_val (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "attributes") (v6 : B m "value") (v7 : B m "out") (v8 : B m "propdefs") :
      (v5.val = (m.op "attributes_data_intro" [v6.val, (m.op "true" []), (m.op "true" []), (m.op "true" [])])) →
      Family06 m (.expr v1.val v2.val (m.op "expr_object_3_val" [v3.val, v4.val, (m.op "ret" [v0.val, v6.val]), v8.val]) v7.val) [(.expr v0.val v2.val (m.op "expr_object_4" [v3.val, v4.val, v5.val, v8.val]) v7.val)]
  | red_expr_object_2_get (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "funcbody") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "out") (v6 : B m "out") (v7 : B m "propdefs") :
      Family06 m (.expr v0.val v1.val (m.op "expr_object_2" [v3.val, v4.val, (m.op "propbody_get" [v2.val]), v7.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_create_new_function_in" [v1.val, (m.op "nil" []), v2.val]) v6.val), (.expr v0.val v1.val (m.op "expr_object_3_get" [v3.val, v4.val, v6.val, v7.val]) v5.val)]
  | red_expr_object_3_get (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "descriptor") (v4 : B m "object_loc") (v5 : B m "prop_name") (v6 : B m "value") (v7 : B m "propdefs") (v8 : B m "out") :
      (v3.val = (m.op "descriptor_intro" [(m.op "None" []), (m.op "None" []), (m.op "Some" [v6.val]), (m.op "None" []), (m.op "Some" [(m.op "true" [])]), (m.op "Some" [(m.op "true" [])])])) →
      Family06 m (.expr v1.val v2.val (m.op "expr_object_3_get" [v4.val, v5.val, (m.op "out_ter" [v0.val, v6.val]), v7.val]) v8.val) [(.expr v0.val v2.val (m.op "expr_object_4" [v4.val, v5.val, v3.val, v7.val]) v8.val)]
  | red_expr_object_2_set (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "propdefs") (v5 : B m "out") (v6 : B m "out") (v7 : B m "funcbody") (v8 : B m "list string") :
      Family06 m (.expr v0.val v1.val (m.op "expr_object_2" [v2.val, v3.val, (m.op "propbody_set" [v8.val, v7.val]), v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_create_new_function_in" [v1.val, v8.val, v7.val]) v6.val), (.expr v0.val v1.val (m.op "expr_object_3_set" [v2.val, v3.val, v6.val, v4.val]) v5.val)]
  | red_expr_object_3_set (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "descriptor") (v4 : B m "object_loc") (v5 : B m "prop_name") (v6 : B m "value") (v7 : B m "propdefs") (v8 : B m "out") :
      (v3.val = (m.op "descriptor_intro" [(m.op "None" []), (m.op "None" []), (m.op "None" []), (m.op "Some" [v6.val]), (m.op "Some" [(m.op "true" [])]), (m.op "Some" [(m.op "true" [])])])) →
      Family06 m (.expr v1.val v2.val (m.op "expr_object_3_set" [v4.val, v5.val, (m.op "out_ter" [v0.val, v6.val]), v7.val]) v8.val) [(.expr v0.val v2.val (m.op "expr_object_4" [v4.val, v5.val, v3.val, v7.val]) v8.val)]
  | red_expr_object_4 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "descriptor") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "propdefs") (v6 : B m "out") (v7 : B m "out") :
      Family06 m (.expr v0.val v1.val (m.op "expr_object_4" [v3.val, v4.val, v2.val, v5.val]) v6.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop" [v3.val, v4.val, v2.val, (m.op "false" [])]) v7.val), (.expr v0.val v1.val (m.op "expr_object_5" [v3.val, v5.val, v7.val]) v6.val)]
  | red_expr_object_5 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") (v4 : B m "object_loc") (v5 : B m "propdefs") (v6 : B m "out") :
      Family06 m (.expr v1.val v2.val (m.op "expr_object_5" [v4.val, v5.val, (m.op "out_ter" [v0.val, v3.val])]) v6.val) [(.expr v0.val v2.val (m.op "expr_object_1" [v4.val, v5.val]) v6.val)]
  | red_expr_member (v0 : B m "prop_name") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "expr") (v4 : B m "out") :
      Family06 m (.expr v1.val v2.val (m.op "expr_member" [v3.val, v0.val]) v4.val) [(.expr v1.val v2.val (m.op "expr_access" [v3.val, (m.op "expr_literal" [(m.op "literal_string" [v0.val])])]) v4.val)]
  | red_expr_access (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "expr") (v3 : B m "expr") (v4 : B m "specret value") (v5 : B m "out") :
      Family06 m (.expr v0.val v1.val (m.op "expr_access" [v2.val, v3.val]) v5.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value" [v2.val]) v4.val), (.expr v0.val v1.val (m.op "expr_access_1" [v4.val, v3.val]) v5.val)]
  | red_expr_access_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "expr") (v5 : B m "specret value") (v6 : B m "out") :
      Family06 m (.expr v0.val v2.val (m.op "expr_access_1" [(m.op "ret" [v1.val, v3.val]), v4.val]) v6.val) [(.spec v1.val v2.val (m.op "spec_expr_get_value" [v4.val]) v5.val), (.expr v1.val v2.val (m.op "expr_access_2" [v3.val, v5.val]) v6.val)]
  | red_expr_access_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "value") (v5 : B m "out") (v6 : B m "out") :
      Family06 m (.expr v0.val v2.val (m.op "expr_access_2" [v3.val, (m.op "ret" [v1.val, v4.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_check_object_coercible" [v3.val]) v5.val), (.expr v1.val v2.val (m.op "expr_access_3" [v3.val, v5.val, v4.val]) v6.val)]
  | red_expr_access_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "value") (v5 : B m "out") (v6 : B m "out") :
      Family06 m (.expr v0.val v2.val (m.op "expr_access_3" [v3.val, (m.op "out_void" [v1.val]), v4.val]) v6.val) [(.expr v1.val v2.val (m.op "spec_to_string" [v4.val]) v5.val), (.expr v1.val v2.val (m.op "expr_access_4" [v3.val, v5.val]) v6.val)]
inductive Family07 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_expr_access_4 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "prop_name") (v5 : B m "ref") :
      (v5.val = (m.op "ref_create_value" [v3.val, v4.val, (m.op "execution_ctx_strict" [v2.val])])) →
      Family07 m (.expr v0.val v2.val (m.op "expr_access_4" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) (m.op "out_ter" [v1.val, v5.val])) []
  | red_expr_new (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "expr") (v3 : B m "list expr") (v4 : B m "specret value") (v5 : B m "out") :
      Family07 m (.expr v0.val v1.val (m.op "expr_new" [v2.val, v3.val]) v5.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value" [v2.val]) v4.val), (.expr v0.val v1.val (m.op "expr_new_1" [v4.val, v3.val]) v5.val)]
  | red_expr_new_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "list expr") (v4 : B m "value") (v5 : B m "specret (list value)") (v6 : B m "out") :
      Family07 m (.expr v0.val v2.val (m.op "expr_new_1" [(m.op "ret" [v1.val, v4.val]), v3.val]) v6.val) [(.spec v1.val v2.val (m.op "spec_list_expr" [v3.val]) v5.val), (.expr v1.val v2.val (m.op "expr_new_2" [v4.val, v5.val]) v6.val)]
  | red_expr_new_2_type_error_not_object (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "out") (v4 : B m "value") (v5 : B m "list value") :
      ((m.op "type_of" [v4.val]) ≠ (m.op "type_object" [])) →
      Family07 m (.expr v1.val v2.val (m.op "expr_new_2" [v4.val, (m.op "ret" [v0.val, v5.val])]) v3.val) [(.expr v0.val v2.val (m.op "spec_error" [(m.op "native_error_type" [])]) v3.val)]
  | red_expr_new_2_type_error_no_construct (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "out") (v4 : B m "object_loc") (v5 : B m "list value") :
      (m.holds (m.op "object_method" [(m.op "object_construct_" []), v0.val, v4.val, (m.op "None" [])])) →
      Family07 m (.expr v1.val v2.val (m.op "expr_new_2" [(m.op "value_object" [v4.val]), (m.op "ret" [v0.val, v5.val])]) v3.val) [(.expr v0.val v2.val (m.op "spec_error" [(m.op "native_error_type" [])]) v3.val)]
  | red_expr_new_2_construct (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "list value") (v5 : B m "out") :
      Family07 m (.expr v1.val v2.val (m.op "expr_new_2" [(m.op "value_object" [v3.val]), (m.op "ret" [v0.val, v4.val])]) v5.val) [(.expr v0.val v2.val (m.op "spec_construct" [v3.val, v4.val]) v5.val)]
  | red_expr_call (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "expr") (v3 : B m "list expr") (v4 : B m "out") (v5 : B m "out") :
      Family07 m (.expr v0.val v1.val (m.op "expr_call" [v2.val, v3.val]) v5.val) [(.expr v0.val v1.val v2.val v4.val), (.expr v0.val v1.val (m.op "expr_call_1" [v4.val, (m.op "is_syntactic_eval" [v2.val]), v3.val]) v5.val)]
  | red_expr_call_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") (v4 : B m "bool") (v5 : B m "list expr") (v6 : B m "specret value") (v7 : B m "out") :
      Family07 m (.expr v0.val v2.val (m.op "expr_call_1" [(m.op "out_ter" [v1.val, v3.val]), v4.val, v5.val]) v7.val) [(.spec v1.val v2.val (m.op "spec_get_value" [v3.val]) v6.val), (.expr v1.val v2.val (m.op "expr_call_2" [v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_expr_call_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") (v4 : B m "value") (v5 : B m "list expr") (v6 : B m "bool") (v7 : B m "specret (list value)") (v8 : B m "out") :
      Family07 m (.expr v0.val v2.val (m.op "expr_call_2" [v3.val, v6.val, v5.val, (m.op "ret" [v1.val, v4.val])]) v8.val) [(.spec v1.val v2.val (m.op "spec_list_expr" [v5.val]) v7.val), (.expr v1.val v2.val (m.op "expr_call_3" [v3.val, v4.val, v6.val, v7.val]) v8.val)]
  | red_expr_call_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "out") (v4 : B m "resvalue") (v5 : B m "value") (v6 : B m "bool") (v7 : B m "list value") :
      (((m.op "type_of" [v5.val]) ≠ (m.op "type_object" [])) ∨ (∃ (local0 : B m "object_loc"), ((v5.val = (m.op "value_object" [local0.val])) ∧ (¬ (m.holds (m.op "is_callable" [v1.val, local0.val])))))) →
      Family07 m (.expr v0.val v2.val (m.op "expr_call_3" [v4.val, v5.val, v6.val, (m.op "ret" [v1.val, v7.val])]) v3.val) [(.expr v1.val v2.val (m.op "spec_error" [(m.op "native_error_type" [])]) v3.val)]
  | red_expr_call_3_callable (v0 : B m "object_loc") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "out") (v5 : B m "resvalue") (v6 : B m "bool") (v7 : B m "list value") :
      (m.holds (m.op "is_callable" [v2.val, v0.val])) →
      Family07 m (.expr v1.val v3.val (m.op "expr_call_3" [v5.val, (m.op "value_object" [v0.val]), v6.val, (m.op "ret" [v2.val, v7.val])]) v4.val) [(.expr v2.val v3.val (m.op "expr_call_4" [v5.val, v0.val, v6.val, v7.val]) v4.val)]
  | red_expr_call_4_prop (v0 : B m "value") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "out") (v4 : B m "ref") (v5 : B m "object_loc") (v6 : B m "bool") (v7 : B m "list value") :
      (m.holds (m.op "ref_is_property" [v4.val])) →
      (m.holds (m.op "ref_is_value" [v4.val, v0.val])) →
      Family07 m (.expr v1.val v2.val (m.op "expr_call_4" [(m.op "resvalue_ref" [v4.val]), v5.val, v6.val, v7.val]) v3.val) [(.expr v1.val v2.val (m.op "expr_call_5" [v5.val, v6.val, v7.val, (m.op "out_ter" [v1.val, v0.val])]) v3.val)]
  | red_expr_call_4_env (v0 : B m "env_loc") (v1 : B m "out") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "out") (v5 : B m "ref") (v6 : B m "object_loc") (v7 : B m "bool") (v8 : B m "list value") :
      (m.holds (m.op "ref_is_env_record" [v5.val, v0.val])) →
      Family07 m (.expr v2.val v3.val (m.op "expr_call_4" [(m.op "resvalue_ref" [v5.val]), v6.val, v7.val, v8.val]) v4.val) [(.expr v2.val v3.val (m.op "spec_env_record_implicit_this_value" [v0.val]) v1.val), (.expr v2.val v3.val (m.op "expr_call_5" [v6.val, v7.val, v8.val, v1.val]) v4.val)]
  | red_expr_call_4_not_ref (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "object_loc") (v4 : B m "bool") (v5 : B m "list value") (v6 : B m "out") :
      Family07 m (.expr v0.val v1.val (m.op "expr_call_4" [(m.op "resvalue_value" [v2.val]), v3.val, v4.val, v5.val]) v6.val) [(.expr v0.val v1.val (m.op "expr_call_5" [v3.val, v4.val, v5.val, (m.op "out_ter" [v0.val, (m.op "undef" [])])]) v6.val)]
  | red_expr_call_5_eval (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "bool") (v4 : B m "list value") (v5 : B m "value") (v6 : B m "out") :
      Family07 m (.expr v0.val v2.val (m.op "expr_call_5" [(m.op "prealloc_global_eval" []), v3.val, v4.val, (m.op "out_ter" [v1.val, v5.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_call_global_eval" [v3.val, v4.val]) v6.val)]
  | red_expr_call_5_not_eval (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "bool") (v5 : B m "list value") (v6 : B m "value") (v7 : B m "out") :
      (v3.val ≠ (m.op "prealloc_global_eval" [])) →
      Family07 m (.expr v0.val v2.val (m.op "expr_call_5" [v3.val, v4.val, v5.val, (m.op "out_ter" [v1.val, v6.val])]) v7.val) [(.expr v1.val v2.val (m.op "spec_call" [v3.val, v6.val, v5.val]) v7.val)]
  | red_expr_function_unnamed (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "list string") (v3 : B m "funcbody") (v4 : B m "lexical_env") (v5 : B m "out") :
      (v4.val = (m.op "execution_ctx_lexical_env" [v1.val])) →
      Family07 m (.expr v0.val v1.val (m.op "expr_function" [(m.op "None" []), v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_creating_function_object" [v2.val, v3.val, v4.val, (m.op "funcbody_is_strict" [v3.val])]) v5.val)]
  | red_expr_function_named (v0 : B m "lexical_env") (v1 : B m "state") (v2 : B m "env_loc") (v3 : B m "lexical_env") (v4 : B m "env_record") (v5 : B m "out") (v6 : B m "state") (v7 : B m "execution_ctx") (v8 : B m "string") (v9 : B m "list string") (v10 : B m "funcbody") (v11 : B m "out") :
      ((m.op "," [v0.val, v1.val]) = (m.op "lexical_env_alloc_decl" [v6.val, (m.op "execution_ctx_lexical_env" [v7.val])])) →
      (v0.val = (m.op "::" [v2.val, v3.val])) →
      (m.holds (m.op "env_record_binds" [v1.val, v2.val, v4.val])) →
      Family07 m (.expr v6.val v7.val (m.op "expr_function" [(m.op "Some" [v8.val]), v9.val, v10.val]) v11.val) [(.expr v1.val v7.val (m.op "spec_env_record_create_immutable_binding" [v2.val, v8.val]) v5.val), (.expr v1.val v7.val (m.op "expr_function_1" [v8.val, v9.val, v10.val, v2.val, v0.val, v5.val]) v11.val)]
  | red_expr_function_named_1 (v0 : B m "out") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "string") (v5 : B m "list string") (v6 : B m "funcbody") (v7 : B m "env_loc") (v8 : B m "lexical_env") (v9 : B m "out") :
      Family07 m (.expr v1.val v3.val (m.op "expr_function_1" [v4.val, v5.val, v6.val, v7.val, v8.val, (m.op "out_void" [v2.val])]) v9.val) [(.expr v2.val v3.val (m.op "spec_creating_function_object" [v5.val, v6.val, v8.val, (m.op "funcbody_is_strict" [v6.val])]) v0.val), (.expr v2.val v3.val (m.op "expr_function_2" [v4.val, v7.val, v0.val]) v9.val)]
  | red_expr_function_named_2 (v0 : B m "out") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "string") (v5 : B m "env_loc") (v6 : B m "object_loc") (v7 : B m "out") :
      Family07 m (.expr v1.val v3.val (m.op "expr_function_2" [v4.val, v5.val, (m.op "out_ter" [v2.val, v6.val])]) v7.val) [(.expr v2.val v3.val (m.op "spec_env_record_initialize_immutable_binding" [v5.val, v4.val, v6.val]) v0.val), (.expr v2.val v3.val (m.op "expr_function_3" [v6.val, v0.val]) v7.val)]
  | red_expr_function_named_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") :
      Family07 m (.expr v0.val v2.val (m.op "expr_function_3" [v3.val, (m.op "out_void" [v1.val])]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_expr_prepost (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "unary_op") (v3 : B m "expr") (v4 : B m "out") (v5 : B m "out") :
      (m.holds (m.op "prepost_unary_op" [v2.val])) →
      Family07 m (.expr v0.val v1.val (m.op "expr_unary_op" [v2.val, v3.val]) v5.val) [(.expr v0.val v1.val v3.val v4.val), (.expr v0.val v1.val (m.op "expr_prepost_1" [v2.val, v4.val]) v5.val)]
  | red_expr_prepost_1_valid (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") (v4 : B m "unary_op") (v5 : B m "specret value") (v6 : B m "out") :
      Family07 m (.expr v0.val v2.val (m.op "expr_prepost_1" [v4.val, (m.op "out_ter" [v1.val, v3.val])]) v6.val) [(.spec v1.val v2.val (m.op "spec_get_value" [v3.val]) v5.val), (.expr v1.val v2.val (m.op "expr_prepost_2" [v4.val, v3.val, v5.val]) v6.val)]
  | red_expr_prepost_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") (v4 : B m "unary_op") (v5 : B m "value") (v6 : B m "out") (v7 : B m "out") :
      Family07 m (.expr v0.val v2.val (m.op "expr_prepost_2" [v4.val, v3.val, (m.op "ret" [v1.val, v5.val])]) v7.val) [(.expr v1.val v2.val (m.op "spec_to_number" [v5.val]) v6.val), (.expr v1.val v2.val (m.op "expr_prepost_3" [v4.val, v3.val, v6.val]) v7.val)]
inductive Family08 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_expr_prepost_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") (v4 : B m "unary_op") (v5 : B m "(number -> number)") (v6 : B m "bool") (v7 : B m "value") (v8 : B m "number") (v9 : B m "number") (v10 : B m "out") (v11 : B m "out") :
      (m.holds (m.op "prepost_op" [v4.val, v5.val, v6.val])) →
      (v9.val = (m.op "apply" [v5.val, v8.val])) →
      (v7.val = (m.op "prim_number" [(choose (m.holds v6.val) v9.val v8.val)])) →
      Family08 m (.expr v0.val v2.val (m.op "expr_prepost_3" [v4.val, v3.val, (m.op "out_ter" [v1.val, v8.val])]) v11.val) [(.expr v1.val v2.val (m.op "spec_put_value" [v3.val, v9.val]) v10.val), (.expr v1.val v2.val (m.op "expr_prepost_4" [v7.val, v10.val]) v11.val)]
  | red_expr_prepost_4 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") :
      Family08 m (.expr v0.val v2.val (m.op "expr_prepost_4" [v3.val, (m.op "out_void" [v1.val])]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_expr_unary_op (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "unary_op") (v3 : B m "expr") (v4 : B m "specret value") (v5 : B m "out") :
      (m.holds (m.op "regular_unary_op" [v2.val])) →
      Family08 m (.expr v0.val v1.val (m.op "expr_unary_op" [v2.val, v3.val]) v5.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value" [v3.val]) v4.val), (.expr v0.val v1.val (m.op "expr_unary_op_1" [v2.val, v4.val]) v5.val)]
  | red_expr_unary_op_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "unary_op") (v4 : B m "value") (v5 : B m "out") :
      Family08 m (.expr v0.val v2.val (m.op "expr_unary_op_1" [v3.val, (m.op "ret" [v1.val, v4.val])]) v5.val) [(.expr v1.val v2.val (m.op "expr_unary_op_2" [v3.val, v4.val]) v5.val)]
  | red_expr_delete (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "expr") (v3 : B m "out") (v4 : B m "out") :
      Family08 m (.expr v0.val v1.val (m.op "expr_unary_op" [(m.op "unary_op_delete" []), v2.val]) v4.val) [(.expr v0.val v1.val v2.val v3.val), (.expr v0.val v1.val (m.op "expr_delete_1" [v3.val]) v4.val)]
  | red_expr_delete_1_not_ref (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") :
      (¬ (m.holds (m.op "resvalue_is_ref" [v3.val]))) →
      Family08 m (.expr v0.val v2.val (m.op "expr_delete_1" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, (m.op "true" [])])) []
  | red_expr_delete_1_ref_unresolvable (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "ref") (v4 : B m "out") :
      (m.holds (m.op "ref_is_unresolvable" [v3.val])) →
      Family08 m (.expr v0.val v2.val (m.op "expr_delete_1" [(m.op "out_ter" [v1.val, v3.val])]) v4.val) [(.expr v1.val v2.val (m.op "expr_delete_2" [v3.val]) v4.val)]
  | red_expr_delete_2_strict (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "ref") (v3 : B m "out") :
      ((m.op "ref_strict" [v2.val]) = (m.op "true" [])) →
      Family08 m (.expr v0.val v1.val (m.op "expr_delete_2" [v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_syntax" [])]) v3.val)]
  | red_expr_delete_2_not_strict (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "ref") :
      ((m.op "ref_strict" [v2.val]) = (m.op "false" [])) →
      Family08 m (.expr v0.val v1.val (m.op "expr_delete_2" [v2.val]) (m.op "out_ter" [v0.val, (m.op "true" [])])) []
  | red_expr_delete_1_ref_property (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "ref") (v4 : B m "value") (v5 : B m "out") (v6 : B m "out") :
      (m.holds (m.op "ref_is_property" [v3.val])) →
      ((m.op "ref_base" [v3.val]) = (m.op "ref_base_type_value" [v4.val])) →
      Family08 m (.expr v0.val v2.val (m.op "expr_delete_1" [(m.op "out_ter" [v1.val, v3.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_to_object" [v4.val]) v5.val), (.expr v1.val v2.val (m.op "expr_delete_3" [v3.val, v5.val]) v6.val)]
  | red_expr_delete_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "ref") (v4 : B m "object_loc") (v5 : B m "out") :
      Family08 m (.expr v0.val v2.val (m.op "expr_delete_3" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) v5.val) [(.expr v1.val v2.val (m.op "spec_object_delete" [v4.val, (m.op "ref_name" [v3.val]), (m.op "ref_strict" [v3.val])]) v5.val)]
  | red_expr_delete_1_ref_env_record (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "ref") (v4 : B m "env_loc") (v5 : B m "out") :
      (m.holds (m.op "ref_is_env_record" [v3.val, v4.val])) →
      Family08 m (.expr v0.val v2.val (m.op "expr_delete_1" [(m.op "out_ter" [v1.val, v3.val])]) v5.val) [(.expr v1.val v2.val (m.op "expr_delete_4" [v3.val, v4.val]) v5.val)]
  | red_expr_delete_4_strict (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "ref") (v3 : B m "env_loc") (v4 : B m "out") :
      ((m.op "ref_strict" [v2.val]) = (m.op "true" [])) →
      Family08 m (.expr v0.val v1.val (m.op "expr_delete_4" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_syntax" [])]) v4.val)]
  | red_expr_delete_4_not_strict (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "ref") (v3 : B m "env_loc") (v4 : B m "out") :
      ((m.op "ref_strict" [v2.val]) = (m.op "false" [])) →
      Family08 m (.expr v0.val v1.val (m.op "expr_delete_4" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_env_record_delete_binding" [v3.val, (m.op "ref_name" [v2.val])]) v4.val)]
  | red_expr_unary_op_void (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") :
      Family08 m (.expr v0.val v1.val (m.op "expr_unary_op_2" [(m.op "unary_op_void" []), v2.val]) (m.op "out_ter" [v0.val, (m.op "undef" [])])) []
  | red_expr_typeof (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "expr") (v3 : B m "out") (v4 : B m "out") :
      Family08 m (.expr v0.val v1.val (m.op "expr_unary_op" [(m.op "unary_op_typeof" []), v2.val]) v4.val) [(.expr v0.val v1.val v2.val v3.val), (.expr v0.val v1.val (m.op "expr_typeof_1" [v3.val]) v4.val)]
  | red_expr_typeof_1_value (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "out") :
      Family08 m (.expr v0.val v2.val (m.op "expr_typeof_1" [(m.op "out_ter" [v1.val, v3.val])]) v4.val) [(.expr v1.val v2.val (m.op "expr_typeof_2" [(m.op "ret" [v1.val, v3.val])]) v4.val)]
  | red_expr_typeof_1_ref_unresolvable (v0 : B m "state") (v1 : B m "state") (v2 : B m "ref") (v3 : B m "execution_ctx") :
      (m.holds (m.op "ref_is_unresolvable" [v2.val])) →
      Family08 m (.expr v0.val v3.val (m.op "expr_typeof_1" [(m.op "out_ter" [v1.val, v2.val])]) (m.op "out_ter" [v1.val, (m.op "\"undefined\"" [])])) []
  | red_expr_typeof_1_ref_resolvable (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "ref") (v4 : B m "specret value") (v5 : B m "out") :
      (¬ (m.holds (m.op "ref_is_unresolvable" [v3.val]))) →
      Family08 m (.expr v0.val v2.val (m.op "expr_typeof_1" [(m.op "out_ter" [v1.val, v3.val])]) v5.val) [(.spec v1.val v2.val (m.op "spec_get_value" [v3.val]) v4.val), (.expr v1.val v2.val (m.op "expr_typeof_2" [v4.val]) v5.val)]
  | red_expr_typeof_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "string") (v3 : B m "execution_ctx") (v4 : B m "value") :
      (v2.val = (m.op "typeof_value" [v1.val, v4.val])) →
      Family08 m (.expr v0.val v3.val (m.op "expr_typeof_2" [(m.op "ret" [v1.val, v4.val])]) (m.op "out_ter" [v1.val, v2.val])) []
  | red_expr_unary_op_add (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") :
      Family08 m (.expr v0.val v1.val (m.op "expr_unary_op_2" [(m.op "unary_op_add" []), v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_to_number" [v2.val]) v3.val)]
  | red_expr_unary_op_neg (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "out") :
      Family08 m (.expr v0.val v1.val (m.op "expr_unary_op_2" [(m.op "unary_op_neg" []), v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_to_number" [v2.val]) v3.val), (.expr v0.val v1.val (m.op "expr_unary_op_neg_1" [v3.val]) v4.val)]
  | red_expr_unary_op_neg_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "number") :
      Family08 m (.expr v0.val v2.val (m.op "expr_unary_op_neg_1" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, (m.op "JsNumber.neg" [v3.val])])) []
  | red_expr_unary_op_bitwise_not (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "specret int") (v4 : B m "out") :
      Family08 m (.expr v0.val v1.val (m.op "expr_unary_op_2" [(m.op "unary_op_bitwise_not" []), v2.val]) v4.val) [(.spec v0.val v1.val (m.op "spec_to_int32" [v2.val]) v3.val), (.expr v0.val v1.val (m.op "expr_unary_op_bitwise_not_1" [v3.val]) v4.val)]
inductive Family09 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_expr_unary_op_bitwise_not_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "int") (v4 : B m "number") :
      (v4.val = (m.op "JsNumber.of_int" [(m.op "JsNumber.int32_bitwise_not" [v3.val])])) →
      Family09 m (.expr v0.val v2.val (m.op "expr_unary_op_bitwise_not_1" [(m.op "ret" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, v4.val])) []
  | red_expr_unary_op_not (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "out") :
      Family09 m (.expr v0.val v1.val (m.op "expr_unary_op_2" [(m.op "unary_op_not" []), v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_to_boolean" [v2.val]) v3.val), (.expr v0.val v1.val (m.op "expr_unary_op_not_1" [v3.val]) v4.val)]
  | red_expr_unary_op_not_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "bool") :
      Family09 m (.expr v0.val v2.val (m.op "expr_unary_op_not_1" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, (m.op "neg" [v3.val])])) []
  | red_expr_binary_op (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "binary_op") (v3 : B m "expr") (v4 : B m "expr") (v5 : B m "specret value") (v6 : B m "out") :
      (m.holds (m.op "regular_binary_op" [v2.val])) →
      Family09 m (.expr v0.val v1.val (m.op "expr_binary_op" [v3.val, v2.val, v4.val]) v6.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value" [v3.val]) v5.val), (.expr v0.val v1.val (m.op "expr_binary_op_1" [v2.val, v5.val, v4.val]) v6.val)]
  | red_expr_binary_op_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "binary_op") (v4 : B m "value") (v5 : B m "expr") (v6 : B m "specret value") (v7 : B m "out") :
      Family09 m (.expr v0.val v2.val (m.op "expr_binary_op_1" [v3.val, (m.op "ret" [v1.val, v4.val]), v5.val]) v7.val) [(.spec v1.val v2.val (m.op "spec_expr_get_value" [v5.val]) v6.val), (.expr v1.val v2.val (m.op "expr_binary_op_2" [v3.val, v4.val, v6.val]) v7.val)]
  | red_expr_binary_op_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "binary_op") (v4 : B m "value") (v5 : B m "value") (v6 : B m "out") :
      Family09 m (.expr v0.val v2.val (m.op "expr_binary_op_2" [v3.val, v4.val, (m.op "ret" [v1.val, v5.val])]) v6.val) [(.expr v1.val v2.val (m.op "expr_binary_op_3" [v3.val, v4.val, v5.val]) v6.val)]
  | red_expr_binary_op_add (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "specret (value * value)") (v5 : B m "out") :
      Family09 m (.expr v0.val v1.val (m.op "expr_binary_op_3" [(m.op "binary_op_add" []), v2.val, v3.val]) v5.val) [(.spec v0.val v1.val (m.op "spec_convert_twice" [(m.op "spec_to_primitive_auto" [v2.val]), (m.op "spec_to_primitive_auto" [v3.val])]) v4.val), (.expr v0.val v1.val (m.op "expr_binary_op_add_1" [v4.val]) v5.val)]
  | red_expr_binary_op_add_1_string (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "value") (v5 : B m "specret (value * value)") (v6 : B m "out") :
      (((m.op "type_of" [v3.val]) = (m.op "type_string" [])) ∨ ((m.op "type_of" [v4.val]) = (m.op "type_string" []))) →
      Family09 m (.expr v0.val v2.val (m.op "expr_binary_op_add_1" [(m.op "ret" [v1.val, (m.op "," [v3.val, v4.val])])]) v6.val) [(.spec v1.val v2.val (m.op "spec_convert_twice" [(m.op "spec_to_string" [v3.val]), (m.op "spec_to_string" [v4.val])]) v5.val), (.expr v1.val v2.val (m.op "expr_binary_op_add_string_1" [v5.val]) v6.val)]
  | red_expr_binary_op_add_string_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "string") (v4 : B m "string") (v5 : B m "string") :
      (v5.val = (m.op "String.append" [v3.val, v4.val])) →
      Family09 m (.expr v0.val v2.val (m.op "expr_binary_op_add_string_1" [(m.op "ret" [v1.val, (m.op "," [(m.op "value_prim" [v3.val]), (m.op "value_prim" [v4.val])])])]) (m.op "out_ter" [v1.val, v5.val])) []
  | red_expr_binary_op_add_1_number (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "value") (v5 : B m "specret (value * value)") (v6 : B m "out") :
      (¬ (((m.op "type_of" [v3.val]) = (m.op "type_string" [])) ∨ ((m.op "type_of" [v4.val]) = (m.op "type_string" [])))) →
      Family09 m (.expr v0.val v2.val (m.op "expr_binary_op_add_1" [(m.op "ret" [v1.val, (m.op "," [v3.val, v4.val])])]) v6.val) [(.spec v1.val v2.val (m.op "spec_convert_twice" [(m.op "spec_to_number" [v3.val]), (m.op "spec_to_number" [v4.val])]) v5.val), (.expr v1.val v2.val (m.op "expr_puremath_op_1" [(m.op "JsNumber.add" []), v5.val]) v6.val)]
  | red_expr_puremath_op (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "binary_op") (v3 : B m "(number -> number -> number)") (v4 : B m "value") (v5 : B m "value") (v6 : B m "specret (value * value)") (v7 : B m "out") :
      (m.holds (m.op "puremath_op" [v2.val, v3.val])) →
      Family09 m (.expr v0.val v1.val (m.op "expr_binary_op_3" [v2.val, v4.val, v5.val]) v7.val) [(.spec v0.val v1.val (m.op "spec_convert_twice" [(m.op "spec_to_number" [v4.val]), (m.op "spec_to_number" [v5.val])]) v6.val), (.expr v0.val v1.val (m.op "expr_puremath_op_1" [v3.val, v6.val]) v7.val)]
  | red_expr_puremath_op_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "(number -> number -> number)") (v4 : B m "number") (v5 : B m "number") (v6 : B m "number") :
      (v4.val = (m.op "apply" [v3.val, v5.val, v6.val])) →
      Family09 m (.expr v0.val v2.val (m.op "expr_puremath_op_1" [v3.val, (m.op "ret" [v1.val, (m.op "," [(m.op "value_prim" [v5.val]), (m.op "value_prim" [v6.val])])])]) (m.op "out_ter" [v1.val, v4.val])) []
  | red_expr_shift_op (v0 : B m "bool") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "binary_op") (v4 : B m "(int -> int -> int)") (v5 : B m "(value -> ext_spec)") (v6 : B m "value") (v7 : B m "value") (v8 : B m "specret int") (v9 : B m "out") :
      (m.holds (m.op "shift_op" [v3.val, v0.val, v4.val])) →
      (v5.val = (choose (m.holds v0.val) (m.op "spec_to_uint32" []) (m.op "spec_to_int32" []))) →
      Family09 m (.expr v1.val v2.val (m.op "expr_binary_op_3" [v3.val, v6.val, v7.val]) v9.val) [(.spec v1.val v2.val (m.op "apply" [v5.val, v6.val]) v8.val), (.expr v1.val v2.val (m.op "expr_shift_op_1" [v4.val, v8.val, v7.val]) v9.val)]
  | red_expr_shift_op_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "(int -> int -> int)") (v4 : B m "int") (v5 : B m "value") (v6 : B m "specret int") (v7 : B m "out") :
      Family09 m (.expr v0.val v2.val (m.op "expr_shift_op_1" [v3.val, (m.op "ret" [v1.val, v4.val]), v5.val]) v7.val) [(.spec v1.val v2.val (m.op "spec_to_uint32" [v5.val]) v6.val), (.expr v1.val v2.val (m.op "expr_shift_op_2" [v3.val, v4.val, v6.val]) v7.val)]
  | red_expr_shift_op_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "int") (v4 : B m "int") (v5 : B m "(int -> int -> int)") (v6 : B m "number") :
      (v6.val = (m.op "JsNumber.of_int" [(m.op "apply" [v5.val, v3.val, (m.op "JsNumber.modulo_32" [v4.val])])])) →
      Family09 m (.expr v0.val v2.val (m.op "expr_shift_op_2" [v5.val, v3.val, (m.op "ret" [v1.val, v4.val])]) (m.op "out_ter" [v1.val, v6.val])) []
  | red_expr_inequality_op (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "binary_op") (v5 : B m "bool") (v6 : B m "bool") (v7 : B m "out") :
      (m.holds (m.op "inequality_op" [v4.val, v5.val, v6.val])) →
      Family09 m (.expr v0.val v1.val (m.op "expr_binary_op_3" [v4.val, v2.val, v3.val]) v7.val) [(.expr v0.val v1.val (m.op "expr_inequality_op_1" [v5.val, v6.val, v2.val, v3.val]) v7.val)]
  | red_expr_inequality_op_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "bool") (v5 : B m "bool") (v6 : B m "specret (value * value)") (v7 : B m "out") :
      Family09 m (.expr v0.val v1.val (m.op "expr_inequality_op_1" [v4.val, v5.val, v2.val, v3.val]) v7.val) [(.spec v0.val v1.val (m.op "spec_convert_twice" [(m.op "spec_to_primitive_auto" [v2.val]), (m.op "spec_to_primitive_auto" [v3.val])]) v6.val), (.expr v0.val v1.val (m.op "expr_inequality_op_2" [v4.val, v5.val, v6.val]) v7.val)]
  | red_expr_inequality_op_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "prim") (v4 : B m "prim") (v5 : B m "prim") (v6 : B m "prim") (v7 : B m "prim") (v8 : B m "prim") (v9 : B m "bool") (v10 : B m "bool") :
      ((m.op "," [v5.val, v6.val]) = (choose (m.holds v9.val) (m.op "," [v4.val, v3.val]) (m.op "," [v3.val, v4.val]))) →
      (v7.val = (m.op "inequality_test_primitive" [v5.val, v6.val])) →
      (v8.val = (choose (v7.val = (m.op "prim_undef" [])) (m.op "false" []) (choose ((v10.val = (m.op "true" [])) ∧ (v7.val = (m.op "true" []))) (m.op "false" []) (choose ((v10.val = (m.op "true" [])) ∧ (v7.val = (m.op "false" []))) (m.op "true" []) v7.val)))) →
      Family09 m (.expr v0.val v2.val (m.op "expr_inequality_op_2" [v9.val, v10.val, (m.op "ret" [v1.val, (m.op "," [(m.op "value_prim" [v3.val]), (m.op "value_prim" [v4.val])])])]) (m.op "out_ter" [v1.val, v8.val])) []
  | red_expr_binary_op_instanceof_non_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "out") :
      ((m.op "type_of" [v3.val]) ≠ (m.op "type_object" [])) →
      Family09 m (.expr v0.val v1.val (m.op "expr_binary_op_3" [(m.op "binary_op_instanceof" []), v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v4.val)]
  | red_expr_binary_op_instanceof_non_instance (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "object_loc") (v4 : B m "out") :
      (m.holds (m.op "object_method" [(m.op "object_has_instance_" []), v0.val, v3.val, (m.op "None" [])])) →
      Family09 m (.expr v0.val v1.val (m.op "expr_binary_op_3" [(m.op "binary_op_instanceof" []), v2.val, (m.op "value_object" [v3.val])]) v4.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v4.val)]
  | red_expr_binary_op_instanceof_normal (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "object_loc") (v4 : B m "out") :
      Family09 m (.expr v0.val v1.val (m.op "expr_binary_op_3" [(m.op "binary_op_instanceof" []), v2.val, (m.op "value_object" [v3.val])]) v4.val) [(.expr v0.val v1.val (m.op "spec_object_has_instance" [v3.val, v2.val]) v4.val)]
  | red_expr_binary_op_in_non_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "out") :
      ((m.op "type_of" [v3.val]) ≠ (m.op "type_object" [])) →
      Family09 m (.expr v0.val v1.val (m.op "expr_binary_op_3" [(m.op "binary_op_in" []), v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v4.val)]
  | red_expr_binary_op_in_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "object_loc") (v4 : B m "out") (v5 : B m "out") :
      Family09 m (.expr v0.val v1.val (m.op "expr_binary_op_3" [(m.op "binary_op_in" []), v2.val, (m.op "value_object" [v3.val])]) v5.val) [(.expr v0.val v1.val (m.op "spec_to_string" [v2.val]) v4.val), (.expr v0.val v1.val (m.op "expr_binary_op_in_1" [v3.val, v4.val]) v5.val)]
  | red_expr_binary_op_in_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "out") :
      Family09 m (.expr v0.val v2.val (m.op "expr_binary_op_in_1" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) v5.val) [(.expr v1.val v2.val (m.op "spec_object_has_prop" [v3.val, v4.val]) v5.val)]
inductive Family10 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_expr_binary_op_equal (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "out") :
      Family10 m (.expr v0.val v1.val (m.op "expr_binary_op_3" [(m.op "binary_op_equal" []), v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_equal" [v2.val, v3.val]) v4.val)]
  | red_expr_binary_op_disequal (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "out") (v5 : B m "out") :
      Family10 m (.expr v0.val v1.val (m.op "expr_binary_op_3" [(m.op "binary_op_disequal" []), v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_equal" [v2.val, v3.val]) v4.val), (.expr v0.val v1.val (m.op "expr_binary_op_disequal_1" [v4.val]) v5.val)]
  | red_expr_binary_op_disequal_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "bool") :
      Family10 m (.expr v0.val v2.val (m.op "expr_binary_op_disequal_1" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, (m.op "negb" [v3.val])])) []
  | red_spec_equal (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "type") (v5 : B m "type") (v6 : B m "out") :
      (v4.val = (m.op "type_of" [v2.val])) →
      (v5.val = (m.op "type_of" [v3.val])) →
      Family10 m (.expr v0.val v1.val (m.op "spec_equal" [v2.val, v3.val]) v6.val) [(.expr v0.val v1.val (m.op "spec_equal_1" [v4.val, v5.val, v2.val, v3.val]) v6.val)]
  | red_spec_equal_1_same_type (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "type") (v5 : B m "bool") :
      (v5.val = (m.op "equality_test_for_same_type" [v4.val, v2.val, v3.val])) →
      Family10 m (.expr v0.val v1.val (m.op "spec_equal_1" [v4.val, v4.val, v2.val, v3.val]) (m.op "out_ter" [v0.val, v5.val])) []
  | red_spec_equal_1_diff_type (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "type") (v5 : B m "type") (v6 : B m "ext_expr") (v7 : B m "out") :
      (v6.val = (choose ((v4.val = (m.op "type_null" [])) ∧ (v5.val = (m.op "type_undef" []))) (m.op "spec_equal_2" [(m.op "true" [])]) (choose ((v4.val = (m.op "type_undef" [])) ∧ (v5.val = (m.op "type_null" []))) (m.op "spec_equal_2" [(m.op "true" [])]) (choose ((v4.val = (m.op "type_number" [])) ∧ (v5.val = (m.op "type_string" []))) (m.op "spec_equal_3" [v2.val, (m.op "spec_to_number" []), v3.val]) (choose ((v4.val = (m.op "type_string" [])) ∧ (v5.val = (m.op "type_number" []))) (m.op "spec_equal_3" [v3.val, (m.op "spec_to_number" []), v2.val]) (choose (v4.val = (m.op "type_bool" [])) (m.op "spec_equal_3" [v3.val, (m.op "spec_to_number" []), v2.val]) (choose (v5.val = (m.op "type_bool" [])) (m.op "spec_equal_3" [v2.val, (m.op "spec_to_number" []), v3.val]) (choose (((v4.val = (m.op "type_string" [])) ∨ (v4.val = (m.op "type_number" []))) ∧ (v5.val = (m.op "type_object" []))) (m.op "spec_equal_3" [v2.val, (m.op "spec_to_primitive_auto" []), v3.val]) (choose ((v4.val = (m.op "type_object" [])) ∧ ((v5.val = (m.op "type_string" [])) ∨ (v5.val = (m.op "type_number" [])))) (m.op "spec_equal_3" [v3.val, (m.op "spec_to_primitive_auto" []), v2.val]) (m.op "spec_equal_2" [(m.op "false" [])])))))))))) →
      Family10 m (.expr v0.val v1.val (m.op "spec_equal_1" [v4.val, v5.val, v2.val, v3.val]) v7.val) [(.expr v0.val v1.val v6.val v7.val)]
  | red_spec_equal_2_return (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "bool") :
      Family10 m (.expr v0.val v1.val (m.op "spec_equal_2" [v2.val]) (m.op "out_ter" [v0.val, v2.val])) []
  | red_spec_equal_3_convert_and_recurse (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "(value -> ext_expr)") (v5 : B m "out") (v6 : B m "out") :
      Family10 m (.expr v0.val v1.val (m.op "spec_equal_3" [v2.val, v4.val, v3.val]) v6.val) [(.expr v0.val v1.val (m.op "apply" [v4.val, v3.val]) v5.val), (.expr v0.val v1.val (m.op "spec_equal_4" [v2.val, v5.val]) v6.val)]
  | red_spec_equal_4_recurse (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "value") (v5 : B m "out") :
      Family10 m (.expr v0.val v2.val (m.op "spec_equal_4" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) v5.val) [(.expr v1.val v2.val (m.op "spec_equal" [v3.val, v4.val]) v5.val)]
  | red_expr_binary_op_strict_equal (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "bool") :
      (v4.val = (m.op "strict_equality_test" [v2.val, v3.val])) →
      Family10 m (.expr v0.val v1.val (m.op "expr_binary_op_3" [(m.op "binary_op_strict_equal" []), v2.val, v3.val]) (m.op "out_ter" [v0.val, v4.val])) []
  | red_expr_binary_op_strict_disequal (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "bool") :
      (v4.val = (m.op "negb" [(m.op "strict_equality_test" [v2.val, v3.val])])) →
      Family10 m (.expr v0.val v1.val (m.op "expr_binary_op_3" [(m.op "binary_op_strict_disequal" []), v2.val, v3.val]) (m.op "out_ter" [v0.val, v4.val])) []
  | red_expr_bitwise_op (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "binary_op") (v3 : B m "(int -> int -> int)") (v4 : B m "value") (v5 : B m "value") (v6 : B m "specret int") (v7 : B m "out") :
      (m.holds (m.op "bitwise_op" [v2.val, v3.val])) →
      Family10 m (.expr v0.val v1.val (m.op "expr_binary_op_3" [v2.val, v4.val, v5.val]) v7.val) [(.spec v0.val v1.val (m.op "spec_to_int32" [v4.val]) v6.val), (.expr v0.val v1.val (m.op "expr_bitwise_op_1" [v3.val, v6.val, v5.val]) v7.val)]
  | red_expr_bitwise_op_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "(int -> int -> int)") (v4 : B m "int") (v5 : B m "value") (v6 : B m "specret int") (v7 : B m "out") :
      Family10 m (.expr v0.val v2.val (m.op "expr_bitwise_op_1" [v3.val, (m.op "ret" [v1.val, v4.val]), v5.val]) v7.val) [(.spec v1.val v2.val (m.op "spec_to_int32" [v5.val]) v6.val), (.expr v1.val v2.val (m.op "expr_bitwise_op_2" [v3.val, v4.val, v6.val]) v7.val)]
  | red_expr_bitwise_op_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "(int -> int -> int)") (v4 : B m "int") (v5 : B m "int") (v6 : B m "number") :
      (v6.val = (m.op "JsNumber.of_int" [(m.op "apply" [v3.val, v4.val, v5.val])])) →
      Family10 m (.expr v0.val v2.val (m.op "expr_bitwise_op_2" [v3.val, v4.val, (m.op "ret" [v1.val, v5.val])]) (m.op "out_ter" [v1.val, v6.val])) []
  | red_expr_binary_op_lazy (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "binary_op") (v3 : B m "bool") (v4 : B m "expr") (v5 : B m "expr") (v6 : B m "specret value") (v7 : B m "out") :
      (m.holds (m.op "lazy_op" [v2.val, v3.val])) →
      Family10 m (.expr v0.val v1.val (m.op "expr_binary_op" [v4.val, v2.val, v5.val]) v7.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value" [v4.val]) v6.val), (.expr v0.val v1.val (m.op "expr_lazy_op_1" [v3.val, v6.val, v5.val]) v7.val)]
  | red_expr_lazy_op_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "bool") (v4 : B m "expr") (v5 : B m "value") (v6 : B m "out") (v7 : B m "out") :
      Family10 m (.expr v0.val v2.val (m.op "expr_lazy_op_1" [v3.val, (m.op "ret" [v1.val, v5.val]), v4.val]) v7.val) [(.expr v1.val v2.val (m.op "spec_to_boolean" [v5.val]) v6.val), (.expr v1.val v2.val (m.op "expr_lazy_op_2" [v3.val, v5.val, v6.val, v4.val]) v7.val)]
  | red_expr_lazy_op_2_first (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "bool") (v4 : B m "bool") (v5 : B m "expr") (v6 : B m "value") :
      (v4.val = v3.val) →
      Family10 m (.expr v0.val v2.val (m.op "expr_lazy_op_2" [v3.val, v6.val, (m.op "out_ter" [v1.val, v4.val]), v5.val]) (m.op "out_ter" [v1.val, v6.val])) []
  | red_expr_lazy_op_2_second (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "bool") (v5 : B m "bool") (v6 : B m "expr") (v7 : B m "specret value") (v8 : B m "out") :
      (v5.val ≠ v4.val) →
      Family10 m (.expr v0.val v2.val (m.op "expr_lazy_op_2" [v4.val, v3.val, (m.op "out_ter" [v1.val, v5.val]), v6.val]) v8.val) [(.spec v1.val v2.val (m.op "spec_expr_get_value" [v6.val]) v7.val), (.expr v1.val v2.val (m.op "expr_lazy_op_2_1" [v7.val]) v8.val)]
  | red_expr_lazy_op_2_second_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") :
      Family10 m (.expr v0.val v2.val (m.op "expr_lazy_op_2_1" [(m.op "ret" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_expr_conditional (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "expr") (v3 : B m "expr") (v4 : B m "expr") (v5 : B m "specret value") (v6 : B m "out") :
      Family10 m (.expr v0.val v1.val (m.op "expr_conditional" [v2.val, v3.val, v4.val]) v6.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value_conv" [(m.op "spec_to_boolean" []), v2.val]) v5.val), (.expr v0.val v1.val (m.op "expr_conditional_1" [v5.val, v3.val, v4.val]) v6.val)]
  | red_expr_conditional_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "expr") (v4 : B m "bool") (v5 : B m "expr") (v6 : B m "expr") (v7 : B m "specret value") (v8 : B m "out") :
      (v3.val = (choose (v4.val = (m.op "true" [])) v5.val v6.val)) →
      Family10 m (.expr v0.val v2.val (m.op "expr_conditional_1" [(m.op "vret" [v1.val, v4.val]), v5.val, v6.val]) v8.val) [(.spec v1.val v2.val (m.op "spec_expr_get_value" [v3.val]) v7.val), (.expr v1.val v2.val (m.op "expr_conditional_2" [v7.val]) v8.val)]
  | red_expr_conditional_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") :
      Family10 m (.expr v0.val v2.val (m.op "expr_conditional_2" [(m.op "ret" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_expr_assign (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "option binary_op") (v3 : B m "expr") (v4 : B m "expr") (v5 : B m "out") (v6 : B m "out") :
      Family10 m (.expr v0.val v1.val (m.op "expr_assign" [v3.val, v2.val, v4.val]) v5.val) [(.expr v0.val v1.val v3.val v6.val), (.expr v0.val v1.val (m.op "expr_assign_1" [v6.val, v2.val, v4.val]) v5.val)]
  | red_expr_assign_1_simple (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") (v4 : B m "expr") (v5 : B m "specret value") (v6 : B m "out") :
      Family10 m (.expr v0.val v2.val (m.op "expr_assign_1" [(m.op "out_ter" [v1.val, v3.val]), (m.op "None" []), v4.val]) v6.val) [(.spec v1.val v2.val (m.op "spec_expr_get_value" [v4.val]) v5.val), (.expr v1.val v2.val (m.op "expr_assign_4" [v3.val, v5.val]) v6.val)]
inductive Family11 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_expr_assign_1_compound (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") (v4 : B m "binary_op") (v5 : B m "expr") (v6 : B m "specret value") (v7 : B m "out") :
      Family11 m (.expr v0.val v2.val (m.op "expr_assign_1" [(m.op "out_ter" [v1.val, v3.val]), (m.op "Some" [v4.val]), v5.val]) v7.val) [(.spec v1.val v2.val (m.op "spec_get_value" [v3.val]) v6.val), (.expr v1.val v2.val (m.op "expr_assign_2" [v3.val, v6.val, v4.val, v5.val]) v7.val)]
  | red_expr_assign_2_compound_get_value (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") (v4 : B m "binary_op") (v5 : B m "value") (v6 : B m "expr") (v7 : B m "specret value") (v8 : B m "out") :
      Family11 m (.expr v0.val v2.val (m.op "expr_assign_2" [v3.val, (m.op "ret" [v1.val, v5.val]), v4.val, v6.val]) v8.val) [(.spec v1.val v2.val (m.op "spec_expr_get_value" [v6.val]) v7.val), (.expr v1.val v2.val (m.op "expr_assign_3" [v3.val, v5.val, v4.val, v7.val]) v8.val)]
  | red_expr_assign_3_compound_op (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") (v4 : B m "binary_op") (v5 : B m "value") (v6 : B m "value") (v7 : B m "out") (v8 : B m "out") :
      Family11 m (.expr v0.val v2.val (m.op "expr_assign_3" [v3.val, v5.val, v4.val, (m.op "ret" [v1.val, v6.val])]) v8.val) [(.expr v1.val v2.val (m.op "expr_binary_op_3" [v4.val, v5.val, v6.val]) v7.val), (.expr v1.val v2.val (m.op "expr_assign_3'" [v3.val, v7.val]) v8.val)]
  | red_expr_assign_3' (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "resvalue") (v5 : B m "out") :
      Family11 m (.expr v0.val v2.val (m.op "expr_assign_3'" [v4.val, (m.op "out_ter" [v1.val, v3.val])]) v5.val) [(.expr v1.val v2.val (m.op "expr_assign_4" [v4.val, (m.op "ret" [v1.val, v3.val])]) v5.val)]
  | red_expr_assign_4_put_value (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") (v4 : B m "value") (v5 : B m "out") (v6 : B m "out") :
      Family11 m (.expr v0.val v2.val (m.op "expr_assign_4" [v3.val, (m.op "ret" [v1.val, v4.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_put_value" [v3.val, v4.val]) v5.val), (.expr v1.val v2.val (m.op "expr_assign_5" [v4.val, v5.val]) v6.val)]
  | red_expr_assign_5_return (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") (v4 : B m "value") :
      Family11 m (.expr v0.val v2.val (m.op "expr_assign_5" [v4.val, (m.op "out_ter" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, v4.val])) []
  | red_expr_binary_op_coma (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") :
      Family11 m (.expr v0.val v1.val (m.op "expr_binary_op_3" [(m.op "binary_op_coma" []), v2.val, v3.val]) (m.op "out_ter" [v0.val, v3.val])) []
  | red_spec_returns (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "out") :
      Family11 m (.expr v0.val v1.val (m.op "spec_returns" [v2.val]) v2.val) []
  | red_spec_prim_new_object_bool (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "bool") (v3 : B m "state") (v4 : B m "object_loc") :
      ((m.op "," [v4.val, v3.val]) = (m.op "object_alloc" [v0.val, (m.op "object_with_primitive_value" [(m.op "object_new" [(m.op "prealloc_bool_proto" []), (m.op "\"Boolean\"" [])]), v2.val])])) →
      Family11 m (.expr v0.val v1.val (m.op "spec_prim_new_object" [(m.op "prim_bool" [v2.val])]) (m.op "out_ter" [v3.val, v4.val])) []
  | red_spec_prim_new_object_number (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "number") (v3 : B m "state") (v4 : B m "object_loc") :
      ((m.op "," [v4.val, v3.val]) = (m.op "object_alloc" [v0.val, (m.op "object_with_primitive_value" [(m.op "object_new" [(m.op "prealloc_number_proto" []), (m.op "\"Number\"" [])]), v2.val])])) →
      Family11 m (.expr v0.val v1.val (m.op "spec_prim_new_object" [(m.op "prim_number" [v2.val])]) (m.op "out_ter" [v3.val, v4.val])) []
  | red_spec_prim_new_object_string (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "string") (v3 : B m "state") (v4 : B m "state") (v5 : B m "object_loc") :
      ((m.op "," [v5.val, v3.val]) = (m.op "object_alloc" [v0.val, (m.op "object_with_primitive_value" [(m.op "object_with_get_own_property" [(m.op "object_new" [(m.op "prealloc_string_proto" []), (m.op "\"String\"" [])]), (m.op "builtin_get_own_prop_string" [])]), v2.val])])) →
      (m.holds (m.op "object_set_property" [v3.val, v5.val, (m.op "\"length\"" []), (m.op "attributes_data_intro_constant" [(m.op "JsNumber.of_int" [(m.op "String.length" [v2.val])])]), v4.val])) →
      Family11 m (.expr v0.val v1.val (m.op "spec_prim_new_object" [(m.op "prim_string" [v2.val])]) (m.op "out_ter" [v4.val, v5.val])) []
  | red_spec_to_primitive_pref_prim (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "prim") (v3 : B m "option preftype") :
      Family11 m (.expr v0.val v1.val (m.op "spec_to_primitive" [(m.op "value_prim" [v2.val]), v3.val]) (m.op "out_ter" [v0.val, v2.val])) []
  | red_spec_to_primitive_pref_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "option preftype") (v4 : B m "out") :
      Family11 m (.expr v0.val v1.val (m.op "spec_to_primitive" [(m.op "value_object" [v2.val]), v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_object_default_value" [v2.val, v3.val]) v4.val)]
  | red_spec_to_boolean (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "bool") :
      (v3.val = (m.op "convert_value_to_boolean" [v2.val])) →
      Family11 m (.expr v0.val v1.val (m.op "spec_to_boolean" [v2.val]) (m.op "out_ter" [v0.val, v3.val])) []
  | red_spec_to_number_prim (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "prim") (v3 : B m "number") :
      (v3.val = (m.op "convert_prim_to_number" [v2.val])) →
      Family11 m (.expr v0.val v1.val (m.op "spec_to_number" [(m.op "value_prim" [v2.val])]) (m.op "out_ter" [v0.val, v3.val])) []
  | red_spec_to_number_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "out") (v4 : B m "out") :
      Family11 m (.expr v0.val v1.val (m.op "spec_to_number" [(m.op "value_object" [v2.val])]) v4.val) [(.expr v0.val v1.val (m.op "spec_to_primitive" [(m.op "value_object" [v2.val]), (m.op "Some" [(m.op "preftype_number" [])])]) v3.val), (.expr v0.val v1.val (m.op "spec_to_number_1" [v3.val]) v4.val)]
  | red_spec_to_number_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "prim") (v4 : B m "number") :
      (v4.val = (m.op "convert_prim_to_number" [v3.val])) →
      Family11 m (.expr v0.val v2.val (m.op "spec_to_number_1" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, v4.val])) []
  | red_spec_to_integer (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "out") :
      Family11 m (.expr v0.val v1.val (m.op "spec_to_integer" [v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_to_number" [v2.val]) v3.val), (.expr v0.val v1.val (m.op "spec_to_integer_1" [v3.val]) v4.val)]
  | red_spec_to_integer_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "number") (v4 : B m "number") :
      (v4.val = (m.op "convert_number_to_integer" [v3.val])) →
      Family11 m (.expr v0.val v2.val (m.op "spec_to_integer_1" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, v4.val])) []
  | red_spec_to_string_prim (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "prim") (v3 : B m "string") :
      (v3.val = (m.op "convert_prim_to_string" [v2.val])) →
      Family11 m (.expr v0.val v1.val (m.op "spec_to_string" [(m.op "value_prim" [v2.val])]) (m.op "out_ter" [v0.val, v3.val])) []
  | red_spec_to_string_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "out") (v4 : B m "out") :
      Family11 m (.expr v0.val v1.val (m.op "spec_to_string" [(m.op "value_object" [v2.val])]) v4.val) [(.expr v0.val v1.val (m.op "spec_to_primitive" [(m.op "value_object" [v2.val]), (m.op "Some" [(m.op "preftype_string" [])])]) v3.val), (.expr v0.val v1.val (m.op "spec_to_string_1" [v3.val]) v4.val)]
  | red_spec_to_string_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "prim") (v4 : B m "string") :
      (v4.val = (m.op "convert_prim_to_string" [v3.val])) →
      Family11 m (.expr v0.val v2.val (m.op "spec_to_string_1" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, v4.val])) []
  | red_spec_to_object_undef_or_null (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") :
      ((v2.val = (m.op "prim_undef" [])) ∨ (v2.val = (m.op "prim_null" []))) →
      Family11 m (.expr v0.val v1.val (m.op "spec_to_object" [v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v3.val)]
  | red_spec_to_object_prim (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "prim") (v3 : B m "out") :
      (¬ ((v2.val = (m.op "prim_undef" [])) ∨ (v2.val = (m.op "prim_null" [])))) →
      Family11 m (.expr v0.val v1.val (m.op "spec_to_object" [(m.op "value_prim" [v2.val])]) v3.val) [(.expr v0.val v1.val (m.op "spec_prim_new_object" [v2.val]) v3.val)]
inductive Family12 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_to_object_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") :
      Family12 m (.expr v0.val v1.val (m.op "spec_to_object" [(m.op "value_object" [v2.val])]) (m.op "out_ter" [v0.val, v2.val])) []
  | red_spec_check_object_coercible_undef_or_null (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") :
      ((v2.val = (m.op "prim_undef" [])) ∨ (v2.val = (m.op "prim_null" []))) →
      Family12 m (.expr v0.val v1.val (m.op "spec_check_object_coercible" [v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v3.val)]
  | red_spec_check_object_coercible_return (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") :
      (¬ ((v2.val = (m.op "prim_undef" [])) ∨ (v2.val = (m.op "prim_null" [])))) →
      Family12 m (.expr v0.val v1.val (m.op "spec_check_object_coercible" [v2.val]) (m.op "out_void" [v0.val])) []
  | red_spec_object_get (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "builtin_get") (v5 : B m "out") :
      (m.holds (m.op "object_method" [(m.op "object_get_" []), v0.val, v2.val, v4.val])) →
      Family12 m (.expr v0.val v1.val (m.op "spec_object_get" [v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_object_get_1" [v4.val, v2.val, v2.val, v3.val]) v5.val)]
  | red_spec_object_put (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "value") (v5 : B m "bool") (v6 : B m "builtin_put") (v7 : B m "out") :
      (m.holds (m.op "object_method" [(m.op "object_put_" []), v0.val, v2.val, v6.val])) →
      Family12 m (.expr v0.val v1.val (m.op "spec_object_put" [v2.val, v3.val, v4.val, v5.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_object_put_1" [v6.val, v2.val, v2.val, v3.val, v4.val, v5.val]) v7.val)]
  | red_spec_object_can_put (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "builtin_can_put") (v5 : B m "out") :
      (m.holds (m.op "object_method" [(m.op "object_can_put_" []), v0.val, v2.val, v4.val])) →
      Family12 m (.expr v0.val v1.val (m.op "spec_object_can_put" [v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_object_can_put_1" [v4.val, v2.val, v3.val]) v5.val)]
  | red_spec_object_has_prop (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "builtin_has_prop") (v5 : B m "out") :
      (m.holds (m.op "object_method" [(m.op "object_has_prop_" []), v0.val, v2.val, v4.val])) →
      Family12 m (.expr v0.val v1.val (m.op "spec_object_has_prop" [v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_object_has_prop_1" [v4.val, v2.val, v3.val]) v5.val)]
  | red_spec_object_delete (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "bool") (v5 : B m "builtin_delete") (v6 : B m "out") :
      (m.holds (m.op "object_method" [(m.op "object_delete_" []), v0.val, v2.val, v5.val])) →
      Family12 m (.expr v0.val v1.val (m.op "spec_object_delete" [v2.val, v3.val, v4.val]) v6.val) [(.expr v0.val v1.val (m.op "spec_object_delete_1" [v5.val, v2.val, v3.val, v4.val]) v6.val)]
  | red_spec_object_default_value (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "option preftype") (v4 : B m "builtin_default_value") (v5 : B m "out") :
      (m.holds (m.op "object_method" [(m.op "object_default_value_" []), v0.val, v2.val, v4.val])) →
      Family12 m (.expr v0.val v1.val (m.op "spec_object_default_value" [v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_object_default_value_1" [v4.val, v2.val, v3.val]) v5.val)]
  | red_spec_object_define_own_prop (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "descriptor") (v5 : B m "bool") (v6 : B m "builtin_define_own_prop") (v7 : B m "out") :
      (m.holds (m.op "object_method" [(m.op "object_define_own_prop_" []), v0.val, v2.val, v6.val])) →
      Family12 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop" [v2.val, v3.val, v4.val, v5.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_1" [v6.val, v2.val, v3.val, v4.val, v5.val]) v7.val)]
  | red_spec_object_has_instance (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "builtin_has_instance") (v5 : B m "out") :
      (m.holds (m.op "object_method" [(m.op "object_has_instance_" []), v0.val, v2.val, (m.op "Some" [v4.val])])) →
      Family12 m (.expr v0.val v1.val (m.op "spec_object_has_instance" [v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_object_has_instance_1" [v4.val, v2.val, v3.val]) v5.val)]
  | red_spec_call (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "call") (v4 : B m "value") (v5 : B m "list value") (v6 : B m "out") :
      (m.holds (m.op "object_method" [(m.op "object_call_" []), v0.val, v2.val, (m.op "Some" [v3.val])])) →
      Family12 m (.expr v0.val v1.val (m.op "spec_call" [v2.val, v4.val, v5.val]) v6.val) [(.expr v0.val v1.val (m.op "spec_call_1" [v3.val, v2.val, v4.val, v5.val]) v6.val)]
  | red_spec_constructor (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "construct") (v4 : B m "list value") (v5 : B m "out") :
      (m.holds (m.op "object_method" [(m.op "object_construct_" []), v0.val, v2.val, (m.op "Some" [v3.val])])) →
      Family12 m (.expr v0.val v1.val (m.op "spec_construct" [v2.val, v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_construct_1" [v3.val, v2.val, v4.val]) v5.val)]
  | red_spec_call_1_prealloc (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "prealloc") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "list value") (v6 : B m "out") :
      Family12 m (.expr v0.val v1.val (m.op "spec_call_1" [(m.op "call_prealloc" [v2.val]), v3.val, v4.val, v5.val]) v6.val) [(.expr v0.val v1.val (m.op "spec_call_prealloc" [v2.val, v4.val, v5.val]) v6.val)]
  | red_spec_construct_1_prealloc (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "prealloc") (v3 : B m "object_loc") (v4 : B m "list value") (v5 : B m "out") :
      Family12 m (.expr v0.val v1.val (m.op "spec_construct_1" [(m.op "construct_prealloc" [v2.val]), v3.val, v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_construct_prealloc" [v2.val, v4.val]) v5.val)]
  | red_spec_object_get_1_default (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "specret full_descriptor") (v6 : B m "out") :
      Family12 m (.expr v0.val v1.val (m.op "spec_object_get_1" [(m.op "builtin_get_default" []), v2.val, v3.val, v4.val]) v6.val) [(.spec v0.val v1.val (m.op "spec_object_get_prop" [v3.val, v4.val]) v5.val), (.expr v0.val v1.val (m.op "spec_object_get_2" [v2.val, v5.val]) v6.val)]
  | red_spec_object_get_2_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") :
      Family12 m (.expr v0.val v2.val (m.op "spec_object_get_2" [v3.val, (m.op "dret" [v1.val, (m.op "full_descriptor_undef" [])])]) (m.op "out_ter" [v1.val, (m.op "undef" [])])) []
  | red_spec_object_get_2_data (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "attributes_data") (v5 : B m "value") :
      (v5.val = (m.op "attributes_data_value" [v4.val])) →
      Family12 m (.expr v0.val v2.val (m.op "spec_object_get_2" [v3.val, (m.op "dret" [v1.val, (m.op "attributes_data_of" [v4.val])])]) (m.op "out_ter" [v1.val, v5.val])) []
  | red_spec_object_get_2_accessor (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "attributes_accessor") (v5 : B m "out") :
      Family12 m (.expr v0.val v2.val (m.op "spec_object_get_2" [v3.val, (m.op "dret" [v1.val, (m.op "attributes_accessor_of" [v4.val])])]) v5.val) [(.expr v1.val v2.val (m.op "spec_object_get_3" [v3.val, (m.op "attributes_accessor_get" [v4.val])]) v5.val)]
  | red_spec_object_get_3_accessor_undef (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") :
      Family12 m (.expr v0.val v1.val (m.op "spec_object_get_3" [v2.val, (m.op "undef" [])]) (m.op "out_ter" [v0.val, (m.op "undef" [])])) []
  | red_spec_object_get_3_accessor_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "object_loc") (v4 : B m "out") :
      Family12 m (.expr v0.val v1.val (m.op "spec_object_get_3" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_call" [v3.val, v2.val, (m.op "nil" [])]) v4.val)]
  | red_spec_object_can_put_1_default (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "out") (v5 : B m "specret full_descriptor") :
      Family12 m (.expr v0.val v1.val (m.op "spec_object_can_put_1" [(m.op "builtin_can_put_default" []), v2.val, v3.val]) v4.val) [(.spec v0.val v1.val (m.op "spec_object_get_own_prop" [v2.val, v3.val]) v5.val), (.expr v0.val v1.val (m.op "spec_object_can_put_2" [v2.val, v3.val, v5.val]) v4.val)]
  | red_spec_object_can_put_2_accessor (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "attributes_accessor") (v6 : B m "bool") :
      (v6.val = (choose ((m.op "attributes_accessor_set" [v5.val]) = (m.op "undef" [])) (m.op "false" []) (m.op "true" []))) →
      Family12 m (.expr v1.val v2.val (m.op "spec_object_can_put_2" [v3.val, v4.val, (m.op "dret" [v0.val, (m.op "attributes_accessor_of" [v5.val])])]) (m.op "out_ter" [v0.val, v6.val])) []
  | red_spec_object_can_put_2_data (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "attributes_data") (v6 : B m "bool") :
      (v6.val = (m.op "attributes_data_writable" [v5.val])) →
      Family12 m (.expr v1.val v2.val (m.op "spec_object_can_put_2" [v3.val, v4.val, (m.op "dret" [v0.val, (m.op "attributes_data_of" [v5.val])])]) (m.op "out_ter" [v0.val, v6.val])) []
inductive Family13 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_object_can_put_2_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "out") (v6 : B m "value") :
      (m.holds (m.op "object_proto" [v1.val, v3.val, v6.val])) →
      Family13 m (.expr v0.val v2.val (m.op "spec_object_can_put_2" [v3.val, v4.val, (m.op "ret" [v1.val, (m.op "full_descriptor_undef" [])])]) v5.val) [(.expr v1.val v2.val (m.op "spec_object_can_put_4" [v3.val, v4.val, v6.val]) v5.val)]
  | red_spec_object_can_put_4_null (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "bool") :
      (m.holds (m.op "object_extensible" [v0.val, v2.val, v4.val])) →
      Family13 m (.expr v0.val v1.val (m.op "spec_object_can_put_4" [v2.val, v3.val, (m.op "null" [])]) (m.op "out_ter" [v0.val, v4.val])) []
  | red_spec_object_can_put_4_not_null (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "object_loc") (v5 : B m "specret full_descriptor") (v6 : B m "out") :
      Family13 m (.expr v0.val v1.val (m.op "spec_object_can_put_4" [v2.val, v3.val, v4.val]) v6.val) [(.spec v0.val v1.val (m.op "spec_object_get_prop" [v4.val, v3.val]) v5.val), (.expr v0.val v1.val (m.op "spec_object_can_put_5" [v2.val, v5.val]) v6.val)]
  | red_spec_object_can_put_5_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "bool") :
      (m.holds (m.op "object_extensible" [v1.val, v3.val, v4.val])) →
      Family13 m (.expr v0.val v2.val (m.op "spec_object_can_put_5" [v3.val, (m.op "dret" [v1.val, (m.op "full_descriptor_undef" [])])]) (m.op "out_ter" [v1.val, v4.val])) []
  | red_spec_object_can_put_5_accessor (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "attributes_accessor") (v5 : B m "bool") :
      (v5.val = (choose ((m.op "attributes_accessor_set" [v4.val]) = (m.op "undef" [])) (m.op "false" []) (m.op "true" []))) →
      Family13 m (.expr v0.val v2.val (m.op "spec_object_can_put_5" [v3.val, (m.op "dret" [v1.val, (m.op "attributes_accessor_of" [v4.val])])]) (m.op "out_ter" [v1.val, v5.val])) []
  | red_spec_object_can_put_5_data (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "attributes_data") (v5 : B m "bool") (v6 : B m "out") :
      (m.holds (m.op "object_extensible" [v1.val, v3.val, v5.val])) →
      Family13 m (.expr v0.val v2.val (m.op "spec_object_can_put_5" [v3.val, (m.op "dret" [v1.val, (m.op "attributes_data_of" [v4.val])])]) v6.val) [(.expr v1.val v2.val (m.op "spec_object_can_put_6" [v4.val, v5.val]) v6.val)]
  | red_spec_object_can_put_6_extens_false (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "attributes_data") :
      Family13 m (.expr v0.val v1.val (m.op "spec_object_can_put_6" [v2.val, (m.op "false" [])]) (m.op "out_ter" [v0.val, (m.op "false" [])])) []
  | red_spec_object_can_put_6_extens_true (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "attributes_data") (v3 : B m "bool") :
      (v3.val = (m.op "attributes_data_writable" [v2.val])) →
      Family13 m (.expr v0.val v1.val (m.op "spec_object_can_put_6" [v2.val, (m.op "true" [])]) (m.op "out_ter" [v0.val, v3.val])) []
  | red_spec_object_put_1_default (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "value") (v6 : B m "bool") (v7 : B m "out") (v8 : B m "out") :
      Family13 m (.expr v0.val v1.val (m.op "spec_object_put_1" [(m.op "builtin_put_default" []), v2.val, v3.val, v4.val, v5.val, v6.val]) v8.val) [(.expr v0.val v1.val (m.op "spec_object_can_put" [v3.val, v4.val]) v7.val), (.expr v0.val v1.val (m.op "spec_object_put_2" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val]) v8.val)]
  | red_spec_object_put_2_false (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "object_loc") (v5 : B m "prop_name") (v6 : B m "value") (v7 : B m "bool") (v8 : B m "out") :
      Family13 m (.expr v0.val v2.val (m.op "spec_object_put_2" [v3.val, v4.val, v5.val, v6.val, v7.val, (m.op "out_ter" [v1.val, (m.op "false" [])])]) v8.val) [(.expr v1.val v2.val (m.op "spec_error_or_void" [v7.val, (m.op "native_error_type" [])]) v8.val)]
  | red_spec_object_put_2_true (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "object_loc") (v5 : B m "prop_name") (v6 : B m "value") (v7 : B m "bool") (v8 : B m "out") (v9 : B m "specret full_descriptor") :
      Family13 m (.expr v0.val v2.val (m.op "spec_object_put_2" [v3.val, v4.val, v5.val, v6.val, v7.val, (m.op "out_ter" [v1.val, (m.op "true" [])])]) v8.val) [(.spec v1.val v2.val (m.op "spec_object_get_own_prop" [v4.val, v5.val]) v9.val), (.expr v1.val v2.val (m.op "spec_object_put_3" [v3.val, v4.val, v5.val, v6.val, v7.val, v9.val]) v8.val)]
  | red_spec_object_put_3_data_object (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "object_loc") (v5 : B m "prop_name") (v6 : B m "value") (v7 : B m "bool") (v8 : B m "attributes_data") (v9 : B m "descriptor") (v10 : B m "out") (v11 : B m "out") :
      (v9.val = (m.op "descriptor_intro" [(m.op "Some" [v6.val]), (m.op "None" []), (m.op "None" []), (m.op "None" []), (m.op "None" []), (m.op "None" [])])) →
      Family13 m (.expr v0.val v2.val (m.op "spec_object_put_3" [v3.val, v4.val, v5.val, v6.val, v7.val, (m.op "dret" [v1.val, (m.op "attributes_data_of" [v8.val])])]) v11.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop" [v4.val, v5.val, v9.val, v7.val]) v10.val), (.expr v1.val v2.val (m.op "spec_object_put_5" [v10.val]) v11.val)]
  | red_spec_object_put_3_data_prim (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "prim") (v4 : B m "object_loc") (v5 : B m "prop_name") (v6 : B m "value") (v7 : B m "bool") (v8 : B m "attributes_data") (v9 : B m "out") :
      Family13 m (.expr v0.val v2.val (m.op "spec_object_put_3" [v3.val, v4.val, v5.val, v6.val, v7.val, (m.op "dret" [v1.val, (m.op "attributes_data_of" [v8.val])])]) v9.val) [(.expr v1.val v2.val (m.op "spec_error_or_void" [v7.val, (m.op "native_error_type" [])]) v9.val)]
  | red_spec_object_put_3_not_data (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "object_loc") (v5 : B m "prop_name") (v6 : B m "value") (v7 : B m "bool") (v8 : B m "attributes_accessor") (v9 : B m "specret full_descriptor") (v10 : B m "out") (v11 : B m "full_descriptor") :
      ((v11.val = (m.op "full_descriptor_undef" [])) ∨ (v11.val = (m.op "attributes_accessor_of" [v8.val]))) →
      Family13 m (.expr v0.val v2.val (m.op "spec_object_put_3" [v3.val, v4.val, v5.val, v6.val, v7.val, (m.op "ret" [v1.val, v11.val])]) v10.val) [(.spec v1.val v2.val (m.op "spec_object_get_prop" [v4.val, v5.val]) v9.val), (.expr v1.val v2.val (m.op "spec_object_put_4" [v3.val, v4.val, v5.val, v6.val, v7.val, v9.val]) v10.val)]
  | red_spec_object_put_4_accessor (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "object_loc") (v5 : B m "value") (v6 : B m "object_loc") (v7 : B m "prop_name") (v8 : B m "value") (v9 : B m "bool") (v10 : B m "attributes_accessor") (v11 : B m "out") (v12 : B m "out") :
      (v3.val = (m.op "attributes_accessor_set" [v10.val])) →
      (v3.val ≠ (m.op "undef" [])) →
      (v3.val = (m.op "value_object" [v4.val])) →
      Family13 m (.expr v0.val v2.val (m.op "spec_object_put_4" [v5.val, v6.val, v7.val, v8.val, v9.val, (m.op "dret" [v1.val, (m.op "attributes_accessor_of" [v10.val])])]) v12.val) [(.expr v1.val v2.val (m.op "spec_call" [v4.val, v5.val, (m.op "::" [v8.val, (m.op "nil" [])])]) v11.val), (.expr v1.val v2.val (m.op "spec_object_put_5" [v11.val]) v12.val)]
  | red_spec_object_put_4_not_accessor_object (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "full_descriptor") (v4 : B m "object_loc") (v5 : B m "object_loc") (v6 : B m "prop_name") (v7 : B m "value") (v8 : B m "bool") (v9 : B m "attributes_data") (v10 : B m "descriptor") (v11 : B m "out") (v12 : B m "out") :
      ((v3.val = (m.op "full_descriptor_undef" [])) ∨ (v3.val = (m.op "attributes_data_of" [v9.val]))) →
      (v10.val = (m.op "descriptor_intro_data" [v7.val, (m.op "true" []), (m.op "true" []), (m.op "true" [])])) →
      Family13 m (.expr v0.val v2.val (m.op "spec_object_put_4" [v4.val, v5.val, v6.val, v7.val, v8.val, (m.op "dret" [v1.val, v3.val])]) v12.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop" [v5.val, v6.val, v10.val, v8.val]) v11.val), (.expr v1.val v2.val (m.op "spec_object_put_5" [v11.val]) v12.val)]
  | red_spec_object_put_4_not_accessor_prim (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "prim") (v4 : B m "full_descriptor") (v5 : B m "object_loc") (v6 : B m "prop_name") (v7 : B m "value") (v8 : B m "bool") (v9 : B m "attributes_data") (v10 : B m "out") :
      ((v4.val = (m.op "full_descriptor_undef" [])) ∨ (v4.val = (m.op "attributes_data_of" [v9.val]))) →
      Family13 m (.expr v0.val v2.val (m.op "spec_object_put_4" [v3.val, v5.val, v6.val, v7.val, v8.val, (m.op "dret" [v1.val, v4.val])]) v10.val) [(.expr v1.val v2.val (m.op "spec_error_or_void" [v8.val, (m.op "native_error_type" [])]) v10.val)]
  | red_spec_object_put_5_return (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") :
      Family13 m (.expr v0.val v2.val (m.op "spec_object_put_5" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "out_void" [v1.val])) []
  | red_spec_object_has_prop_1_default (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "specret full_descriptor") (v5 : B m "out") :
      Family13 m (.expr v0.val v1.val (m.op "spec_object_has_prop_1" [(m.op "builtin_has_prop_default" []), v2.val, v3.val]) v5.val) [(.spec v0.val v1.val (m.op "spec_object_get_prop" [v2.val, v3.val]) v4.val), (.expr v0.val v1.val (m.op "spec_object_has_prop_2" [v4.val]) v5.val)]
  | red_spec_object_has_prop_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "full_descriptor") (v4 : B m "bool") :
      (v4.val = (choose (v3.val = (m.op "full_descriptor_undef" [])) (m.op "false" []) (m.op "true" []))) →
      Family13 m (.expr v0.val v2.val (m.op "spec_object_has_prop_2" [(m.op "ret" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, v4.val])) []
  | red_spec_object_delete_1_default (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "bool") (v5 : B m "out") (v6 : B m "specret full_descriptor") :
      Family13 m (.expr v0.val v1.val (m.op "spec_object_delete_1" [(m.op "builtin_delete_default" []), v2.val, v3.val, v4.val]) v5.val) [(.spec v0.val v1.val (m.op "spec_object_get_own_prop" [v2.val, v3.val]) v6.val), (.expr v0.val v1.val (m.op "spec_object_delete_2" [v2.val, v3.val, v4.val, v6.val]) v5.val)]
  | red_spec_object_delete_2_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "bool") :
      Family13 m (.expr v0.val v2.val (m.op "spec_object_delete_2" [v3.val, v4.val, v5.val, (m.op "ret" [v1.val, (m.op "full_descriptor_undef" [])])]) (m.op "out_ter" [v1.val, (m.op "true" [])])) []
  | red_spec_object_delete_2_some_configurable (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "bool") (v6 : B m "attributes") (v7 : B m "state") :
      ((m.op "attributes_configurable" [v6.val]) = (m.op "true" [])) →
      (m.holds (m.op "object_rem_property" [v1.val, v3.val, v4.val, v7.val])) →
      Family13 m (.expr v0.val v2.val (m.op "spec_object_delete_2" [v3.val, v4.val, v5.val, (m.op "ret" [v1.val, (m.op "full_descriptor_some" [v6.val])])]) (m.op "out_ter" [v7.val, (m.op "true" [])])) []
  | red_spec_object_delete_3_some_non_configurable (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "bool") (v6 : B m "attributes") (v7 : B m "out") :
      ((m.op "attributes_configurable" [v6.val]) = (m.op "false" [])) →
      Family13 m (.expr v0.val v2.val (m.op "spec_object_delete_2" [v3.val, v4.val, v5.val, (m.op "ret" [v1.val, (m.op "full_descriptor_some" [v6.val])])]) v7.val) [(.expr v1.val v2.val (m.op "spec_error_or_cst" [v5.val, (m.op "native_error_type" []), (m.op "false" [])]) v7.val)]
inductive Family14 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_object_default_value_1_default (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "option preftype") (v4 : B m "preftype") (v5 : B m "out") :
      (v4.val = (m.op "unsome_default" [(m.op "preftype_number" []), v3.val])) →
      Family14 m (.expr v0.val v1.val (m.op "spec_object_default_value_1" [(m.op "builtin_default_value_default" []), v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_object_default_value_2" [v2.val, v4.val, (m.op "other_preftypes" [v4.val])]) v5.val)]
  | red_spec_object_default_value_2 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "preftype") (v4 : B m "preftype") (v5 : B m "out") :
      Family14 m (.expr v0.val v1.val (m.op "spec_object_default_value_2" [v2.val, v3.val, v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_object_default_value_sub_1" [v2.val, (m.op "method_of_preftype" [v3.val]), (m.op "spec_object_default_value_3" [v2.val, v4.val])]) v5.val)]
  | red_spec_object_default_value_3 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "preftype") (v4 : B m "out") :
      Family14 m (.expr v0.val v1.val (m.op "spec_object_default_value_3" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_object_default_value_sub_1" [v2.val, (m.op "method_of_preftype" [v3.val]), (m.op "spec_object_default_value_4" [])]) v4.val)]
  | red_spec_object_default_value_4 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "out") :
      Family14 m (.expr v0.val v1.val (m.op "spec_object_default_value_4" []) v2.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v2.val)]
  | red_spec_object_default_value_sub_1 (v0 : B m "out") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "ext_expr") (v6 : B m "out") :
      Family14 m (.expr v1.val v2.val (m.op "spec_object_default_value_sub_1" [v3.val, v4.val, v5.val]) v6.val) [(.expr v1.val v2.val (m.op "spec_object_get" [v3.val, v4.val]) v0.val), (.expr v1.val v2.val (m.op "spec_object_default_value_sub_2" [v3.val, v0.val, v5.val]) v6.val)]
  | red_spec_object_default_value_sub_2_not_callable (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "ext_expr") (v6 : B m "out") :
      (m.holds (m.op "callable" [v1.val, v4.val, (m.op "None" [])])) →
      Family14 m (.expr v0.val v2.val (m.op "spec_object_default_value_sub_2" [v3.val, (m.op "out_ter" [v1.val, v4.val]), v5.val]) v6.val) [(.expr v1.val v2.val v5.val v6.val)]
  | red_spec_object_default_value_sub_2_callable (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "object_loc") (v5 : B m "value") (v6 : B m "ext_expr") (v7 : B m "out") (v8 : B m "call") (v9 : B m "out") :
      (m.holds (m.op "callable" [v1.val, v5.val, (m.op "Some" [v8.val])])) →
      (v5.val = (m.op "value_object" [v3.val])) →
      Family14 m (.expr v0.val v2.val (m.op "spec_object_default_value_sub_2" [v4.val, (m.op "out_ter" [v1.val, v5.val]), v6.val]) v7.val) [(.expr v1.val v2.val (m.op "spec_call" [v3.val, v4.val, (m.op "nil" [])]) v9.val), (.expr v1.val v2.val (m.op "spec_object_default_value_sub_3" [v9.val, v6.val]) v7.val)]
  | red_spec_object_default_value_sub_3_prim (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "ext_expr") (v4 : B m "prim") :
      Family14 m (.expr v0.val v2.val (m.op "spec_object_default_value_sub_3" [(m.op "out_ter" [v1.val, v4.val]), v3.val]) (m.op "out_ter" [v1.val, v4.val])) []
  | red_spec_object_default_value_sub_3_object (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "ext_expr") (v5 : B m "out") :
      Family14 m (.expr v0.val v2.val (m.op "spec_object_default_value_sub_3" [(m.op "out_ter" [v1.val, (m.op "value_object" [v3.val])]), v4.val]) v5.val) [(.expr v1.val v2.val v4.val v5.val)]
  | red_spec_object_define_own_prop_1_default (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "descriptor") (v5 : B m "bool") (v6 : B m "out") (v7 : B m "specret full_descriptor") :
      Family14 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_1" [(m.op "builtin_define_own_prop_default" []), v2.val, v3.val, v4.val, v5.val]) v6.val) [(.spec v0.val v1.val (m.op "spec_object_get_own_prop" [v2.val, v3.val]) v7.val), (.expr v0.val v1.val (m.op "spec_object_define_own_prop_2" [v2.val, v3.val, v4.val, v5.val, v7.val]) v6.val)]
  | red_spec_object_define_own_prop_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "full_descriptor") (v8 : B m "bool") (v9 : B m "out") :
      (m.holds (m.op "object_extensible" [v1.val, v3.val, v8.val])) →
      Family14 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_2" [v3.val, v4.val, v5.val, v6.val, (m.op "ret" [v1.val, v7.val])]) v9.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop_3" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val]) v9.val)]
  | red_spec_object_define_own_prop_3_undef_false (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "descriptor") (v5 : B m "bool") (v6 : B m "out") :
      Family14 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_3" [v2.val, v3.val, v4.val, v5.val, (m.op "full_descriptor_undef" []), (m.op "false" [])]) v6.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_reject" [v5.val]) v6.val)]
  | red_spec_object_define_own_prop_3_undef_true (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "descriptor") (v5 : B m "bool") (v6 : B m "attributes") (v7 : B m "state") :
      (v6.val = (choose ((m.holds (m.op "descriptor_is_generic" [v4.val])) ∨ (m.holds (m.op "descriptor_is_data" [v4.val]))) (m.op "attributes_data_of_descriptor" [v4.val]) (m.op "attributes_accessor_of_descriptor" [v4.val]))) →
      (m.holds (m.op "object_set_property" [v0.val, v2.val, v3.val, v6.val, v7.val])) →
      Family14 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_3" [v2.val, v3.val, v4.val, v5.val, (m.op "full_descriptor_undef" []), (m.op "true" [])]) (m.op "out_ter" [v7.val, (m.op "true" [])])) []
  | red_spec_object_define_own_prop_3_includes (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "attributes") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "bool") :
      (m.holds (m.op "descriptor_contains" [v4.val, v5.val])) →
      Family14 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_3" [v2.val, v3.val, v5.val, v6.val, (m.op "full_descriptor_some" [v4.val]), v7.val]) (m.op "out_ter" [v0.val, (m.op "true" [])])) []
  | red_spec_object_define_own_prop_3_not_include (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "attributes") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "out") (v8 : B m "bool") :
      (¬ (m.holds (m.op "descriptor_contains" [v4.val, v5.val]))) →
      Family14 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_3" [v2.val, v3.val, v5.val, v6.val, (m.op "full_descriptor_some" [v4.val]), v8.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_4" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_spec_object_define_own_prop_4_reject (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "attributes") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "out") :
      (m.holds (m.op "attributes_change_enumerable_on_non_configurable" [v4.val, v5.val])) →
      Family14 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_4" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_reject" [v6.val]) v7.val)]
  | red_spec_object_define_own_prop_4_not_reject (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "attributes") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "out") :
      (¬ (m.holds (m.op "attributes_change_enumerable_on_non_configurable" [v4.val, v5.val]))) →
      Family14 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_4" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_5" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_spec_object_define_own_prop_5_generic (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "attributes") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "out") :
      (m.holds (m.op "descriptor_is_generic" [v5.val])) →
      Family14 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_5" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_write" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_spec_object_define_own_prop_5_a (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "attributes") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "out") :
      ((m.op "attributes_is_data" [v4.val]) ≠ (m.op "descriptor_is_data" [v5.val])) →
      Family14 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_5" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_6a" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_spec_object_define_own_prop_6a_reject (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "attributes") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "out") :
      ((m.op "attributes_configurable" [v4.val]) = (m.op "false" [])) →
      Family14 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_6a" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_reject" [v6.val]) v7.val)]
  | red_spec_object_define_own_prop_6a_accept (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "attributes") (v6 : B m "attributes") (v7 : B m "descriptor") (v8 : B m "bool") (v9 : B m "out") :
      ((m.op "attributes_configurable" [v5.val]) = (m.op "true" [])) →
      ((∃ (local0 : B m "attributes_data"), ((v5.val = (m.op "attributes_data_of" [local0.val])) ∧ (v6.val = (m.op "attributes_accessor_of_attributes_data" [local0.val])))) ∨ (∃ (local0 : B m "attributes_accessor"), ((v5.val = (m.op "attributes_accessor_of" [local0.val])) ∧ (v6.val = (m.op "attributes_data_of_attributes_accessor" [local0.val]))))) →
      (m.holds (m.op "object_set_property" [v0.val, v3.val, v4.val, v6.val, v1.val])) →
      Family14 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_6a" [v3.val, v4.val, v5.val, v7.val, v8.val]) v9.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop_write" [v3.val, v4.val, v6.val, v7.val, v8.val]) v9.val)]
  | red_spec_object_define_own_prop_5_b (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "attributes_data") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "out") :
      (m.holds (m.op "descriptor_is_data" [v5.val])) →
      Family14 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_5" [v2.val, v3.val, (m.op "attributes_data_of" [v4.val]), v5.val, v6.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_6b" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_spec_object_define_own_prop_6b_false_reject (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "attributes_data") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "out") :
      (m.holds (m.op "attributes_change_data_on_non_configurable" [v4.val, v5.val])) →
      Family14 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_6b" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_reject" [v6.val]) v7.val)]
  | red_spec_object_define_own_prop_6b_false_accept (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "attributes_data") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "out") :
      (¬ (m.holds (m.op "attributes_change_data_on_non_configurable" [v4.val, v5.val]))) →
      Family14 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_6b" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_write" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val)]
inductive Family15 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_object_define_own_prop_5_c (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "attributes_accessor") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "out") :
      (m.holds (m.op "descriptor_is_accessor" [v5.val])) →
      Family15 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_5" [v2.val, v3.val, (m.op "attributes_accessor_of" [v4.val]), v5.val, v6.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_6c" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_spec_object_define_own_prop_6c_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "attributes_accessor") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "out") :
      (m.holds (m.op "attributes_change_accessor_on_non_configurable" [v4.val, v5.val])) →
      Family15 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_6c" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_reject" [v6.val]) v7.val)]
  | red_spec_object_define_own_prop_6c_2 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "attributes_accessor") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "out") :
      (¬ (m.holds (m.op "attributes_change_accessor_on_non_configurable" [v4.val, v5.val]))) →
      Family15 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_6c" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_write" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_spec_object_define_own_prop_write (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "attributes") (v6 : B m "descriptor") (v7 : B m "bool") (v8 : B m "attributes") :
      (v8.val = (m.op "attributes_update" [v5.val, v6.val])) →
      (m.holds (m.op "object_set_property" [v0.val, v3.val, v4.val, v8.val, v1.val])) →
      Family15 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_write" [v3.val, v4.val, v5.val, v6.val, v7.val]) (m.op "out_ter" [v1.val, (m.op "true" [])])) []
  | red_spec_object_define_own_prop_reject (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "bool") (v3 : B m "out") :
      Family15 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_reject" [v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_error_or_cst" [v2.val, (m.op "native_error_type" []), (m.op "false" [])]) v3.val)]
  | red_spec_object_define_own_prop_array_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "descriptor") (v4 : B m "prop_name") (v5 : B m "bool") (v6 : B m "out") (v7 : B m "specret full_descriptor") :
      Family15 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_1" [(m.op "builtin_define_own_prop_array" []), v2.val, v4.val, v3.val, v5.val]) v6.val) [(.spec v0.val v1.val (m.op "spec_object_get_own_prop" [v2.val, (m.op "\"length\"" [])]) v7.val), (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_2" [v2.val, v4.val, v3.val, v5.val, v7.val]) v6.val)]
  | red_spec_object_define_own_prop_array_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "descriptor") (v5 : B m "prop_name") (v6 : B m "bool") (v7 : B m "out") (v8 : B m "attributes_data") (v9 : B m "value") :
      (v9.val = (m.op "attributes_data_value" [v8.val])) →
      Family15 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_array_2" [v3.val, v5.val, v4.val, v6.val, (m.op "specret_val" [v1.val, (m.op "full_descriptor_some" [(m.op "attributes_data_of" [v8.val])])])]) v7.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop_array_2_1" [v3.val, v5.val, v4.val, v6.val, v8.val, v9.val]) v7.val)]
  | red_spec_object_define_own_prop_array_2_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "descriptor") (v4 : B m "prop_name") (v5 : B m "bool") (v6 : B m "value") (v7 : B m "prim") (v8 : B m "specret int") (v9 : B m "out") (v10 : B m "attributes_data") :
      (v6.val = (m.op "value_prim" [v7.val])) →
      Family15 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_2_1" [v2.val, v4.val, v3.val, v5.val, v10.val, v6.val]) v9.val) [(.spec v0.val v1.val (m.op "spec_to_uint32" [v6.val]) v8.val), (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_branch_3_4" [v2.val, v4.val, v3.val, v5.val, v10.val, v8.val]) v9.val)]
  | red_spec_object_define_own_prop_array_branch_3_4_3 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "descriptor") (v4 : B m "bool") (v5 : B m "int") (v6 : B m "out") (v7 : B m "attributes_data") :
      Family15 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_branch_3_4" [v2.val, (m.op "\"length\"" []), v3.val, v4.val, v7.val, (m.op "ret" [v0.val, v5.val])]) v6.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3" [v2.val, v3.val, v4.val, v7.val, v5.val]) v6.val)]
  | red_spec_object_define_own_prop_array_branch_3_4_4 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "descriptor") (v5 : B m "bool") (v6 : B m "int") (v7 : B m "out") (v8 : B m "attributes_data") :
      (v3.val ≠ (m.op "\"length\"" [])) →
      Family15 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_branch_3_4" [v2.val, v3.val, v4.val, v5.val, v8.val, (m.op "ret" [v0.val, v6.val])]) v7.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_branch_4_5" [v2.val, v3.val, v4.val, v5.val, v8.val, v6.val]) v7.val)]
  | red_spec_object_define_own_prop_array_branch_4_5 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "descriptor") (v5 : B m "bool") (v6 : B m "int") (v7 : B m "attributes_data") (v8 : B m "out") (v9 : B m "specret int") :
      Family15 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_branch_4_5" [v2.val, v3.val, v4.val, v5.val, v7.val, v6.val]) v8.val) [(.spec v0.val v1.val (m.op "spec_to_uint32" [v3.val]) v9.val), (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_branch_4_5_a" [v2.val, v3.val, v9.val, v4.val, v5.val, v7.val, v6.val]) v8.val)]
  | red_spec_object_define_own_prop_array_branch_4_5_a (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "int") (v6 : B m "out") (v7 : B m "descriptor") (v8 : B m "bool") (v9 : B m "int") (v10 : B m "attributes_data") (v11 : B m "out") :
      Family15 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_array_branch_4_5_a" [v3.val, v4.val, (m.op "ret" [v1.val, v5.val]), v7.val, v8.val, v10.val, v9.val]) v11.val) [(.expr v1.val v2.val (m.op "spec_to_string" [(m.op "JsNumber.of_int" [v5.val])]) v6.val), (.expr v1.val v2.val (m.op "spec_object_define_own_prop_array_branch_4_5_b" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, v10.val, v9.val]) v11.val)]
  | red_spec_object_define_own_prop_array_branch_4_5_b_4 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "int") (v6 : B m "string") (v7 : B m "descriptor") (v8 : B m "bool") (v9 : B m "attributes_data") (v10 : B m "int") (v11 : B m "out") :
      ((v4.val = v6.val) ∧ (v5.val ≠ (m.op "%Z" [(m.op "4294967295" [])]))) →
      Family15 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_array_branch_4_5_b" [v3.val, v4.val, v5.val, (m.op "out_ter" [v1.val, v6.val]), v7.val, v8.val, v9.val, v10.val]) v11.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop_array_4a" [v3.val, v4.val, v7.val, v8.val, v9.val, v10.val]) v11.val)]
  | red_spec_object_define_own_prop_array_branch_4_5_b_5 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "int") (v6 : B m "string") (v7 : B m "descriptor") (v8 : B m "bool") (v9 : B m "attributes_data") (v10 : B m "int") (v11 : B m "out") :
      (¬ ((v4.val = v6.val) ∧ (v5.val ≠ (m.op "%Z" [(m.op "4294967295" [])])))) →
      Family15 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_array_branch_4_5_b" [v3.val, v4.val, v5.val, (m.op "out_ter" [v1.val, v6.val]), v7.val, v8.val, v9.val, v10.val]) v11.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop_array_5" [v3.val, v4.val, v7.val, v8.val]) v11.val)]
  | red_spec_object_define_own_prop_array_4a (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "descriptor") (v5 : B m "bool") (v6 : B m "attributes_data") (v7 : B m "int") (v8 : B m "specret int") (v9 : B m "out") :
      Family15 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_4a" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val]) v9.val) [(.spec v0.val v1.val (m.op "spec_to_uint32" [v3.val]) v8.val), (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_4b" [v2.val, v3.val, v8.val, v4.val, v5.val, v6.val, v7.val]) v9.val)]
  | red_spec_object_define_own_prop_array_4b (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "int") (v6 : B m "descriptor") (v7 : B m "bool") (v8 : B m "attributes_data") (v9 : B m "int") (v10 : B m "out") :
      ((m.holds (m.op "<=" [v9.val, v5.val])) ∧ (¬ (m.holds (m.op "attributes_data_writable" [v8.val])))) →
      Family15 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_array_4b" [v3.val, v4.val, (m.op "ret" [v1.val, v5.val]), v6.val, v7.val, v8.val, v9.val]) v10.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop_reject" [v7.val]) v10.val)]
  | red_spec_object_define_own_prop_array_4c (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "int") (v6 : B m "descriptor") (v7 : B m "bool") (v8 : B m "attributes_data") (v9 : B m "int") (v10 : B m "out") (v11 : B m "out") :
      (¬ ((m.holds (m.op "<=" [v9.val, v5.val])) ∧ (¬ (m.holds (m.op "attributes_data_writable" [v8.val]))))) →
      Family15 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_array_4b" [v3.val, v4.val, (m.op "ret" [v1.val, v5.val]), v6.val, v7.val, v8.val, v9.val]) v11.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop_1" [(m.op "builtin_define_own_prop_default" []), v3.val, v4.val, v6.val, (m.op "false" [])]) v10.val), (.expr v1.val v2.val (m.op "spec_object_define_own_prop_array_4c" [v3.val, v5.val, v6.val, v7.val, v9.val, v8.val, v10.val]) v11.val)]
  | red_spec_object_define_own_prop_array_4c_d (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "int") (v8 : B m "attributes_data") (v9 : B m "out") :
      Family15 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_array_4c" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, (m.op "out_ter" [v1.val, (m.op "false" [])])]) v9.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop_reject" [v6.val]) v9.val)]
  | red_spec_object_define_own_prop_array_4c_e (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "descriptor") (v6 : B m "descriptor") (v7 : B m "bool") (v8 : B m "int") (v9 : B m "attributes_data") (v10 : B m "out") :
      (m.holds (m.op "<=" [v8.val, v4.val])) →
      (v6.val = (m.op "descriptor_with_value" [v9.val, (m.op "Some" [(m.op "value_prim" [(m.op "JsNumber.of_int" [(m.op "+" [v4.val, (m.op "1" [])])])])])])) →
      Family15 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_array_4c" [v3.val, v4.val, v5.val, v7.val, v8.val, v9.val, (m.op "out_ter" [v1.val, (m.op "true" [])])]) v10.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop_1" [(m.op "builtin_define_own_prop_default" []), v3.val, (m.op "\"length\"" []), v6.val, (m.op "false" [])]) v10.val)]
  | red_spec_object_define_own_prop_array_4f (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "int") (v8 : B m "attributes_data") :
      (¬ (m.holds (m.op "<=" [v7.val, v4.val]))) →
      Family15 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_array_4c" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, (m.op "out_ter" [v1.val, (m.op "true" [])])]) (m.op "out_ter" [v1.val, (m.op "true" [])])) []
  | red_spec_object_define_own_prop_array_5 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "descriptor") (v5 : B m "bool") (v6 : B m "out") :
      Family15 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_5" [v2.val, v3.val, v4.val, v5.val]) v6.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_1" [(m.op "builtin_define_own_prop_default" []), v2.val, v3.val, v4.val, v5.val]) v6.val)]
  | red_spec_object_define_own_prop_array_3_3a (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "descriptor") (v4 : B m "bool") (v5 : B m "int") (v6 : B m "out") (v7 : B m "attributes_data") :
      ((m.op "descriptor_value" [v3.val]) = (m.op "None" [])) →
      Family15 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3" [v2.val, v3.val, v4.val, v7.val, v5.val]) v6.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_1" [(m.op "builtin_define_own_prop_default" []), v2.val, (m.op "\"length\"" []), v3.val, v4.val]) v6.val)]
  | red_spec_object_define_own_prop_array_3_3c (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "specret int") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "attributes_data") (v8 : B m "int") (v9 : B m "out") :
      ((m.op "descriptor_value" [v5.val]) = (m.op "Some" [v3.val])) →
      Family15 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3" [v2.val, v5.val, v6.val, v7.val, v8.val]) v9.val) [(.spec v0.val v1.val (m.op "spec_to_uint32" [v3.val]) v4.val), (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3c" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val, v8.val]) v9.val)]
  | red_spec_object_define_own_prop_array_3c (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "int") (v6 : B m "descriptor") (v7 : B m "bool") (v8 : B m "attributes_data") (v9 : B m "int") (v10 : B m "out") (v11 : B m "out") :
      Family15 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_array_3c" [v3.val, v4.val, (m.op "ret" [v1.val, v5.val]), v6.val, v7.val, v8.val, v9.val]) v10.val) [(.expr v1.val v2.val (m.op "spec_to_number" [v4.val]) v11.val), (.expr v1.val v2.val (m.op "spec_object_define_own_prop_array_3d_e" [v3.val, v11.val, v5.val, v6.val, v7.val, v8.val, v9.val]) v10.val)]
inductive Family16 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_object_define_own_prop_array_3d (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "number") (v6 : B m "descriptor") (v7 : B m "bool") (v8 : B m "attributes_data") (v9 : B m "int") (v10 : B m "out") :
      ((m.op "JsNumber.of_int" [v4.val]) ≠ v5.val) →
      Family16 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_array_3d_e" [v3.val, (m.op "out_ter" [v1.val, v5.val]), v4.val, v6.val, v7.val, v8.val, v9.val]) v10.val) [(.expr v1.val v2.val (m.op "spec_error" [(m.op "native_error_range" [])]) v10.val)]
  | red_spec_object_define_own_prop_array_3e (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "number") (v6 : B m "descriptor") (v7 : B m "bool") (v8 : B m "attributes_data") (v9 : B m "int") (v10 : B m "descriptor") (v11 : B m "out") :
      ((m.op "JsNumber.of_int" [v4.val]) = v5.val) →
      (v6.val = (m.op "descriptor_with_value" [v10.val, (m.op "Some" [(m.op "value_prim" [(m.op "prim_number" [(m.op "JsNumber.of_int" [v4.val])])])])])) →
      Family16 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_array_3d_e" [v3.val, (m.op "out_ter" [v1.val, v5.val]), v4.val, v10.val, v7.val, v8.val, v9.val]) v11.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop_array_3f_g" [v3.val, v4.val, v9.val, v6.val, v7.val, v8.val]) v11.val)]
  | red_spec_object_define_own_prop_array_3f (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") (v4 : B m "int") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "attributes_data") (v8 : B m "out") :
      (m.holds (m.op "<=" [v3.val, v4.val])) →
      Family16 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3f_g" [v2.val, v4.val, v3.val, v5.val, v6.val, v7.val]) v8.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_1" [(m.op "builtin_define_own_prop_default" []), v2.val, (m.op "\"length\"" []), v5.val, v6.val]) v8.val)]
  | red_spec_object_define_own_prop_array_3g (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") (v4 : B m "int") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "attributes_data") (v8 : B m "out") :
      (¬ (m.holds (m.op "attributes_data_writable" [v7.val]))) →
      Family16 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3f_g" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val]) v8.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_reject" [v6.val]) v8.val)]
  | red_spec_object_define_own_prop_array_3g_to_h (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") (v4 : B m "int") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "attributes_data") (v8 : B m "out") :
      (m.holds (m.op "attributes_data_writable" [v7.val])) →
      Family16 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3f_g" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val]) v8.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3h_i" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val]) v8.val)]
  | red_spec_object_define_own_prop_array_3h (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") (v4 : B m "int") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "attributes_data") (v8 : B m "out") :
      (((m.op "descriptor_writable" [v5.val]) = (m.op "None" [])) ∨ ((m.op "descriptor_writable" [v5.val]) = (m.op "Some" [(m.op "true" [])]))) →
      Family16 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3h_i" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val]) v8.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3j" [v2.val, v3.val, v4.val, v5.val, (m.op "true" []), v6.val, v7.val]) v8.val)]
  | red_spec_object_define_own_prop_array_3i (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") (v4 : B m "int") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "attributes_data") (v8 : B m "out") :
      ((m.op "descriptor_writable" [v5.val]) = (m.op "Some" [(m.op "false" [])])) →
      Family16 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3h_i" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val]) v8.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3j" [v2.val, v3.val, v4.val, (m.op "descriptor_with_writable" [v5.val, (m.op "Some" [(m.op "true" [])])]), (m.op "false" []), v6.val, v7.val]) v8.val)]
  | red_spec_object_define_own_prop_array_3j (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") (v4 : B m "int") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "bool") (v8 : B m "attributes_data") (v9 : B m "out") (v10 : B m "out") :
      Family16 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3j" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val, v8.val]) v10.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_1" [(m.op "builtin_define_own_prop_default" []), v2.val, (m.op "\"length\"" []), v5.val, v7.val]) v9.val), (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3k_l" [v2.val, v9.val, v3.val, v4.val, v5.val, v6.val, v7.val, v8.val]) v10.val)]
  | red_spec_object_define_own_prop_array_3k (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "int") (v6 : B m "descriptor") (v7 : B m "bool") (v8 : B m "bool") (v9 : B m "attributes_data") :
      Family16 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_array_3k_l" [v3.val, (m.op "out_ter" [v1.val, (m.op "false" [])]), v4.val, v5.val, v6.val, v7.val, v8.val, v9.val]) (m.op "out_ter" [v1.val, (m.op "false" [])])) []
  | red_spec_object_define_own_prop_array_to_3l (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "int") (v6 : B m "descriptor") (v7 : B m "bool") (v8 : B m "bool") (v9 : B m "attributes_data") (v10 : B m "out") :
      Family16 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_array_3k_l" [v3.val, (m.op "out_ter" [v1.val, (m.op "true" [])]), v4.val, v5.val, v6.val, v7.val, v8.val, v9.val]) v10.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop_array_3l" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val]) v10.val)]
  | red_spec_object_define_own_prop_array_3l_condition_true (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") (v4 : B m "int") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "bool") (v8 : B m "out") :
      (m.holds (m.op "<" [v3.val, v4.val])) →
      Family16 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3l" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val]) v8.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3l_ii" [v2.val, v3.val, (m.op "-" [v4.val, (m.op "1" [])]), v5.val, v6.val, v7.val]) v8.val)]
  | red_spec_object_define_own_prop_array_3l_ii (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") (v4 : B m "int") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "bool") (v8 : B m "out") (v9 : B m "out") :
      Family16 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3l_ii" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val]) v9.val) [(.expr v0.val v1.val (m.op "spec_to_string" [(m.op "value_prim" [(m.op "JsNumber.of_int" [v4.val])])]) v8.val), (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3l_ii_1" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val, v8.val]) v9.val)]
  | red_spec_object_define_own_prop_array_3l_ii_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "int") (v6 : B m "int") (v7 : B m "descriptor") (v8 : B m "bool") (v9 : B m "bool") (v10 : B m "out") (v11 : B m "out") :
      Family16 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_array_3l_ii_1" [v3.val, v5.val, v6.val, v7.val, v8.val, v9.val, (m.op "out_ter" [v1.val, v4.val])]) v11.val) [(.expr v1.val v2.val (m.op "spec_object_delete" [v3.val, v4.val, (m.op "false" [])]) v10.val), (.expr v1.val v2.val (m.op "spec_object_define_own_prop_array_3l_ii_2" [v3.val, v5.val, v6.val, v7.val, v8.val, v9.val, v10.val]) v11.val)]
  | red_spec_object_define_own_prop_array_3l_ii_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "int") (v6 : B m "descriptor") (v7 : B m "bool") (v8 : B m "bool") (v9 : B m "out") :
      Family16 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_array_3l_ii_2" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, (m.op "out_ter" [v1.val, (m.op "true" [])])]) v9.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop_array_3l" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val]) v9.val)]
  | red_spec_object_define_own_prop_array_3l_ii_2_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "int") (v6 : B m "descriptor") (v7 : B m "bool") (v8 : B m "bool") (v9 : B m "out") :
      Family16 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_array_3l_ii_2" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, (m.op "out_ter" [v1.val, (m.op "false" [])])]) v9.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop_array_3l_iii_1" [v3.val, v5.val, v6.val, v7.val, v8.val]) v9.val)]
  | red_spec_object_define_own_prop_array_3l_iii_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") (v4 : B m "descriptor") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "bool") (v8 : B m "out") :
      (v5.val = (m.op "descriptor_with_value" [v4.val, (m.op "Some" [(m.op "value_prim" [(m.op "prim_number" [(m.op "JsNumber.of_int" [(m.op "+" [v3.val, (m.op "1" [])])])])])])])) →
      Family16 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3l_iii_1" [v2.val, v3.val, v4.val, v6.val, v7.val]) v8.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3l_iii_2" [v2.val, v5.val, v6.val, v7.val]) v8.val)]
  | red_spec_object_define_own_prop_array_3l_iii_2_false (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "descriptor") (v4 : B m "out") (v5 : B m "bool") :
      Family16 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3l_iii_2" [v2.val, v3.val, (m.op "false" []), v5.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3l_iii_3" [v2.val, (m.op "descriptor_with_writable" [v3.val, (m.op "Some" [(m.op "false" [])])]), v5.val]) v4.val)]
  | red_spec_object_define_own_prop_array_3l_iii_2_true (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "descriptor") (v4 : B m "out") (v5 : B m "bool") :
      Family16 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3l_iii_2" [v2.val, v3.val, (m.op "true" []), v5.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3l_iii_3" [v2.val, v3.val, v5.val]) v4.val)]
  | red_spec_object_define_own_prop_array_3l_iii_3 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "descriptor") (v4 : B m "out") (v5 : B m "out") (v6 : B m "bool") :
      Family16 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3l_iii_3" [v2.val, v3.val, v6.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_1" [(m.op "builtin_define_own_prop_default" []), v2.val, (m.op "\"length\"" []), v3.val, (m.op "false" [])]) v4.val), (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3l_iii_4" [v2.val, v6.val, v4.val]) v5.val)]
  | red_spec_object_define_own_prop_array_3l_iii_4 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "bool") (v5 : B m "bool") (v6 : B m "out") (v7 : B m "out") :
      Family16 m (.expr v0.val v2.val (m.op "spec_object_define_own_prop_array_3l_iii_4" [v3.val, v5.val, (m.op "out_ter" [v1.val, v4.val])]) v7.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop_reject" [v5.val]) v7.val)]
  | red_spec_object_define_own_prop_array_3l_condition_false (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") (v4 : B m "int") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "bool") (v8 : B m "out") :
      (¬ (m.holds (m.op "<" [v3.val, v4.val]))) →
      Family16 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3l" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val]) v8.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3m_n" [v2.val, v6.val]) v8.val)]
  | red_spec_object_define_own_prop_array_3m (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "out") :
      Family16 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3m_n" [v2.val, (m.op "false" [])]) v3.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop_1" [(m.op "builtin_define_own_prop_default" []), v2.val, (m.op "\"length\"" []), (m.op "descriptor_intro" [(m.op "None" []), (m.op "Some" [(m.op "false" [])]), (m.op "None" []), (m.op "None" []), (m.op "None" []), (m.op "None" [])]), (m.op "false" [])]) v3.val)]
  | red_spec_object_define_own_prop_array_3n (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") :
      Family16 m (.expr v0.val v1.val (m.op "spec_object_define_own_prop_array_3m_n" [v2.val, (m.op "true" [])]) (m.op "out_ter" [v0.val, (m.op "true" [])])) []
  | red_spec_prim_value_get (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "prop_name") (v4 : B m "out") (v5 : B m "out") :
      Family16 m (.expr v0.val v1.val (m.op "spec_prim_value_get" [v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_to_object" [v2.val]) v4.val), (.expr v0.val v1.val (m.op "spec_prim_value_get_1" [v2.val, v3.val, v4.val]) v5.val)]
inductive Family17 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_prim_value_get_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "prop_name") (v5 : B m "object_loc") (v6 : B m "out") :
      Family17 m (.expr v0.val v2.val (m.op "spec_prim_value_get_1" [v3.val, v4.val, (m.op "out_ter" [v1.val, v5.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_object_get_1" [(m.op "builtin_get_default" []), v3.val, v5.val, v4.val]) v6.val)]
  | red_spec_ref_put_value_value (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "out") :
      Family17 m (.expr v0.val v1.val (m.op "spec_put_value" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_ref" [])]) v4.val)]
  | red_spec_ref_put_value_ref_a_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "ref") (v3 : B m "value") (v4 : B m "out") :
      (m.holds (m.op "ref_is_unresolvable" [v2.val])) →
      ((m.op "ref_strict" [v2.val]) = (m.op "true" [])) →
      Family17 m (.expr v0.val v1.val (m.op "spec_put_value" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_ref" [])]) v4.val)]
  | red_spec_ref_put_value_ref_a_2 (v0 : B m "out") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "ref") (v4 : B m "value") :
      (m.holds (m.op "ref_is_unresolvable" [v3.val])) →
      ((m.op "ref_strict" [v3.val]) = (m.op "false" [])) →
      Family17 m (.expr v1.val v2.val (m.op "spec_put_value" [v3.val, v4.val]) v0.val) [(.expr v1.val v2.val (m.op "spec_object_put" [(m.op "prealloc_global" []), (m.op "ref_name" [v3.val]), v4.val, (m.op "throw_false" [])]) v0.val)]
  | red_spec_ref_put_value_ref_b_has_primitive_base (v0 : B m "value") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "ref") (v4 : B m "value") (v5 : B m "out") :
      (m.holds (m.op "ref_is_property" [v3.val])) →
      ((m.op "ref_base" [v3.val]) = (m.op "ref_base_type_value" [v0.val])) →
      (m.holds (m.op "ref_has_primitive_base" [v3.val])) →
      Family17 m (.expr v1.val v2.val (m.op "spec_put_value" [(m.op "resvalue_ref" [v3.val]), v4.val]) v5.val) [(.expr v1.val v2.val (m.op "spec_prim_value_put" [v0.val, (m.op "ref_name" [v3.val]), v4.val, (m.op "ref_strict" [v3.val])]) v5.val)]
  | red_spec_ref_put_value_ref_b_has_not_primitive_base (v0 : B m "object_loc") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "ref") (v4 : B m "value") (v5 : B m "out") :
      (m.holds (m.op "ref_is_property" [v3.val])) →
      ((m.op "ref_base" [v3.val]) = (m.op "ref_base_type_value" [v0.val])) →
      (¬ (m.holds (m.op "ref_has_primitive_base" [v3.val]))) →
      Family17 m (.expr v1.val v2.val (m.op "spec_put_value" [(m.op "resvalue_ref" [v3.val]), v4.val]) v5.val) [(.expr v1.val v2.val (m.op "spec_object_put" [v0.val, (m.op "ref_name" [v3.val]), v4.val, (m.op "ref_strict" [v3.val])]) v5.val)]
  | red_spec_ref_put_value_ref_c (v0 : B m "env_loc") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "ref") (v4 : B m "value") (v5 : B m "out") :
      ((m.op "ref_base" [v3.val]) = (m.op "ref_base_type_env_loc" [v0.val])) →
      Family17 m (.expr v1.val v2.val (m.op "spec_put_value" [(m.op "resvalue_ref" [v3.val]), v4.val]) v5.val) [(.expr v1.val v2.val (m.op "spec_env_record_set_mutable_binding" [v0.val, (m.op "ref_name" [v3.val]), v4.val, (m.op "ref_strict" [v3.val])]) v5.val)]
  | red_spec_prim_value_put (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "prim") (v3 : B m "prop_name") (v4 : B m "value") (v5 : B m "bool") (v6 : B m "out") (v7 : B m "out") :
      Family17 m (.expr v0.val v1.val (m.op "spec_prim_value_put" [v2.val, v3.val, v4.val, v5.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_to_object" [v2.val]) v6.val), (.expr v0.val v1.val (m.op "spec_prim_value_put_1" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_spec_prim_value_put_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "prim") (v4 : B m "prop_name") (v5 : B m "value") (v6 : B m "bool") (v7 : B m "object_loc") (v8 : B m "out") :
      Family17 m (.expr v0.val v2.val (m.op "spec_prim_value_put_1" [v3.val, v4.val, v5.val, v6.val, (m.op "out_ter" [v1.val, v7.val])]) v8.val) [(.expr v1.val v2.val (m.op "spec_object_put_1" [(m.op "builtin_put_default" []), v3.val, v7.val, v4.val, v5.val, v6.val]) v8.val)]
  | red_spec_env_record_has_binding (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "env_loc") (v3 : B m "prop_name") (v4 : B m "out") (v5 : B m "env_record") :
      (m.holds (m.op "env_record_binds" [v0.val, v2.val, v5.val])) →
      Family17 m (.expr v0.val v1.val (m.op "spec_env_record_has_binding" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_env_record_has_binding_1" [v2.val, v3.val, v5.val]) v4.val)]
  | red_spec_env_record_has_binding_1_decl (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "env_loc") (v3 : B m "prop_name") (v4 : B m "decl_env_record") (v5 : B m "bool") :
      (v5.val = (choose (m.holds (m.op "decl_env_record_indom" [v4.val, v3.val])) (m.op "true" []) (m.op "false" []))) →
      Family17 m (.expr v0.val v1.val (m.op "spec_env_record_has_binding_1" [v2.val, v3.val, (m.op "env_record_decl" [v4.val])]) (m.op "out_ter" [v0.val, v5.val])) []
  | red_spec_env_record_has_binding_1_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "env_loc") (v3 : B m "prop_name") (v4 : B m "object_loc") (v5 : B m "provide_this_flag") (v6 : B m "out") :
      Family17 m (.expr v0.val v1.val (m.op "spec_env_record_has_binding_1" [v2.val, v3.val, (m.op "env_record_object" [v4.val, v5.val])]) v6.val) [(.expr v0.val v1.val (m.op "spec_object_has_prop" [v4.val, v3.val]) v6.val)]
  | red_spec_env_record_create_mutable_binding (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "env_loc") (v3 : B m "prop_name") (v4 : B m "option bool") (v5 : B m "bool") (v6 : B m "out") (v7 : B m "env_record") :
      (v5.val = (m.op "unsome_default" [(m.op "false" []), v4.val])) →
      (m.holds (m.op "env_record_binds" [v0.val, v2.val, v7.val])) →
      Family17 m (.expr v0.val v1.val (m.op "spec_env_record_create_mutable_binding" [v2.val, v3.val, v4.val]) v6.val) [(.expr v0.val v1.val (m.op "spec_env_record_create_mutable_binding_1" [v2.val, v3.val, v5.val, v7.val]) v6.val)]
  | red_spec_env_record_create_mutable_binding_1_decl_indom (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "env_loc") (v3 : B m "prop_name") (v4 : B m "bool") (v5 : B m "decl_env_record") (v6 : B m "state") :
      (¬ (m.holds (m.op "decl_env_record_indom" [v5.val, v3.val]))) →
      (v6.val = (m.op "env_record_write_decl_env" [v0.val, v2.val, v3.val, (m.op "mutability_of_bool" [v4.val]), (m.op "undef" [])])) →
      Family17 m (.expr v0.val v1.val (m.op "spec_env_record_create_mutable_binding_1" [v2.val, v3.val, v4.val, (m.op "env_record_decl" [v5.val])]) (m.op "out_void" [v6.val])) []
  | red_spec_env_record_create_mutable_binding_1_object (v0 : B m "out") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "env_loc") (v4 : B m "prop_name") (v5 : B m "bool") (v6 : B m "object_loc") (v7 : B m "provide_this_flag") (v8 : B m "out") :
      Family17 m (.expr v1.val v2.val (m.op "spec_env_record_create_mutable_binding_1" [v3.val, v4.val, v5.val, (m.op "env_record_object" [v6.val, v7.val])]) v8.val) [(.expr v1.val v2.val (m.op "spec_object_has_prop" [v6.val, v4.val]) v0.val), (.expr v1.val v2.val (m.op "spec_env_record_create_mutable_binding_2" [v3.val, v4.val, v5.val, v6.val, v0.val]) v8.val)]
  | red_spec_env_record_create_mutable_binding_obj_2 (v0 : B m "attributes") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "env_loc") (v4 : B m "prop_name") (v5 : B m "bool") (v6 : B m "object_loc") (v7 : B m "state") (v8 : B m "out") (v9 : B m "out") :
      (v0.val = (m.op "attributes_data_intro" [(m.op "undef" []), (m.op "true" []), (m.op "true" []), v5.val])) →
      Family17 m (.expr v1.val v2.val (m.op "spec_env_record_create_mutable_binding_2" [v3.val, v4.val, v5.val, v6.val, (m.op "out_ter" [v7.val, (m.op "false" [])])]) v9.val) [(.expr v7.val v2.val (m.op "spec_object_define_own_prop" [v6.val, v4.val, v0.val, (m.op "throw_true" [])]) v8.val), (.expr v7.val v2.val (m.op "spec_env_record_create_mutable_binding_3" [v8.val]) v9.val)]
  | red_spec_env_record_create_mutable_binding_obj_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") :
      Family17 m (.expr v0.val v2.val (m.op "spec_env_record_create_mutable_binding_3" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "out_void" [v1.val])) []
  | red_spec_env_record_set_mutable_binding (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "env_loc") (v3 : B m "prop_name") (v4 : B m "value") (v5 : B m "strictness_flag") (v6 : B m "out") (v7 : B m "env_record") :
      (m.holds (m.op "env_record_binds" [v0.val, v2.val, v7.val])) →
      Family17 m (.expr v0.val v1.val (m.op "spec_env_record_set_mutable_binding" [v2.val, v3.val, v4.val, v5.val]) v6.val) [(.expr v0.val v1.val (m.op "spec_env_record_set_mutable_binding_1" [v2.val, v3.val, v4.val, v5.val, v7.val]) v6.val)]
  | red_spec_env_record_set_mutable_binding_1_decl_mutable (v0 : B m "value") (v1 : B m "mutability") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "env_loc") (v5 : B m "prop_name") (v6 : B m "value") (v7 : B m "strictness_flag") (v8 : B m "decl_env_record") (v9 : B m "out") :
      (m.holds (m.op "decl_env_record_binds" [v8.val, v5.val, v1.val, v0.val])) →
      (m.holds (m.op "mutability_is_mutable" [v1.val])) →
      Family17 m (.expr v2.val v3.val (m.op "spec_env_record_set_mutable_binding_1" [v4.val, v5.val, v6.val, v7.val, (m.op "env_record_decl" [v8.val])]) v9.val) [(.expr v2.val v3.val (m.op "spec_returns" [(m.op "out_void" [(m.op "env_record_write_decl_env" [v2.val, v4.val, v5.val, v1.val, v6.val])])]) v9.val)]
  | red_spec_env_record_set_mutable_binding_1_decl_non_mutable (v0 : B m "value") (v1 : B m "mutability") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "env_loc") (v5 : B m "prop_name") (v6 : B m "value") (v7 : B m "strictness_flag") (v8 : B m "decl_env_record") (v9 : B m "out") :
      (m.holds (m.op "decl_env_record_binds" [v8.val, v5.val, v1.val, v0.val])) →
      (¬ (m.holds (m.op "mutability_is_mutable" [v1.val]))) →
      Family17 m (.expr v2.val v3.val (m.op "spec_env_record_set_mutable_binding_1" [v4.val, v5.val, v6.val, v7.val, (m.op "env_record_decl" [v8.val])]) v9.val) [(.expr v2.val v3.val (m.op "spec_error_or_void" [v7.val, (m.op "native_error_type" [])]) v9.val)]
  | red_spec_env_record_set_mutable_binding_1_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "env_loc") (v3 : B m "prop_name") (v4 : B m "value") (v5 : B m "strictness_flag") (v6 : B m "object_loc") (v7 : B m "provide_this_flag") (v8 : B m "out") :
      Family17 m (.expr v0.val v1.val (m.op "spec_env_record_set_mutable_binding_1" [v2.val, v3.val, v4.val, v5.val, (m.op "env_record_object" [v6.val, v7.val])]) v8.val) [(.expr v0.val v1.val (m.op "spec_object_put" [v6.val, v3.val, v4.val, v5.val]) v8.val)]
  | red_spec_env_record_get_binding_value (v0 : B m "env_record") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "env_loc") (v4 : B m "prop_name") (v5 : B m "strictness_flag") (v6 : B m "out") :
      (m.holds (m.op "env_record_binds" [v1.val, v3.val, v0.val])) →
      Family17 m (.expr v1.val v2.val (m.op "spec_env_record_get_binding_value" [v3.val, v4.val, v5.val]) v6.val) [(.expr v1.val v2.val (m.op "spec_env_record_get_binding_value_1" [v3.val, v4.val, v5.val, v0.val]) v6.val)]
  | red_spec_env_record_get_binding_value_1_decl_uninitialized (v0 : B m "mutability") (v1 : B m "value") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "env_loc") (v5 : B m "prop_name") (v6 : B m "strictness_flag") (v7 : B m "decl_env_record") (v8 : B m "out") :
      (m.holds (m.op "decl_env_record_binds" [v7.val, v5.val, v0.val, v1.val])) →
      (v0.val = (m.op "mutability_uninitialized_immutable" [])) →
      Family17 m (.expr v2.val v3.val (m.op "spec_env_record_get_binding_value_1" [v4.val, v5.val, v6.val, (m.op "env_record_decl" [v7.val])]) v8.val) [(.expr v2.val v3.val (m.op "spec_error_or_cst" [v6.val, (m.op "native_error_ref" []), (m.op "undef" [])]) v8.val)]
  | red_spec_env_record_get_binding_value_1_decl_initialized (v0 : B m "mutability") (v1 : B m "value") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "env_loc") (v5 : B m "prop_name") (v6 : B m "strictness_flag") (v7 : B m "decl_env_record") (v8 : B m "out") :
      (m.holds (m.op "decl_env_record_binds" [v7.val, v5.val, v0.val, v1.val])) →
      (v0.val ≠ (m.op "mutability_uninitialized_immutable" [])) →
      Family17 m (.expr v2.val v3.val (m.op "spec_env_record_get_binding_value_1" [v4.val, v5.val, v6.val, (m.op "env_record_decl" [v7.val])]) v8.val) [(.expr v2.val v3.val (m.op "spec_returns" [(m.op "out_ter" [v2.val, v1.val])]) v8.val)]
inductive Family18 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_env_record_get_binding_value_1_object (v0 : B m "out") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "env_loc") (v4 : B m "prop_name") (v5 : B m "strictness_flag") (v6 : B m "object_loc") (v7 : B m "provide_this_flag") (v8 : B m "out") :
      Family18 m (.expr v1.val v2.val (m.op "spec_env_record_get_binding_value_1" [v3.val, v4.val, v5.val, (m.op "env_record_object" [v6.val, v7.val])]) v8.val) [(.expr v1.val v2.val (m.op "spec_object_has_prop" [v6.val, v4.val]) v0.val), (.expr v1.val v2.val (m.op "spec_env_record_get_binding_value_2" [v4.val, v5.val, v6.val, v0.val]) v8.val)]
  | red_spec_env_record_get_binding_value_obj_2_false (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "prop_name") (v3 : B m "strictness_flag") (v4 : B m "object_loc") (v5 : B m "state") (v6 : B m "out") :
      Family18 m (.expr v0.val v1.val (m.op "spec_env_record_get_binding_value_2" [v2.val, v3.val, v4.val, (m.op "out_ter" [v5.val, (m.op "false" [])])]) v6.val) [(.expr v5.val v1.val (m.op "spec_error_or_cst" [v3.val, (m.op "native_error_ref" []), (m.op "undef" [])]) v6.val)]
  | red_spec_env_record_get_binding_value_obj_2_true (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "prop_name") (v3 : B m "strictness_flag") (v4 : B m "object_loc") (v5 : B m "state") (v6 : B m "out") :
      Family18 m (.expr v0.val v1.val (m.op "spec_env_record_get_binding_value_2" [v2.val, v3.val, v4.val, (m.op "out_ter" [v5.val, (m.op "true" [])])]) v6.val) [(.expr v5.val v1.val (m.op "spec_object_get" [v4.val, v2.val]) v6.val)]
  | red_spec_env_record_delete_binding (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "env_loc") (v3 : B m "prop_name") (v4 : B m "out") (v5 : B m "env_record") :
      (m.holds (m.op "env_record_binds" [v0.val, v2.val, v5.val])) →
      Family18 m (.expr v0.val v1.val (m.op "spec_env_record_delete_binding" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_env_record_delete_binding_1" [v2.val, v3.val, v5.val]) v4.val)]
  | red_spec_env_record_delete_binding_1_decl_indom (v0 : B m "mutability") (v1 : B m "value") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "env_loc") (v5 : B m "prop_name") (v6 : B m "decl_env_record") (v7 : B m "state") (v8 : B m "bool") :
      (m.holds (m.op "decl_env_record_binds" [v6.val, v5.val, v0.val, v1.val])) →
      (choose (v0.val = (m.op "mutability_deletable" [])) ((v7.val = (m.op "env_record_write" [v2.val, v4.val, (m.op "decl_env_record_rem" [v6.val, v5.val])])) ∧ (v8.val = (m.op "true" []))) ((v7.val = v2.val) ∧ (v8.val = (m.op "false" [])))) →
      Family18 m (.expr v2.val v3.val (m.op "spec_env_record_delete_binding_1" [v4.val, v5.val, (m.op "env_record_decl" [v6.val])]) (m.op "out_ter" [v7.val, v8.val])) []
  | red_spec_env_record_delete_binding_1_decl_not_indom (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "env_loc") (v3 : B m "prop_name") (v4 : B m "decl_env_record") :
      (¬ (m.holds (m.op "decl_env_record_indom" [v4.val, v3.val]))) →
      Family18 m (.expr v0.val v1.val (m.op "spec_env_record_delete_binding_1" [v2.val, v3.val, (m.op "env_record_decl" [v4.val])]) (m.op "out_ter" [v0.val, (m.op "true" [])])) []
  | red_spec_env_record_delete_binding_1_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "env_loc") (v3 : B m "prop_name") (v4 : B m "object_loc") (v5 : B m "provide_this_flag") (v6 : B m "out") :
      Family18 m (.expr v0.val v1.val (m.op "spec_env_record_delete_binding_1" [v2.val, v3.val, (m.op "env_record_object" [v4.val, v5.val])]) v6.val) [(.expr v0.val v1.val (m.op "spec_object_delete" [v4.val, v3.val, (m.op "throw_false" [])]) v6.val)]
  | red_spec_env_record_implicit_this_value (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "env_loc") (v3 : B m "out") (v4 : B m "env_record") :
      (m.holds (m.op "env_record_binds" [v0.val, v2.val, v4.val])) →
      Family18 m (.expr v0.val v1.val (m.op "spec_env_record_implicit_this_value" [v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_env_record_implicit_this_value_1" [v2.val, v4.val]) v3.val)]
  | red_spec_env_record_implicit_this_value_1_decl (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "env_loc") (v3 : B m "decl_env_record") :
      Family18 m (.expr v0.val v1.val (m.op "spec_env_record_implicit_this_value_1" [v2.val, (m.op "env_record_decl" [v3.val])]) (m.op "out_ter" [v0.val, (m.op "undef" [])])) []
  | red_spec_env_record_implicit_this_value_1_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "env_loc") (v3 : B m "object_loc") (v4 : B m "bool") (v5 : B m "value") :
      (v5.val = (choose (m.holds v4.val) v3.val (m.op "undef" []))) →
      Family18 m (.expr v0.val v1.val (m.op "spec_env_record_implicit_this_value_1" [v2.val, (m.op "env_record_object" [v3.val, v4.val])]) (m.op "out_ter" [v0.val, v5.val])) []
  | red_spec_env_record_create_immutable_binding (v0 : B m "decl_env_record") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "env_loc") (v4 : B m "prop_name") (v5 : B m "state") :
      (m.holds (m.op "env_record_binds" [v1.val, v3.val, (m.op "env_record_decl" [v0.val])])) →
      (¬ (m.holds (m.op "decl_env_record_indom" [v0.val, v4.val]))) →
      (v5.val = (m.op "env_record_write_decl_env" [v1.val, v3.val, v4.val, (m.op "mutability_uninitialized_immutable" []), (m.op "undef" [])])) →
      Family18 m (.expr v1.val v2.val (m.op "spec_env_record_create_immutable_binding" [v3.val, v4.val]) (m.op "out_void" [v5.val])) []
  | red_spec_env_record_initialize_immutable_binding (v0 : B m "decl_env_record") (v1 : B m "value") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "env_loc") (v5 : B m "prop_name") (v6 : B m "value") (v7 : B m "state") :
      (m.holds (m.op "env_record_binds" [v2.val, v4.val, (m.op "env_record_decl" [v0.val])])) →
      (m.holds (m.op "decl_env_record_binds" [v0.val, v5.val, (m.op "mutability_uninitialized_immutable" []), v1.val])) →
      (v7.val = (m.op "env_record_write_decl_env" [v2.val, v4.val, v5.val, (m.op "mutability_immutable" []), v6.val])) →
      Family18 m (.expr v2.val v3.val (m.op "spec_env_record_initialize_immutable_binding" [v4.val, v5.val, v6.val]) (m.op "out_void" [v7.val])) []
  | red_spec_env_record_create_set_mutable_binding (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "env_loc") (v3 : B m "prop_name") (v4 : B m "option bool") (v5 : B m "value") (v6 : B m "strictness_flag") (v7 : B m "out") (v8 : B m "out") :
      Family18 m (.expr v0.val v1.val (m.op "spec_env_record_create_set_mutable_binding" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_env_record_create_mutable_binding" [v2.val, v3.val, v4.val]) v8.val), (.expr v0.val v1.val (m.op "spec_env_record_create_set_mutable_binding_1" [v8.val, v2.val, v3.val, v5.val, v6.val]) v7.val)]
  | red_spec_env_record_create_set_mutable_binding_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "env_loc") (v4 : B m "prop_name") (v5 : B m "value") (v6 : B m "strictness_flag") (v7 : B m "out") :
      Family18 m (.expr v1.val v2.val (m.op "spec_env_record_create_set_mutable_binding_1" [(m.op "out_void" [v0.val]), v3.val, v4.val, v5.val, v6.val]) v7.val) [(.expr v0.val v2.val (m.op "spec_env_record_set_mutable_binding" [v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_spec_entering_eval_code (v0 : B m "bool") (v1 : B m "execution_ctx") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "bool") (v5 : B m "funcbody") (v6 : B m "ext_expr") (v7 : B m "out") :
      (v0.val = (m.op "||" [(m.op "funcbody_is_strict" [v5.val]), (m.op "&&" [v4.val, (m.op "execution_ctx_strict" [v3.val])])])) →
      (v1.val = (choose (m.holds v4.val) v3.val (m.op "execution_ctx_initial" [v0.val]))) →
      Family18 m (.expr v2.val v3.val (m.op "spec_entering_eval_code" [v4.val, v5.val, v6.val]) v7.val) [(.expr v2.val v1.val (m.op "spec_entering_eval_code_1" [v5.val, v6.val, v0.val]) v7.val)]
  | red_spec_entering_eval_code_1 (v0 : B m "bool") (v1 : B m "lexical_env") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "out") (v5 : B m "state") (v6 : B m "execution_ctx") (v7 : B m "funcbody") (v8 : B m "ext_expr") (v9 : B m "out") :
      ((m.op "," [v1.val, v2.val]) = (choose (m.holds v0.val) (m.op "lexical_env_alloc_decl" [v5.val, (m.op "execution_ctx_lexical_env" [v6.val])]) (m.op "," [(m.op "execution_ctx_lexical_env" [v6.val]), v5.val]))) →
      (v3.val = (choose (m.holds v0.val) (m.op "execution_ctx_with_lex_same" [v6.val, v1.val]) v6.val)) →
      Family18 m (.expr v5.val v6.val (m.op "spec_entering_eval_code_1" [v7.val, v8.val, v0.val]) v9.val) [(.expr v2.val v3.val (m.op "spec_binding_inst" [(m.op "codetype_eval" []), (m.op "None" []), (m.op "funcbody_prog" [v7.val]), (m.op "nil" [])]) v4.val), (.expr v2.val v3.val (m.op "spec_entering_eval_code_2" [v4.val, v8.val]) v9.val)]
  | red_spec_entering_eval_code_2 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "state") (v3 : B m "ext_expr") (v4 : B m "out") :
      Family18 m (.expr v0.val v1.val (m.op "spec_entering_eval_code_2" [(m.op "out_void" [v2.val]), v3.val]) v4.val) [(.expr v2.val v1.val v3.val v4.val)]
  | red_spec_entering_func_code (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "list value") (v5 : B m "funcbody") (v6 : B m "strictness_flag") (v7 : B m "ext_expr") (v8 : B m "out") :
      (m.holds (m.op "object_method" [(m.op "object_code_" []), v0.val, v2.val, (m.op "Some" [v5.val])])) →
      (v6.val = (m.op "funcbody_is_strict" [v5.val])) →
      Family18 m (.expr v0.val v1.val (m.op "spec_entering_func_code" [v2.val, v3.val, v4.val, v7.val]) v8.val) [(.expr v0.val v1.val (m.op "spec_entering_func_code_1" [v2.val, v4.val, v5.val, v3.val, v6.val, v7.val]) v8.val)]
  | red_spec_entering_func_code_1_strict (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list value") (v4 : B m "funcbody") (v5 : B m "value") (v6 : B m "ext_expr") (v7 : B m "out") :
      Family18 m (.expr v0.val v1.val (m.op "spec_entering_func_code_1" [v2.val, v3.val, v4.val, v5.val, (m.op "strictness_true" []), v6.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_entering_func_code_3" [v2.val, v3.val, (m.op "true" []), v4.val, v5.val, v6.val]) v7.val)]
  | red_spec_entering_func_code_1_null_or_undef (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list value") (v4 : B m "funcbody") (v5 : B m "value") (v6 : B m "ext_expr") (v7 : B m "out") :
      ((v5.val = (m.op "null" [])) ∨ (v5.val = (m.op "undef" []))) →
      Family18 m (.expr v0.val v1.val (m.op "spec_entering_func_code_1" [v2.val, v3.val, v4.val, v5.val, (m.op "strictness_false" []), v6.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_entering_func_code_3" [v2.val, v3.val, (m.op "false" []), v4.val, (m.op "prealloc_global" []), v6.val]) v7.val)]
  | red_spec_entering_func_code_1_not_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list value") (v4 : B m "funcbody") (v5 : B m "value") (v6 : B m "out") (v7 : B m "ext_expr") (v8 : B m "out") :
      ((v5.val ≠ (m.op "null" [])) ∧ ((v5.val ≠ (m.op "undef" [])) ∧ ((m.op "type_of" [v5.val]) ≠ (m.op "type_object" [])))) →
      Family18 m (.expr v0.val v1.val (m.op "spec_entering_func_code_1" [v2.val, v3.val, v4.val, v5.val, (m.op "strictness_false" []), v7.val]) v8.val) [(.expr v0.val v1.val (m.op "spec_to_object" [v5.val]) v6.val), (.expr v0.val v1.val (m.op "spec_entering_func_code_2" [v2.val, v3.val, v4.val, v6.val, v7.val]) v8.val)]
  | red_spec_entering_func_code_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "list value") (v5 : B m "funcbody") (v6 : B m "value") (v7 : B m "ext_expr") (v8 : B m "out") :
      Family18 m (.expr v1.val v2.val (m.op "spec_entering_func_code_2" [v3.val, v4.val, v5.val, (m.op "out_ter" [v0.val, v6.val]), v7.val]) v8.val) [(.expr v0.val v2.val (m.op "spec_entering_func_code_3" [v3.val, v4.val, (m.op "strictness_false" []), v5.val, v6.val, v7.val]) v8.val)]
  | red_spec_entering_func_code_1_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list value") (v4 : B m "funcbody") (v5 : B m "object_loc") (v6 : B m "ext_expr") (v7 : B m "out") :
      Family18 m (.expr v0.val v1.val (m.op "spec_entering_func_code_1" [v2.val, v3.val, v4.val, v5.val, (m.op "strictness_false" []), v6.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_entering_func_code_3" [v2.val, v3.val, (m.op "strictness_false" []), v4.val, v5.val, v6.val]) v7.val)]
  | red_spec_entering_func_code_3 (v0 : B m "lexical_env") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "out") (v4 : B m "state") (v5 : B m "execution_ctx") (v6 : B m "object_loc") (v7 : B m "list value") (v8 : B m "strictness_flag") (v9 : B m "funcbody") (v10 : B m "value") (v11 : B m "lexical_env") (v12 : B m "ext_expr") (v13 : B m "out") :
      (m.holds (m.op "object_method" [(m.op "object_scope_" []), v4.val, v6.val, (m.op "Some" [v11.val])])) →
      ((m.op "," [v0.val, v1.val]) = (m.op "lexical_env_alloc_decl" [v4.val, v11.val])) →
      (v2.val = (m.op "execution_ctx_intro_same" [v0.val, v10.val, v8.val])) →
      Family18 m (.expr v4.val v5.val (m.op "spec_entering_func_code_3" [v6.val, v7.val, v8.val, v9.val, v10.val, v12.val]) v13.val) [(.expr v1.val v2.val (m.op "spec_binding_inst" [(m.op "codetype_func" []), (m.op "Some" [v6.val]), (m.op "funcbody_prog" [v9.val]), v7.val]) v3.val), (.expr v1.val v2.val (m.op "spec_entering_func_code_4" [v3.val, v12.val]) v13.val)]
inductive Family19 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_entering_func_code_4 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "ext_expr") (v4 : B m "out") :
      Family19 m (.expr v0.val v2.val (m.op "spec_entering_func_code_4" [(m.op "out_void" [v1.val]), v3.val]) v4.val) [(.expr v1.val v2.val v3.val v4.val)]
  | red_spec_binding_inst_formal_params_empty (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "list value") (v3 : B m "env_loc") (v4 : B m "strictness_flag") :
      Family19 m (.expr v0.val v1.val (m.op "spec_binding_inst_formal_params" [v2.val, v3.val, (m.op "nil" []), v4.val]) (m.op "out_void" [v0.val])) []
  | red_spec_binding_inst_formal_params_non_empty (v0 : B m "value") (v1 : B m "list value") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "list value") (v5 : B m "env_loc") (v6 : B m "prop_name") (v7 : B m "list prop_name") (v8 : B m "strictness_flag") (v9 : B m "out") (v10 : B m "out") :
      (((v4.val = (m.op "nil" [])) ∧ ((v0.val = (m.op "undef" [])) ∧ (v1.val = (m.op "nil" [])))) ∨ (v4.val = (m.op "::" [v0.val, v1.val]))) →
      Family19 m (.expr v2.val v3.val (m.op "spec_binding_inst_formal_params" [v4.val, v5.val, (m.op "::" [v6.val, v7.val]), v8.val]) v10.val) [(.expr v2.val v3.val (m.op "spec_env_record_has_binding" [v5.val, v6.val]) v9.val), (.expr v2.val v3.val (m.op "spec_binding_inst_formal_params_1" [v1.val, v5.val, v6.val, v7.val, v8.val, v0.val, v9.val]) v10.val)]
  | red_spec_binding_inst_formal_params_1_not_declared (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "list value") (v4 : B m "env_loc") (v5 : B m "prop_name") (v6 : B m "list prop_name") (v7 : B m "strictness_flag") (v8 : B m "value") (v9 : B m "out") (v10 : B m "out") :
      Family19 m (.expr v0.val v2.val (m.op "spec_binding_inst_formal_params_1" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, (m.op "out_ter" [v1.val, (m.op "false" [])])]) v9.val) [(.expr v1.val v2.val (m.op "spec_env_record_create_mutable_binding" [v4.val, v5.val, (m.op "None" [])]) v10.val), (.expr v1.val v2.val (m.op "spec_binding_inst_formal_params_2" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, v10.val]) v9.val)]
  | red_spec_binding_inst_formal_params_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "list value") (v4 : B m "env_loc") (v5 : B m "prop_name") (v6 : B m "list prop_name") (v7 : B m "strictness_flag") (v8 : B m "value") (v9 : B m "out") :
      Family19 m (.expr v0.val v2.val (m.op "spec_binding_inst_formal_params_2" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, (m.op "out_void" [v1.val])]) v9.val) [(.expr v1.val v2.val (m.op "spec_binding_inst_formal_params_3" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val]) v9.val)]
  | red_spec_binding_inst_formal_params_1_declared (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "list value") (v4 : B m "env_loc") (v5 : B m "prop_name") (v6 : B m "list prop_name") (v7 : B m "strictness_flag") (v8 : B m "value") (v9 : B m "out") :
      Family19 m (.expr v0.val v2.val (m.op "spec_binding_inst_formal_params_1" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, (m.op "out_ter" [v1.val, (m.op "true" [])])]) v9.val) [(.expr v1.val v2.val (m.op "spec_binding_inst_formal_params_3" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val]) v9.val)]
  | red_spec_binding_inst_formal_params_3 (v0 : B m "out") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "list value") (v4 : B m "env_loc") (v5 : B m "prop_name") (v6 : B m "list prop_name") (v7 : B m "strictness_flag") (v8 : B m "value") (v9 : B m "out") :
      Family19 m (.expr v1.val v2.val (m.op "spec_binding_inst_formal_params_3" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val]) v9.val) [(.expr v1.val v2.val (m.op "spec_env_record_set_mutable_binding" [v4.val, v5.val, v8.val, v7.val]) v0.val), (.expr v1.val v2.val (m.op "spec_binding_inst_formal_params_4" [v3.val, v4.val, v6.val, v7.val, v0.val]) v9.val)]
  | red_spec_binding_inst_formal_params_4 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "list value") (v4 : B m "env_loc") (v5 : B m "list prop_name") (v6 : B m "strictness_flag") (v7 : B m "out") :
      Family19 m (.expr v0.val v2.val (m.op "spec_binding_inst_formal_params_4" [v3.val, v4.val, v5.val, v6.val, (m.op "out_void" [v1.val])]) v7.val) [(.expr v1.val v2.val (m.op "spec_binding_inst_formal_params" [v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_spec_binding_inst_function_decls_nil (v0 : B m "env_loc") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "strictness_flag") (v4 : B m "bool") :
      Family19 m (.expr v1.val v2.val (m.op "spec_binding_inst_function_decls" [v0.val, (m.op "nil" []), v3.val, v4.val]) (m.op "out_void" [v1.val])) []
  | red_spec_binding_inst_function_decls_cons (v0 : B m "strictness_flag") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "env_loc") (v4 : B m "funcdecl") (v5 : B m "list funcdecl") (v6 : B m "strictness_flag") (v7 : B m "bool") (v8 : B m "out") (v9 : B m "out") :
      (v0.val = (m.op "funcbody_is_strict" [(m.op "funcdecl_body" [v4.val])])) →
      Family19 m (.expr v1.val v2.val (m.op "spec_binding_inst_function_decls" [v3.val, (m.op "::" [v4.val, v5.val]), v6.val, v7.val]) v9.val) [(.expr v1.val v2.val (m.op "spec_creating_function_object" [(m.op "funcdecl_parameters" [v4.val]), (m.op "funcdecl_body" [v4.val]), (m.op "execution_ctx_variable_env" [v2.val]), v0.val]) v8.val), (.expr v1.val v2.val (m.op "spec_binding_inst_function_decls_1" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val]) v9.val)]
  | red_spec_binding_inst_function_decls_1 (v0 : B m "out") (v1 : B m "env_loc") (v2 : B m "state") (v3 : B m "state") (v4 : B m "execution_ctx") (v5 : B m "funcdecl") (v6 : B m "list funcdecl") (v7 : B m "strictness_flag") (v8 : B m "object_loc") (v9 : B m "bool") (v10 : B m "out") :
      Family19 m (.expr v2.val v4.val (m.op "spec_binding_inst_function_decls_1" [v1.val, v5.val, v6.val, v7.val, v9.val, (m.op "out_ter" [v3.val, v8.val])]) v10.val) [(.expr v3.val v4.val (m.op "spec_env_record_has_binding" [v1.val, (m.op "funcdecl_name" [v5.val])]) v0.val), (.expr v3.val v4.val (m.op "spec_binding_inst_function_decls_2" [v1.val, v5.val, v6.val, v7.val, v8.val, v9.val, v0.val]) v10.val)]
  | red_spec_binding_inst_function_decls_2_false (v0 : B m "out") (v1 : B m "env_loc") (v2 : B m "state") (v3 : B m "state") (v4 : B m "execution_ctx") (v5 : B m "funcdecl") (v6 : B m "list funcdecl") (v7 : B m "strictness_flag") (v8 : B m "object_loc") (v9 : B m "bool") (v10 : B m "out") :
      Family19 m (.expr v2.val v4.val (m.op "spec_binding_inst_function_decls_2" [v1.val, v5.val, v6.val, v7.val, v8.val, v9.val, (m.op "out_ter" [v3.val, (m.op "false" [])])]) v10.val) [(.expr v3.val v4.val (m.op "spec_env_record_create_mutable_binding" [v1.val, (m.op "funcdecl_name" [v5.val]), (m.op "Some" [v9.val])]) v0.val), (.expr v3.val v4.val (m.op "spec_binding_inst_function_decls_4" [v1.val, v5.val, v6.val, v7.val, v8.val, v9.val, v0.val]) v10.val)]
  | red_spec_binding_inst_function_decls_2_true_global (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "funcdecl") (v4 : B m "list funcdecl") (v5 : B m "strictness_flag") (v6 : B m "object_loc") (v7 : B m "bool") (v8 : B m "specret full_descriptor") (v9 : B m "out") :
      Family19 m (.expr v0.val v2.val (m.op "spec_binding_inst_function_decls_2" [(m.op "env_loc_global_env_record" []), v3.val, v4.val, v5.val, v6.val, v7.val, (m.op "out_ter" [v1.val, (m.op "true" [])])]) v9.val) [(.spec v1.val v2.val (m.op "spec_object_get_prop" [(m.op "prealloc_global" []), (m.op "funcdecl_name" [v3.val])]) v8.val), (.expr v1.val v2.val (m.op "spec_binding_inst_function_decls_3" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val]) v9.val)]
  | red_spec_binding_inst_function_decls_3_true (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "funcdecl") (v4 : B m "list funcdecl") (v5 : B m "strictness_flag") (v6 : B m "object_loc") (v7 : B m "bool") (v8 : B m "attributes") (v9 : B m "descriptor") (v10 : B m "out") (v11 : B m "out") :
      ((m.op "attributes_configurable" [v8.val]) = (m.op "true" [])) →
      (v9.val = (m.op "attributes_data_intro" [(m.op "undef" []), (m.op "true" []), (m.op "true" []), v7.val])) →
      Family19 m (.expr v0.val v2.val (m.op "spec_binding_inst_function_decls_3" [v3.val, v4.val, v5.val, v6.val, v7.val, (m.op "ret" [v1.val, (m.op "full_descriptor_some" [v8.val])])]) v11.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop" [(m.op "prealloc_global" []), (m.op "funcdecl_name" [v3.val]), v9.val, (m.op "true" [])]) v10.val), (.expr v1.val v2.val (m.op "spec_binding_inst_function_decls_4" [(m.op "env_loc_global_env_record" []), v3.val, v4.val, v5.val, v6.val, v7.val, v10.val]) v11.val)]
  | red_spec_binding_inst_function_decls_4 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "env_loc") (v4 : B m "funcdecl") (v5 : B m "list funcdecl") (v6 : B m "strictness_flag") (v7 : B m "object_loc") (v8 : B m "bool") (v9 : B m "resvalue") (v10 : B m "out") :
      Family19 m (.expr v0.val v2.val (m.op "spec_binding_inst_function_decls_4" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, (m.op "out_ter" [v1.val, v9.val])]) v10.val) [(.expr v1.val v2.val (m.op "spec_binding_inst_function_decls_5" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val]) v10.val)]
  | red_spec_binding_inst_function_decls_3_false (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "funcdecl") (v4 : B m "list funcdecl") (v5 : B m "strictness_flag") (v6 : B m "object_loc") (v7 : B m "attributes") (v8 : B m "bool") (v9 : B m "out") :
      ((m.op "attributes_configurable" [v7.val]) = (m.op "false" [])) →
      Family19 m (.expr v0.val v2.val (m.op "spec_binding_inst_function_decls_3" [v3.val, v4.val, v5.val, v6.val, v8.val, (m.op "ret" [v1.val, (m.op "full_descriptor_some" [v7.val])])]) v9.val) [(.expr v1.val v2.val (m.op "spec_binding_inst_function_decls_3a" [v3.val, v4.val, v5.val, v6.val, v8.val, v7.val]) v9.val)]
  | red_spec_binding_inst_function_decls_3a_type_error (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "funcdecl") (v3 : B m "list funcdecl") (v4 : B m "strictness_flag") (v5 : B m "object_loc") (v6 : B m "attributes") (v7 : B m "bool") (v8 : B m "out") :
      ((m.holds (m.op "descriptor_is_accessor" [v6.val])) ∨ (((m.op "attributes_writable" [v6.val]) = (m.op "false" [])) ∨ ((m.op "attributes_enumerable" [v6.val]) = (m.op "false" [])))) →
      Family19 m (.expr v0.val v1.val (m.op "spec_binding_inst_function_decls_3a" [v2.val, v3.val, v4.val, v5.val, v7.val, v6.val]) v8.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v8.val)]
  | red_spec_binding_inst_function_decls_3a_no_error (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "funcdecl") (v3 : B m "list funcdecl") (v4 : B m "strictness_flag") (v5 : B m "object_loc") (v6 : B m "attributes") (v7 : B m "bool") (v8 : B m "out") :
      (¬ ((m.holds (m.op "descriptor_is_accessor" [v6.val])) ∨ (((m.op "attributes_writable" [v6.val]) = (m.op "false" [])) ∨ ((m.op "attributes_enumerable" [v6.val]) = (m.op "false" []))))) →
      Family19 m (.expr v0.val v1.val (m.op "spec_binding_inst_function_decls_3a" [v2.val, v3.val, v4.val, v5.val, v7.val, v6.val]) v8.val) [(.expr v0.val v1.val (m.op "spec_binding_inst_function_decls_5" [(m.op "env_loc_global_env_record" []), v2.val, v3.val, v4.val, v5.val, v7.val]) v8.val)]
  | red_spec_binding_inst_function_decls_2_true (v0 : B m "env_loc") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "funcdecl") (v5 : B m "list funcdecl") (v6 : B m "strictness_flag") (v7 : B m "object_loc") (v8 : B m "bool") (v9 : B m "out") :
      (v0.val ≠ (m.op "env_loc_global_env_record" [])) →
      Family19 m (.expr v1.val v3.val (m.op "spec_binding_inst_function_decls_2" [v0.val, v4.val, v5.val, v6.val, v7.val, v8.val, (m.op "out_ter" [v2.val, (m.op "true" [])])]) v9.val) [(.expr v2.val v3.val (m.op "spec_binding_inst_function_decls_5" [v0.val, v4.val, v5.val, v6.val, v7.val, v8.val]) v9.val)]
  | red_spec_binding_inst_function_decls_5 (v0 : B m "out") (v1 : B m "env_loc") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "funcdecl") (v5 : B m "list funcdecl") (v6 : B m "strictness_flag") (v7 : B m "object_loc") (v8 : B m "bool") (v9 : B m "out") :
      Family19 m (.expr v2.val v3.val (m.op "spec_binding_inst_function_decls_5" [v1.val, v4.val, v5.val, v6.val, v7.val, v8.val]) v9.val) [(.expr v2.val v3.val (m.op "spec_env_record_set_mutable_binding" [v1.val, (m.op "funcdecl_name" [v4.val]), (m.op "value_object" [v7.val]), v6.val]) v0.val), (.expr v2.val v3.val (m.op "spec_binding_inst_function_decls_6" [v1.val, v5.val, v6.val, v8.val, v0.val]) v9.val)]
  | red_spec_binding_inst_function_decls_6 (v0 : B m "env_loc") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "list funcdecl") (v5 : B m "strictness_flag") (v6 : B m "bool") (v7 : B m "out") :
      Family19 m (.expr v1.val v3.val (m.op "spec_binding_inst_function_decls_6" [v0.val, v4.val, v5.val, v6.val, (m.op "out_void" [v2.val])]) v7.val) [(.expr v2.val v3.val (m.op "spec_binding_inst_function_decls" [v0.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_spec_binding_inst_arg_obj (v0 : B m "strictness_flag") (v1 : B m "out") (v2 : B m "env_loc") (v3 : B m "state") (v4 : B m "execution_ctx") (v5 : B m "object_loc") (v6 : B m "list prop_name") (v7 : B m "list value") (v8 : B m "out") :
      Family19 m (.expr v3.val v4.val (m.op "spec_binding_inst_arg_obj" [v5.val, v6.val, v7.val, v2.val, v0.val]) v8.val) [(.expr v3.val v4.val (m.op "spec_create_arguments_object" [v5.val, v6.val, v7.val, (m.op "execution_ctx_variable_env" [v4.val]), v0.val]) v1.val), (.expr v3.val v4.val (m.op "spec_binding_inst_arg_obj_1" [v2.val, v0.val, v1.val]) v8.val)]
  | red_spec_binding_inst_arg_obj_1_strict (v0 : B m "out") (v1 : B m "env_loc") (v2 : B m "state") (v3 : B m "state") (v4 : B m "execution_ctx") (v5 : B m "object_loc") (v6 : B m "out") :
      Family19 m (.expr v2.val v4.val (m.op "spec_binding_inst_arg_obj_1" [v1.val, (m.op "true" []), (m.op "out_ter" [v3.val, v5.val])]) v6.val) [(.expr v3.val v4.val (m.op "spec_env_record_create_immutable_binding" [v1.val, (m.op "\"arguments\"" [])]) v0.val), (.expr v3.val v4.val (m.op "spec_binding_inst_arg_obj_2" [v1.val, v5.val, v0.val]) v6.val)]
  | red_spec_binding_inst_arg_obj_2 (v0 : B m "env_loc") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "object_loc") (v5 : B m "out") :
      Family19 m (.expr v1.val v3.val (m.op "spec_binding_inst_arg_obj_2" [v0.val, v4.val, (m.op "out_void" [v2.val])]) v5.val) [(.expr v2.val v3.val (m.op "spec_env_record_initialize_immutable_binding" [v0.val, (m.op "\"arguments\"" []), (m.op "value_object" [v4.val])]) v5.val)]
inductive Family20 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_binding_inst_arg_obj_1_not_strict (v0 : B m "env_loc") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "object_loc") (v5 : B m "out") :
      Family20 m (.expr v1.val v3.val (m.op "spec_binding_inst_arg_obj_1" [v0.val, (m.op "false" []), (m.op "out_ter" [v2.val, v4.val])]) v5.val) [(.expr v2.val v3.val (m.op "spec_env_record_create_set_mutable_binding" [v0.val, (m.op "\"arguments\"" []), (m.op "None" []), v4.val, (m.op "false" [])]) v5.val)]
  | red_spec_binding_inst_var_decls_nil (v0 : B m "env_loc") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "bool") (v4 : B m "strictness_flag") :
      Family20 m (.expr v1.val v2.val (m.op "spec_binding_inst_var_decls" [v0.val, (m.op "nil" []), v3.val, v4.val]) (m.op "out_void" [v1.val])) []
  | red_spec_binding_inst_var_decls_cons (v0 : B m "out") (v1 : B m "env_loc") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "string") (v5 : B m "list string") (v6 : B m "bool") (v7 : B m "strictness_flag") (v8 : B m "out") :
      Family20 m (.expr v2.val v3.val (m.op "spec_binding_inst_var_decls" [v1.val, (m.op "::" [v4.val, v5.val]), v6.val, v7.val]) v8.val) [(.expr v2.val v3.val (m.op "spec_env_record_has_binding" [v1.val, v4.val]) v0.val), (.expr v2.val v3.val (m.op "spec_binding_inst_var_decls_1" [v1.val, v4.val, v5.val, v6.val, v7.val, v0.val]) v8.val)]
  | red_spec_binding_inst_var_decls_1_true (v0 : B m "env_loc") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "string") (v5 : B m "list string") (v6 : B m "bool") (v7 : B m "strictness_flag") (v8 : B m "out") :
      Family20 m (.expr v1.val v3.val (m.op "spec_binding_inst_var_decls_1" [v0.val, v4.val, v5.val, v6.val, v7.val, (m.op "out_ter" [v2.val, (m.op "true" [])])]) v8.val) [(.expr v2.val v3.val (m.op "spec_binding_inst_var_decls" [v0.val, v5.val, v6.val, v7.val]) v8.val)]
  | red_spec_binding_inst_var_decls_1_false (v0 : B m "out") (v1 : B m "env_loc") (v2 : B m "state") (v3 : B m "state") (v4 : B m "execution_ctx") (v5 : B m "string") (v6 : B m "list string") (v7 : B m "bool") (v8 : B m "strictness_flag") (v9 : B m "out") :
      Family20 m (.expr v2.val v4.val (m.op "spec_binding_inst_var_decls_1" [v1.val, v5.val, v6.val, v7.val, v8.val, (m.op "out_ter" [v3.val, (m.op "false" [])])]) v9.val) [(.expr v3.val v4.val (m.op "spec_env_record_create_set_mutable_binding" [v1.val, v5.val, (m.op "Some" [v7.val]), (m.op "undef" []), v8.val]) v0.val), (.expr v3.val v4.val (m.op "spec_binding_inst_var_decls_2" [v1.val, v6.val, v7.val, v8.val, v0.val]) v9.val)]
  | red_spec_binding_inst_var_decls_2 (v0 : B m "env_loc") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "list string") (v5 : B m "bool") (v6 : B m "strictness_flag") (v7 : B m "out") :
      Family20 m (.expr v1.val v3.val (m.op "spec_binding_inst_var_decls_2" [v0.val, v4.val, v5.val, v6.val, (m.op "out_void" [v2.val])]) v7.val) [(.expr v2.val v3.val (m.op "spec_binding_inst_var_decls" [v0.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_spec_binding_inst (v0 : B m "env_loc") (v1 : B m "lexical_env") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "codetype") (v5 : B m "option object_loc") (v6 : B m "prog") (v7 : B m "list value") (v8 : B m "out") :
      ((m.op "execution_ctx_variable_env" [v3.val]) = (m.op "::" [v0.val, v1.val])) →
      Family20 m (.expr v2.val v3.val (m.op "spec_binding_inst" [v4.val, v5.val, v6.val, v7.val]) v8.val) [(.expr v2.val v3.val (m.op "spec_binding_inst_1" [v4.val, v5.val, v6.val, v7.val, v0.val]) v8.val)]
  | red_spec_binding_inst_1_function (v0 : B m "out") (v1 : B m "list prop_name") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "object_loc") (v5 : B m "prog") (v6 : B m "list value") (v7 : B m "env_loc") (v8 : B m "out") :
      (m.holds (m.op "object_method" [(m.op "object_formal_parameters_" []), v2.val, v4.val, (m.op "Some" [v1.val])])) →
      Family20 m (.expr v2.val v3.val (m.op "spec_binding_inst_1" [(m.op "codetype_func" []), (m.op "Some" [v4.val]), v5.val, v6.val, v7.val]) v8.val) [(.expr v2.val v3.val (m.op "spec_binding_inst_formal_params" [v6.val, v7.val, v1.val, (m.op "prog_intro_strictness" [v5.val])]) v0.val), (.expr v2.val v3.val (m.op "spec_binding_inst_2" [(m.op "codetype_func" []), v4.val, v5.val, v1.val, v6.val, v7.val, v0.val]) v8.val)]
  | red_spec_binding_inst_2 (v0 : B m "state") (v1 : B m "list prop_name") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "object_loc") (v5 : B m "prog") (v6 : B m "list value") (v7 : B m "env_loc") (v8 : B m "out") :
      Family20 m (.expr v0.val v3.val (m.op "spec_binding_inst_2" [(m.op "codetype_func" []), v4.val, v5.val, v1.val, v6.val, v7.val, (m.op "out_void" [v2.val])]) v8.val) [(.expr v2.val v3.val (m.op "spec_binding_inst_3" [(m.op "codetype_func" []), (m.op "Some" [v4.val]), v5.val, v1.val, v6.val, v7.val]) v8.val)]
  | red_spec_binding_inst_1_not_function (v0 : B m "env_loc") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "codetype") (v4 : B m "prog") (v5 : B m "list value") (v6 : B m "out") :
      (v3.val ≠ (m.op "codetype_func" [])) →
      Family20 m (.expr v1.val v2.val (m.op "spec_binding_inst_1" [v3.val, (m.op "None" []), v4.val, v5.val, v0.val]) v6.val) [(.expr v1.val v2.val (m.op "spec_binding_inst_3" [v3.val, (m.op "None" []), v4.val, (m.op "nil" []), v5.val, v0.val]) v6.val)]
  | red_spec_binding_inst_3 (v0 : B m "bool") (v1 : B m "env_loc") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "codetype") (v5 : B m "option object_loc") (v6 : B m "prog") (v7 : B m "list funcdecl") (v8 : B m "list prop_name") (v9 : B m "list value") (v10 : B m "out") (v11 : B m "out") :
      (v0.val = (choose (v4.val = (m.op "codetype_eval" [])) (m.op "true" []) (m.op "false" []))) →
      (v7.val = (m.op "prog_funcdecl" [v6.val])) →
      Family20 m (.expr v2.val v3.val (m.op "spec_binding_inst_3" [v4.val, v5.val, v6.val, v8.val, v9.val, v1.val]) v11.val) [(.expr v2.val v3.val (m.op "spec_binding_inst_function_decls" [v1.val, v7.val, (m.op "prog_intro_strictness" [v6.val]), v0.val]) v10.val), (.expr v2.val v3.val (m.op "spec_binding_inst_4" [v4.val, v5.val, v6.val, v8.val, v9.val, v0.val, v1.val, v10.val]) v11.val)]
  | red_spec_binding_inst_4 (v0 : B m "bool") (v1 : B m "env_loc") (v2 : B m "state") (v3 : B m "state") (v4 : B m "execution_ctx") (v5 : B m "codetype") (v6 : B m "option object_loc") (v7 : B m "prog") (v8 : B m "list prop_name") (v9 : B m "list value") (v10 : B m "out") :
      Family20 m (.expr v2.val v4.val (m.op "spec_binding_inst_4" [v5.val, v6.val, v7.val, v8.val, v9.val, v0.val, v1.val, (m.op "out_void" [v3.val])]) v10.val) [(.expr v3.val v4.val (m.op "spec_binding_inst_5" [v5.val, v6.val, v7.val, v8.val, v9.val, v0.val, v1.val]) v10.val)]
  | red_spec_binding_inst_5 (v0 : B m "out") (v1 : B m "env_loc") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "codetype") (v5 : B m "option object_loc") (v6 : B m "prog") (v7 : B m "list prop_name") (v8 : B m "list value") (v9 : B m "bool") (v10 : B m "out") :
      Family20 m (.expr v2.val v3.val (m.op "spec_binding_inst_5" [v4.val, v5.val, v6.val, v7.val, v8.val, v9.val, v1.val]) v10.val) [(.expr v2.val v3.val (m.op "spec_env_record_has_binding" [v1.val, (m.op "\"arguments\"" [])]) v0.val), (.expr v2.val v3.val (m.op "spec_binding_inst_6" [v4.val, v5.val, v6.val, v7.val, v8.val, v9.val, v1.val, v0.val]) v10.val)]
  | red_spec_binding_inst_6_arguments (v0 : B m "out") (v1 : B m "env_loc") (v2 : B m "state") (v3 : B m "state") (v4 : B m "execution_ctx") (v5 : B m "object_loc") (v6 : B m "prog") (v7 : B m "list prop_name") (v8 : B m "list value") (v9 : B m "bool") (v10 : B m "out") :
      Family20 m (.expr v2.val v4.val (m.op "spec_binding_inst_6" [(m.op "codetype_func" []), (m.op "Some" [v5.val]), v6.val, v7.val, v8.val, v9.val, v1.val, (m.op "out_ter" [v3.val, (m.op "false" [])])]) v10.val) [(.expr v3.val v4.val (m.op "spec_binding_inst_arg_obj" [v5.val, v7.val, v8.val, v1.val, (m.op "prog_intro_strictness" [v6.val])]) v0.val), (.expr v3.val v4.val (m.op "spec_binding_inst_7" [v6.val, v9.val, v1.val, v0.val]) v10.val)]
  | red_spec_binding_inst_7 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "prog") (v4 : B m "bool") (v5 : B m "env_loc") (v6 : B m "out") :
      Family20 m (.expr v0.val v2.val (m.op "spec_binding_inst_7" [v3.val, v4.val, v5.val, (m.op "out_void" [v1.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_binding_inst_8" [v3.val, v4.val, v5.val]) v6.val)]
  | red_spec_binding_inst_6_no_arguments (v0 : B m "env_loc") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "codetype") (v5 : B m "option object_loc") (v6 : B m "prog") (v7 : B m "list prop_name") (v8 : B m "list value") (v9 : B m "bool") (v10 : B m "bool") (v11 : B m "out") :
      (¬ ((v4.val = (m.op "codetype_func" [])) ∧ (v10.val = (m.op "false" [])))) →
      Family20 m (.expr v1.val v3.val (m.op "spec_binding_inst_6" [v4.val, v5.val, v6.val, v7.val, v8.val, v9.val, v0.val, (m.op "out_ter" [v2.val, v10.val])]) v11.val) [(.expr v2.val v3.val (m.op "spec_binding_inst_8" [v6.val, v9.val, v0.val]) v11.val)]
  | red_spec_binding_inst_8 (v0 : B m "state") (v1 : B m "env_loc") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "prog") (v5 : B m "bool") (v6 : B m "out") :
      Family20 m (.expr v0.val v3.val (m.op "spec_binding_inst_8" [v4.val, v5.val, v1.val]) v6.val) [(.expr v2.val v3.val (m.op "spec_binding_inst_var_decls" [v1.val, (m.op "prog_vardecl" [v4.val]), v5.val, (m.op "prog_intro_strictness" [v4.val])]) v6.val)]
  | red_spec_make_arg_getter (v0 : B m "string") (v1 : B m "funcbody") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "prop_name") (v5 : B m "lexical_env") (v6 : B m "out") :
      (v0.val = (m.op "++" [(m.op "\"return \"" []), (m.op "++" [v4.val, (m.op "\";\"" [])])])) →
      (v1.val = (m.op "funcbody_intro" [(m.op "prog_intro" [(m.op "true" []), (m.op "::" [(m.op "element_stat" [(m.op "stat_return" [(m.op "Some" [(m.op "expr_identifier" [v4.val])])])]), (m.op "nil" [])])]), v0.val])) →
      Family20 m (.expr v2.val v3.val (m.op "spec_make_arg_getter" [v4.val, v5.val]) v6.val) [(.expr v2.val v3.val (m.op "spec_creating_function_object" [(m.op "nil" []), v1.val, v5.val, (m.op "true" [])]) v6.val)]
  | red_spec_make_arg_setter (v0 : B m "string") (v1 : B m "string") (v2 : B m "funcbody") (v3 : B m "state") (v4 : B m "execution_ctx") (v5 : B m "prop_name") (v6 : B m "lexical_env") (v7 : B m "out") :
      (v0.val = (m.op "++" [v5.val, (m.op "\"_arg\"" [])])) →
      (v1.val = (m.op "++" [v5.val, (m.op "++" [(m.op "\" = \"" []), (m.op "++" [v0.val, (m.op "\";\"" [])])])])) →
      (v2.val = (m.op "funcbody_intro" [(m.op "prog_intro" [(m.op "true" []), (m.op "::" [(m.op "element_stat" [(m.op "expr_assign" [(m.op "expr_identifier" [v5.val]), (m.op "None" []), (m.op "expr_identifier" [v0.val])])]), (m.op "nil" [])])]), v1.val])) →
      Family20 m (.expr v3.val v4.val (m.op "spec_make_arg_setter" [v5.val, v6.val]) v7.val) [(.expr v3.val v4.val (m.op "spec_creating_function_object" [(m.op "::" [v0.val, (m.op "nil" [])]), v2.val, v6.val, (m.op "true" [])]) v7.val)]
  | red_spec_object_get_args_obj (v0 : B m "object_loc") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "object_loc") (v5 : B m "prop_name") (v6 : B m "out") (v7 : B m "specret full_descriptor") :
      (m.holds (m.op "object_method" [(m.op "object_parameter_map_" []), v1.val, v4.val, (m.op "Some" [v0.val])])) →
      Family20 m (.expr v1.val v2.val (m.op "spec_object_get_1" [(m.op "builtin_get_args_obj" []), v3.val, v4.val, v5.val]) v6.val) [(.spec v1.val v2.val (m.op "spec_object_get_own_prop" [v0.val, v5.val]) v7.val), (.expr v1.val v2.val (m.op "spec_args_obj_get_1" [v3.val, v4.val, v5.val, v0.val, v7.val]) v6.val)]
  | red_spec_object_get_args_obj_1_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "object_loc") (v5 : B m "prop_name") (v6 : B m "object_loc") (v7 : B m "out") :
      Family20 m (.expr v1.val v2.val (m.op "spec_args_obj_get_1" [v3.val, v4.val, v5.val, v6.val, (m.op "ret" [v0.val, (m.op "full_descriptor_undef" [])])]) v7.val) [(.expr v0.val v2.val (m.op "spec_object_get_1" [(m.op "builtin_get_function" []), v3.val, v4.val, v5.val]) v7.val)]
  | red_spec_object_get_args_obj_1_attrs (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "object_loc") (v5 : B m "prop_name") (v6 : B m "object_loc") (v7 : B m "attributes") (v8 : B m "out") :
      Family20 m (.expr v1.val v2.val (m.op "spec_args_obj_get_1" [v3.val, v4.val, v5.val, v6.val, (m.op "ret" [v0.val, (m.op "full_descriptor_some" [v7.val])])]) v8.val) [(.expr v0.val v2.val (m.op "spec_object_get" [v6.val, v5.val]) v8.val)]
  | red_spec_object_define_own_prop_args_obj (v0 : B m "object_loc") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "out") (v8 : B m "specret full_descriptor") :
      (m.holds (m.op "object_method" [(m.op "object_parameter_map_" []), v1.val, v3.val, (m.op "Some" [v0.val])])) →
      Family20 m (.expr v1.val v2.val (m.op "spec_object_define_own_prop_1" [(m.op "builtin_define_own_prop_args_obj" []), v3.val, v4.val, v5.val, v6.val]) v7.val) [(.spec v1.val v2.val (m.op "spec_object_get_own_prop" [v0.val, v4.val]) v8.val), (.expr v1.val v2.val (m.op "spec_args_obj_define_own_prop_1" [v3.val, v4.val, v5.val, v6.val, v0.val, v8.val]) v7.val)]
  | red_spec_object_define_own_prop_args_obj_1 (v0 : B m "out") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "object_loc") (v5 : B m "prop_name") (v6 : B m "descriptor") (v7 : B m "bool") (v8 : B m "object_loc") (v9 : B m "full_descriptor") (v10 : B m "out") :
      Family20 m (.expr v2.val v3.val (m.op "spec_args_obj_define_own_prop_1" [v4.val, v5.val, v6.val, v7.val, v8.val, (m.op "ret" [v1.val, v9.val])]) v10.val) [(.expr v1.val v3.val (m.op "spec_object_define_own_prop_1" [(m.op "builtin_define_own_prop_default" []), v4.val, v5.val, v6.val, (m.op "false" [])]) v0.val), (.expr v1.val v3.val (m.op "spec_args_obj_define_own_prop_2" [v4.val, v5.val, v6.val, v7.val, v8.val, v9.val, v0.val]) v10.val)]
inductive Family21 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_object_define_own_prop_args_obj_2_false (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "descriptor") (v5 : B m "bool") (v6 : B m "object_loc") (v7 : B m "full_descriptor") (v8 : B m "state") (v9 : B m "out") :
      Family21 m (.expr v0.val v1.val (m.op "spec_args_obj_define_own_prop_2" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val, (m.op "out_ter" [v8.val, (m.op "false" [])])]) v9.val) [(.expr v8.val v1.val (m.op "spec_object_define_own_prop_reject" [v5.val]) v9.val)]
  | red_spec_object_define_own_prop_args_obj_2_true_acc (v0 : B m "out") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "object_loc") (v8 : B m "attributes") (v9 : B m "state") (v10 : B m "out") :
      (m.holds (m.op "descriptor_is_accessor" [v5.val])) →
      Family21 m (.expr v1.val v2.val (m.op "spec_args_obj_define_own_prop_2" [v3.val, v4.val, v5.val, v6.val, v7.val, (m.op "full_descriptor_some" [v8.val]), (m.op "out_ter" [v9.val, (m.op "true" [])])]) v10.val) [(.expr v9.val v2.val (m.op "spec_object_delete" [v7.val, v4.val, (m.op "false" [])]) v0.val), (.expr v9.val v2.val (m.op "spec_args_obj_define_own_prop_5" [v0.val]) v10.val)]
  | red_spec_object_define_own_prop_args_obj_2_true_not_acc_some (v0 : B m "value") (v1 : B m "out") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "object_loc") (v5 : B m "prop_name") (v6 : B m "descriptor") (v7 : B m "bool") (v8 : B m "object_loc") (v9 : B m "attributes") (v10 : B m "state") (v11 : B m "out") :
      (¬ (m.holds (m.op "descriptor_is_accessor" [v6.val]))) →
      ((m.op "descriptor_value" [v6.val]) = (m.op "Some" [v0.val])) →
      Family21 m (.expr v2.val v3.val (m.op "spec_args_obj_define_own_prop_2" [v4.val, v5.val, v6.val, v7.val, v8.val, (m.op "full_descriptor_some" [v9.val]), (m.op "out_ter" [v10.val, (m.op "true" [])])]) v11.val) [(.expr v10.val v3.val (m.op "spec_object_put" [v8.val, v5.val, v0.val, v7.val]) v1.val), (.expr v10.val v3.val (m.op "spec_args_obj_define_own_prop_3" [v4.val, v5.val, v6.val, v7.val, v8.val, v1.val]) v11.val)]
  | red_spec_object_define_own_prop_args_obj_3 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "descriptor") (v5 : B m "bool") (v6 : B m "object_loc") (v7 : B m "state") (v8 : B m "out") :
      Family21 m (.expr v0.val v1.val (m.op "spec_args_obj_define_own_prop_3" [v2.val, v3.val, v4.val, v5.val, v6.val, (m.op "out_void" [v7.val])]) v8.val) [(.expr v7.val v1.val (m.op "spec_args_obj_define_own_prop_4" [v2.val, v3.val, v4.val, v5.val, v6.val]) v8.val)]
  | red_spec_object_define_own_prop_args_obj_2_true_not_acc_none (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "descriptor") (v5 : B m "bool") (v6 : B m "object_loc") (v7 : B m "attributes") (v8 : B m "state") (v9 : B m "out") :
      (¬ (m.holds (m.op "descriptor_is_accessor" [v4.val]))) →
      ((m.op "descriptor_value" [v4.val]) = (m.op "None" [])) →
      Family21 m (.expr v0.val v1.val (m.op "spec_args_obj_define_own_prop_2" [v2.val, v3.val, v4.val, v5.val, v6.val, (m.op "full_descriptor_some" [v7.val]), (m.op "out_ter" [v8.val, (m.op "true" [])])]) v9.val) [(.expr v8.val v1.val (m.op "spec_args_obj_define_own_prop_4" [v2.val, v3.val, v4.val, v5.val, v6.val]) v9.val)]
  | red_spec_object_define_own_prop_args_obj_4_false (v0 : B m "out") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "descriptor") (v6 : B m "bool") (v7 : B m "object_loc") (v8 : B m "out") :
      ((m.op "descriptor_writable" [v5.val]) = (m.op "Some" [(m.op "false" [])])) →
      Family21 m (.expr v1.val v2.val (m.op "spec_args_obj_define_own_prop_4" [v3.val, v4.val, v5.val, v6.val, v7.val]) v8.val) [(.expr v1.val v2.val (m.op "spec_object_delete" [v7.val, v4.val, (m.op "false" [])]) v0.val), (.expr v1.val v2.val (m.op "spec_args_obj_define_own_prop_5" [v0.val]) v8.val)]
  | red_spec_object_define_own_prop_args_obj_5 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "state") (v3 : B m "bool") (v4 : B m "out") :
      Family21 m (.expr v0.val v1.val (m.op "spec_args_obj_define_own_prop_5" [(m.op "out_ter" [v2.val, v3.val])]) v4.val) [(.expr v2.val v1.val (m.op "spec_args_obj_define_own_prop_6" []) v4.val)]
  | red_spec_object_define_own_prop_args_obj_4_not_false (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "descriptor") (v5 : B m "bool") (v6 : B m "object_loc") (v7 : B m "out") :
      ((m.op "descriptor_writable" [v4.val]) ≠ (m.op "Some" [(m.op "false" [])])) →
      Family21 m (.expr v0.val v1.val (m.op "spec_args_obj_define_own_prop_4" [v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_args_obj_define_own_prop_6" []) v7.val)]
  | red_spec_object_define_own_prop_args_obj_2_true_undef (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "descriptor") (v5 : B m "bool") (v6 : B m "object_loc") (v7 : B m "state") (v8 : B m "out") :
      Family21 m (.expr v0.val v1.val (m.op "spec_args_obj_define_own_prop_2" [v2.val, v3.val, v4.val, v5.val, v6.val, (m.op "full_descriptor_undef" []), (m.op "out_ter" [v7.val, (m.op "true" [])])]) v8.val) [(.expr v7.val v1.val (m.op "spec_args_obj_define_own_prop_6" []) v8.val)]
  | red_spec_object_define_own_prop_args_obj_6 (v0 : B m "state") (v1 : B m "execution_ctx") :
      Family21 m (.expr v0.val v1.val (m.op "spec_args_obj_define_own_prop_6" []) (m.op "out_ter" [v0.val, (m.op "true" [])])) []
  | red_spec_object_delete_args_obj (v0 : B m "object_loc") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "bool") (v6 : B m "out") (v7 : B m "specret full_descriptor") :
      (m.holds (m.op "object_method" [(m.op "object_parameter_map_" []), v1.val, v3.val, (m.op "Some" [v0.val])])) →
      Family21 m (.expr v1.val v2.val (m.op "spec_object_delete_1" [(m.op "builtin_delete_args_obj" []), v3.val, v4.val, v5.val]) v6.val) [(.spec v1.val v2.val (m.op "spec_object_get_own_prop" [v0.val, v4.val]) v7.val), (.expr v1.val v2.val (m.op "spec_args_obj_delete_1" [v3.val, v4.val, v5.val, v0.val, v7.val]) v6.val)]
  | red_spec_object_delete_args_obj_1 (v0 : B m "out") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "object_loc") (v5 : B m "prop_name") (v6 : B m "bool") (v7 : B m "object_loc") (v8 : B m "full_descriptor") (v9 : B m "out") :
      Family21 m (.expr v2.val v3.val (m.op "spec_args_obj_delete_1" [v4.val, v5.val, v6.val, v7.val, (m.op "ret" [v1.val, v8.val])]) v9.val) [(.expr v1.val v3.val (m.op "spec_object_delete_1" [(m.op "builtin_delete_default" []), v4.val, v5.val, v6.val]) v0.val), (.expr v1.val v3.val (m.op "spec_args_obj_delete_2" [v4.val, v5.val, v6.val, v7.val, v8.val, v0.val]) v9.val)]
  | red_spec_object_delete_args_obj_2_if (v0 : B m "out") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "bool") (v6 : B m "object_loc") (v7 : B m "attributes") (v8 : B m "state") (v9 : B m "out") :
      Family21 m (.expr v1.val v2.val (m.op "spec_args_obj_delete_2" [v3.val, v4.val, v5.val, v6.val, (m.op "full_descriptor_some" [v7.val]), (m.op "out_ter" [v8.val, (m.op "true" [])])]) v9.val) [(.expr v8.val v2.val (m.op "spec_object_delete" [v6.val, v4.val, (m.op "false" [])]) v0.val), (.expr v8.val v2.val (m.op "spec_args_obj_delete_3" [v0.val]) v9.val)]
  | red_spec_object_delete_args_obj_3 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "state") (v3 : B m "bool") (v4 : B m "out") :
      Family21 m (.expr v0.val v1.val (m.op "spec_args_obj_delete_3" [(m.op "out_ter" [v2.val, v3.val])]) v4.val) [(.expr v2.val v1.val (m.op "spec_args_obj_delete_4" [(m.op "true" [])]) v4.val)]
  | red_spec_object_delete_args_obj_2_else (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "bool") (v5 : B m "object_loc") (v6 : B m "full_descriptor") (v7 : B m "state") (v8 : B m "bool") (v9 : B m "out") :
      ((v8.val = (m.op "false" [])) ∨ (v6.val = (m.op "full_descriptor_undef" []))) →
      Family21 m (.expr v0.val v1.val (m.op "spec_args_obj_delete_2" [v2.val, v3.val, v4.val, v5.val, v6.val, (m.op "out_ter" [v7.val, v8.val])]) v9.val) [(.expr v7.val v1.val (m.op "spec_args_obj_delete_4" [v8.val]) v9.val)]
  | red_spec_object_delete_args_obj_4 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "bool") :
      Family21 m (.expr v0.val v1.val (m.op "spec_args_obj_delete_4" [v2.val]) (m.op "out_ter" [v0.val, v2.val])) []
  | red_spec_arguments_object_map (v0 : B m "out") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "list prop_name") (v5 : B m "list value") (v6 : B m "lexical_env") (v7 : B m "strictness_flag") (v8 : B m "out") :
      Family21 m (.expr v1.val v2.val (m.op "spec_arguments_object_map" [v3.val, v4.val, v5.val, v6.val, v7.val]) v8.val) [(.expr v1.val v2.val (m.op "spec_construct_prealloc" [(m.op "prealloc_object" []), (m.op "nil" [])]) v0.val), (.expr v1.val v2.val (m.op "spec_arguments_object_map_1" [v3.val, v4.val, v5.val, v6.val, v7.val, v0.val]) v8.val)]
  | red_spec_arguments_object_map_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "list prop_name") (v5 : B m "list value") (v6 : B m "lexical_env") (v7 : B m "strictness_flag") (v8 : B m "object_loc") (v9 : B m "out") :
      Family21 m (.expr v1.val v2.val (m.op "spec_arguments_object_map_1" [v3.val, v4.val, v5.val, v6.val, v7.val, (m.op "out_ter" [v0.val, v8.val])]) v9.val) [(.expr v0.val v2.val (m.op "spec_arguments_object_map_2" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, (m.op "nil" []), (m.op "-" [(m.op "length" [v5.val]), (m.op "1" [])])]) v9.val)]
  | red_spec_arguments_object_map_2_negative (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list prop_name") (v4 : B m "list value") (v5 : B m "lexical_env") (v6 : B m "strictness_flag") (v7 : B m "object_loc") (v8 : B m "list string") (v9 : B m "int") (v10 : B m "out") :
      (m.holds (m.op "<" [v9.val, (m.op "0" [])])) →
      Family21 m (.expr v0.val v1.val (m.op "spec_arguments_object_map_2" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, v9.val]) v10.val) [(.expr v0.val v1.val (m.op "spec_arguments_object_map_8" [v2.val, v7.val, v8.val]) v10.val)]
  | red_spec_arguments_object_map_2_positive (v0 : B m "attributes") (v1 : B m "out") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "object_loc") (v5 : B m "list prop_name") (v6 : B m "list value") (v7 : B m "lexical_env") (v8 : B m "strictness_flag") (v9 : B m "object_loc") (v10 : B m "list string") (v11 : B m "int") (v12 : B m "value") (v13 : B m "out") :
      (m.holds (m.op "ZNth" [v11.val, v6.val, v12.val])) →
      (v0.val = (m.op "attributes_data_intro_all_true" [v12.val])) →
      Family21 m (.expr v2.val v3.val (m.op "spec_arguments_object_map_2" [v4.val, v5.val, v6.val, v7.val, v8.val, v9.val, v10.val, v11.val]) v13.val) [(.expr v2.val v3.val (m.op "spec_object_define_own_prop" [v4.val, (m.op "convert_prim_to_string" [v11.val]), v0.val, (m.op "false" [])]) v1.val), (.expr v2.val v3.val (m.op "spec_arguments_object_map_3" [v4.val, v5.val, v6.val, v7.val, v8.val, v9.val, v10.val, v11.val, v1.val]) v13.val)]
  | red_spec_arguments_object_map_3_next (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list prop_name") (v4 : B m "list value") (v5 : B m "lexical_env") (v6 : B m "strictness_flag") (v7 : B m "object_loc") (v8 : B m "list string") (v9 : B m "int") (v10 : B m "state") (v11 : B m "bool") (v12 : B m "out") :
      (m.holds (m.op ">=" [v9.val, (m.op "length" [v3.val])])) →
      Family21 m (.expr v0.val v1.val (m.op "spec_arguments_object_map_3" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, v9.val, (m.op "out_ter" [v10.val, v11.val])]) v12.val) [(.expr v10.val v1.val (m.op "spec_arguments_object_map_2" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, (m.op "-" [v9.val, (m.op "1" [])])]) v12.val)]
  | red_spec_arguments_object_map_3_cont_next (v0 : B m "prop_name") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "list prop_name") (v5 : B m "list value") (v6 : B m "lexical_env") (v7 : B m "strictness_flag") (v8 : B m "object_loc") (v9 : B m "list string") (v10 : B m "int") (v11 : B m "state") (v12 : B m "bool") (v13 : B m "out") :
      (m.holds (m.op "ZNth" [v10.val, v4.val, v0.val])) →
      ((v7.val = (m.op "true" [])) ∨ (m.holds (m.op "Mem" [v0.val, v9.val]))) →
      Family21 m (.expr v1.val v2.val (m.op "spec_arguments_object_map_3" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, v9.val, v10.val, (m.op "out_ter" [v11.val, v12.val])]) v13.val) [(.expr v11.val v2.val (m.op "spec_arguments_object_map_2" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, v9.val, (m.op "-" [v10.val, (m.op "1" [])])]) v13.val)]
  | red_spec_arguments_object_map_3_cont_cont (v0 : B m "prop_name") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "list prop_name") (v5 : B m "list value") (v6 : B m "lexical_env") (v7 : B m "strictness_flag") (v8 : B m "object_loc") (v9 : B m "list string") (v10 : B m "int") (v11 : B m "state") (v12 : B m "bool") (v13 : B m "out") :
      (m.holds (m.op "ZNth" [v10.val, v4.val, v0.val])) →
      ((v7.val = (m.op "false" [])) ∧ (¬ (m.holds (m.op "Mem" [v0.val, v9.val])))) →
      Family21 m (.expr v1.val v2.val (m.op "spec_arguments_object_map_3" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, v9.val, v10.val, (m.op "out_ter" [v11.val, v12.val])]) v13.val) [(.expr v11.val v2.val (m.op "spec_arguments_object_map_4" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, v9.val, v10.val, v0.val]) v13.val)]
  | red_spec_arguments_object_map_4 (v0 : B m "out") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "list prop_name") (v5 : B m "list value") (v6 : B m "lexical_env") (v7 : B m "strictness_flag") (v8 : B m "object_loc") (v9 : B m "list string") (v10 : B m "int") (v11 : B m "prop_name") (v12 : B m "out") :
      Family21 m (.expr v1.val v2.val (m.op "spec_arguments_object_map_4" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, v9.val, v10.val, v11.val]) v12.val) [(.expr v1.val v2.val (m.op "spec_make_arg_getter" [v11.val, v6.val]) v0.val), (.expr v1.val v2.val (m.op "spec_arguments_object_map_5" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, (m.op "::" [v11.val, v9.val]), v10.val, v11.val, v0.val]) v12.val)]
inductive Family22 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_arguments_object_map_5 (v0 : B m "out") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "list prop_name") (v5 : B m "list value") (v6 : B m "lexical_env") (v7 : B m "strictness_flag") (v8 : B m "object_loc") (v9 : B m "list string") (v10 : B m "int") (v11 : B m "prop_name") (v12 : B m "state") (v13 : B m "object_loc") (v14 : B m "out") :
      Family22 m (.expr v1.val v2.val (m.op "spec_arguments_object_map_5" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, v9.val, v10.val, v11.val, (m.op "out_ter" [v12.val, v13.val])]) v14.val) [(.expr v12.val v2.val (m.op "spec_make_arg_setter" [v11.val, v6.val]) v0.val), (.expr v12.val v2.val (m.op "spec_arguments_object_map_6" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, v9.val, v10.val, v13.val, v0.val]) v14.val)]
  | red_spec_arguments_object_map_6 (v0 : B m "attributes") (v1 : B m "out") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "object_loc") (v5 : B m "list prop_name") (v6 : B m "list value") (v7 : B m "lexical_env") (v8 : B m "strictness_flag") (v9 : B m "object_loc") (v10 : B m "list string") (v11 : B m "int") (v12 : B m "object_loc") (v13 : B m "state") (v14 : B m "object_loc") (v15 : B m "out") :
      (v0.val = (m.op "attributes_accessor_intro" [(m.op "value_object" [v12.val]), (m.op "value_object" [v14.val]), (m.op "false" []), (m.op "true" [])])) →
      Family22 m (.expr v2.val v3.val (m.op "spec_arguments_object_map_6" [v4.val, v5.val, v6.val, v7.val, v8.val, v9.val, v10.val, v11.val, v12.val, (m.op "out_ter" [v13.val, v14.val])]) v15.val) [(.expr v13.val v3.val (m.op "spec_object_define_own_prop" [v9.val, (m.op "convert_prim_to_string" [v11.val]), v0.val, (m.op "false" [])]) v1.val), (.expr v13.val v3.val (m.op "spec_arguments_object_map_7" [v4.val, v5.val, v6.val, v7.val, v8.val, v9.val, v10.val, v11.val, v1.val]) v15.val)]
  | red_spec_arguments_object_map_7 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list prop_name") (v4 : B m "list value") (v5 : B m "lexical_env") (v6 : B m "strictness_flag") (v7 : B m "object_loc") (v8 : B m "list string") (v9 : B m "int") (v10 : B m "state") (v11 : B m "bool") (v12 : B m "out") :
      Family22 m (.expr v0.val v1.val (m.op "spec_arguments_object_map_7" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, v9.val, (m.op "out_ter" [v10.val, v11.val])]) v12.val) [(.expr v10.val v1.val (m.op "spec_arguments_object_map_2" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, (m.op "-" [v9.val, (m.op "1" [])])]) v12.val)]
  | red_spec_arguments_object_map_8_cons (v0 : B m "object") (v1 : B m "object") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "object_loc") (v5 : B m "object_loc") (v6 : B m "list string") (v7 : B m "state") :
      (v6.val ≠ (m.op "nil" [])) →
      (m.holds (m.op "object_binds" [v2.val, v4.val, v0.val])) →
      (v1.val = (m.op "object_for_args_object" [v0.val, v5.val, (m.op "builtin_get_args_obj" []), (m.op "builtin_get_own_prop_args_obj" []), (m.op "builtin_define_own_prop_args_obj" []), (m.op "builtin_delete_args_obj" [])])) →
      (v7.val = (m.op "object_write" [v2.val, v4.val, v1.val])) →
      Family22 m (.expr v2.val v3.val (m.op "spec_arguments_object_map_8" [v4.val, v5.val, v6.val]) (m.op "out_void" [v7.val])) []
  | red_spec_arguments_object_map_8_nil (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "object_loc") :
      Family22 m (.expr v0.val v1.val (m.op "spec_arguments_object_map_8" [v2.val, v3.val, (m.op "nil" [])]) (m.op "out_void" [v0.val])) []
  | red_spec_create_arguments_object (v0 : B m "object") (v1 : B m "object_loc") (v2 : B m "state") (v3 : B m "attributes") (v4 : B m "out") (v5 : B m "state") (v6 : B m "execution_ctx") (v7 : B m "object_loc") (v8 : B m "list prop_name") (v9 : B m "list value") (v10 : B m "lexical_env") (v11 : B m "strictness_flag") (v12 : B m "out") :
      (v0.val = (m.op "object_new" [(m.op "prealloc_object_proto" []), (m.op "\"Arguments\"" [])])) →
      ((m.op "," [v1.val, v2.val]) = (m.op "object_alloc" [v5.val, v0.val])) →
      (v3.val = (m.op "attributes_data_intro" [(m.op "JsNumber.of_int" [(m.op "length" [v9.val])]), (m.op "true" []), (m.op "false" []), (m.op "true" [])])) →
      Family22 m (.expr v5.val v6.val (m.op "spec_create_arguments_object" [v7.val, v8.val, v9.val, v10.val, v11.val]) v12.val) [(.expr v2.val v6.val (m.op "spec_object_define_own_prop" [v1.val, (m.op "\"length\"" []), v3.val, (m.op "false" [])]) v4.val), (.expr v2.val v6.val (m.op "spec_create_arguments_object_1" [v7.val, v8.val, v9.val, v10.val, v11.val, v1.val, v4.val]) v12.val)]
  | red_spec_create_arguments_object_1 (v0 : B m "out") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "list prop_name") (v5 : B m "list value") (v6 : B m "lexical_env") (v7 : B m "strictness_flag") (v8 : B m "object_loc") (v9 : B m "state") (v10 : B m "bool") (v11 : B m "out") :
      Family22 m (.expr v1.val v2.val (m.op "spec_create_arguments_object_1" [v3.val, v4.val, v5.val, v6.val, v7.val, v8.val, (m.op "out_ter" [v9.val, v10.val])]) v11.val) [(.expr v9.val v2.val (m.op "spec_arguments_object_map" [v8.val, v4.val, v5.val, v6.val, v7.val]) v0.val), (.expr v9.val v2.val (m.op "spec_create_arguments_object_2" [v3.val, v7.val, v8.val, v0.val]) v11.val)]
  | red_spec_create_arguments_object_2_non_strict (v0 : B m "attributes") (v1 : B m "out") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "object_loc") (v5 : B m "object_loc") (v6 : B m "state") (v7 : B m "out") :
      (v0.val = (m.op "attributes_data_intro" [(m.op "value_object" [v4.val]), (m.op "true" []), (m.op "false" []), (m.op "true" [])])) →
      Family22 m (.expr v2.val v3.val (m.op "spec_create_arguments_object_2" [v4.val, (m.op "false" []), v5.val, (m.op "out_void" [v6.val])]) v7.val) [(.expr v6.val v3.val (m.op "spec_object_define_own_prop" [v5.val, (m.op "\"callee\"" []), v0.val, (m.op "false" [])]) v1.val), (.expr v6.val v3.val (m.op "spec_create_arguments_object_4" [v5.val, v1.val]) v7.val)]
  | red_spec_create_arguments_object_2_strict (v0 : B m "value") (v1 : B m "attributes") (v2 : B m "out") (v3 : B m "state") (v4 : B m "execution_ctx") (v5 : B m "object_loc") (v6 : B m "object_loc") (v7 : B m "state") (v8 : B m "out") :
      (v0.val = (m.op "value_object" [(m.op "prealloc_throw_type_error" [])])) →
      (v1.val = (m.op "attributes_accessor_intro" [v0.val, v0.val, (m.op "false" []), (m.op "false" [])])) →
      Family22 m (.expr v3.val v4.val (m.op "spec_create_arguments_object_2" [v5.val, (m.op "true" []), v6.val, (m.op "out_void" [v7.val])]) v8.val) [(.expr v7.val v4.val (m.op "spec_object_define_own_prop" [v6.val, (m.op "\"caller\"" []), v1.val, (m.op "false" [])]) v2.val), (.expr v7.val v4.val (m.op "spec_create_arguments_object_3" [v6.val, v0.val, v1.val, v2.val]) v8.val)]
  | red_spec_create_arguments_object_3 (v0 : B m "out") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "attributes") (v6 : B m "state") (v7 : B m "bool") (v8 : B m "out") :
      Family22 m (.expr v1.val v2.val (m.op "spec_create_arguments_object_3" [v3.val, v4.val, v5.val, (m.op "out_ter" [v6.val, v7.val])]) v8.val) [(.expr v6.val v2.val (m.op "spec_object_define_own_prop" [v3.val, (m.op "\"callee\"" []), v5.val, (m.op "false" [])]) v0.val), (.expr v6.val v2.val (m.op "spec_create_arguments_object_4" [v3.val, v0.val]) v8.val)]
  | red_spec_create_arguments_object_4 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "state") (v4 : B m "bool") :
      Family22 m (.expr v0.val v1.val (m.op "spec_create_arguments_object_4" [v2.val, (m.op "out_ter" [v3.val, v4.val])]) (m.op "out_ter" [v3.val, v2.val])) []
  | red_spec_creating_function_object_proto (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "out") (v4 : B m "out") :
      Family22 m (.expr v0.val v1.val (m.op "spec_creating_function_object_proto" [v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_construct_prealloc" [(m.op "prealloc_object" []), (m.op "nil" [])]) v3.val), (.expr v0.val v1.val (m.op "spec_creating_function_object_proto_1" [v2.val, v3.val]) v4.val)]
  | red_spec_creating_function_object_proto_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "object_loc") (v5 : B m "out") (v6 : B m "out") :
      Family22 m (.expr v0.val v2.val (m.op "spec_creating_function_object_proto_1" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop" [v4.val, (m.op "\"constructor\"" []), (m.op "attributes_data_intro" [(m.op "value_object" [v3.val]), (m.op "true" []), (m.op "false" []), (m.op "true" [])]), (m.op "false" [])]) v5.val), (.expr v1.val v2.val (m.op "spec_creating_function_object_proto_2" [v3.val, v4.val, v5.val]) v6.val)]
  | red_spec_creating_function_object_proto_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "object_loc") (v5 : B m "bool") (v6 : B m "out") :
      Family22 m (.expr v0.val v2.val (m.op "spec_creating_function_object_proto_2" [v3.val, v4.val, (m.op "out_ter" [v1.val, v5.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop" [v3.val, (m.op "\"prototype\"" []), (m.op "attributes_data_intro" [(m.op "value_object" [v4.val]), (m.op "true" []), (m.op "false" []), (m.op "false" [])]), (m.op "false" [])]) v6.val)]
  | red_spec_creating_function_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "state") (v3 : B m "object") (v4 : B m "object") (v5 : B m "object") (v6 : B m "object") (v7 : B m "attributes") (v8 : B m "object_loc") (v9 : B m "list string") (v10 : B m "funcbody") (v11 : B m "lexical_env") (v12 : B m "strictness_flag") (v13 : B m "out") (v14 : B m "out") :
      (v3.val = (m.op "object_new" [(m.op "prealloc_function_proto" []), (m.op "\"Function\"" [])])) →
      (v4.val = (m.op "object_with_get" [v3.val, (m.op "builtin_get_function" [])])) →
      (v5.val = (m.op "object_with_invokation" [v4.val, (m.op "Some" [(m.op "construct_default" [])]), (m.op "Some" [(m.op "call_default" [])]), (m.op "Some" [(m.op "builtin_has_instance_function" [])])])) →
      (v6.val = (m.op "object_with_details" [v5.val, (m.op "Some" [v11.val]), (m.op "Some" [v9.val]), (m.op "Some" [v10.val]), (m.op "None" []), (m.op "None" []), (m.op "None" []), (m.op "None" [])])) →
      ((m.op "," [v8.val, v2.val]) = (m.op "object_alloc" [v0.val, v6.val])) →
      (v7.val = (m.op "attributes_data_intro" [(m.op "JsNumber.of_int" [(m.op "length" [v9.val])]), (m.op "false" []), (m.op "false" []), (m.op "false" [])])) →
      Family22 m (.expr v0.val v1.val (m.op "spec_creating_function_object" [v9.val, v10.val, v11.val, v12.val]) v14.val) [(.expr v2.val v1.val (m.op "spec_object_define_own_prop" [v8.val, (m.op "\"length\"" []), v7.val, (m.op "false" [])]) v13.val), (.expr v2.val v1.val (m.op "spec_creating_function_object_1" [v12.val, v8.val, v13.val]) v14.val)]
  | red_spec_creating_function_object_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "strictness_flag") (v4 : B m "object_loc") (v5 : B m "bool") (v6 : B m "out") (v7 : B m "out") :
      Family22 m (.expr v0.val v2.val (m.op "spec_creating_function_object_1" [v3.val, v4.val, (m.op "out_ter" [v1.val, v5.val])]) v7.val) [(.expr v1.val v2.val (m.op "spec_creating_function_object_proto" [v4.val]) v6.val), (.expr v1.val v2.val (m.op "spec_creating_function_object_2" [v3.val, v4.val, v6.val]) v7.val)]
  | red_spec_creating_function_object_2_not_strict (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "bool") :
      Family22 m (.expr v0.val v2.val (m.op "spec_creating_function_object_2" [(m.op "false" []), v3.val, (m.op "out_ter" [v1.val, v4.val])]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_spec_creating_function_object_2_strict (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "attributes") (v5 : B m "object_loc") (v6 : B m "bool") (v7 : B m "out") (v8 : B m "out") :
      (v3.val = (m.op "value_object" [(m.op "prealloc_throw_type_error" [])])) →
      (v4.val = (m.op "attributes_accessor_intro" [v3.val, v3.val, (m.op "false" []), (m.op "false" [])])) →
      Family22 m (.expr v0.val v2.val (m.op "spec_creating_function_object_2" [(m.op "true" []), v5.val, (m.op "out_ter" [v1.val, v6.val])]) v8.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop" [v5.val, (m.op "\"caller\"" []), v4.val, (m.op "false" [])]) v7.val), (.expr v1.val v2.val (m.op "spec_creating_function_object_3" [v5.val, v7.val]) v8.val)]
  | red_spec_creating_function_object_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "attributes") (v5 : B m "object_loc") (v6 : B m "bool") (v7 : B m "out") (v8 : B m "out") :
      (v3.val = (m.op "value_object" [(m.op "prealloc_throw_type_error" [])])) →
      (v4.val = (m.op "attributes_accessor_intro" [v3.val, v3.val, (m.op "false" []), (m.op "false" [])])) →
      Family22 m (.expr v0.val v2.val (m.op "spec_creating_function_object_3" [v5.val, (m.op "out_ter" [v1.val, v6.val])]) v8.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop" [v5.val, (m.op "\"arguments\"" []), v4.val, (m.op "false" [])]) v7.val), (.expr v1.val v2.val (m.op "spec_creating_function_object_4" [v5.val, v7.val]) v8.val)]
  | red_spec_creating_function_object_4 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "bool") :
      Family22 m (.expr v0.val v2.val (m.op "spec_creating_function_object_4" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_spec_call_1_default (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "list value") (v5 : B m "out") :
      Family22 m (.expr v0.val v1.val (m.op "spec_call_1" [(m.op "call_default" []), v2.val, v3.val, v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_call_default" [v2.val, v3.val, v4.val]) v5.val)]
  | red_spec_call_default (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "list value") (v5 : B m "out") :
      Family22 m (.expr v0.val v1.val (m.op "spec_call_default" [v2.val, v3.val, v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_entering_func_code" [v2.val, v3.val, v4.val, (m.op "spec_call_default_1" [v2.val])]) v5.val)]
  | red_spec_call_default_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "option funcbody") (v4 : B m "out") :
      (m.holds (m.op "object_method" [(m.op "object_code_" []), v0.val, v2.val, v3.val])) →
      Family22 m (.expr v0.val v1.val (m.op "spec_call_default_1" [v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_call_default_2" [v3.val]) v4.val)]
  | red_spec_call_default_2_body (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "funcbody") (v3 : B m "out") (v4 : B m "out") :
      (¬ (m.holds (m.op "funcbody_empty" [v2.val]))) →
      Family22 m (.expr v0.val v1.val (m.op "spec_call_default_2" [(m.op "Some" [v2.val])]) v4.val) [(.prog v0.val v1.val (m.op "funcbody_prog" [v2.val]) v3.val), (.expr v0.val v1.val (m.op "spec_call_default_3" [v3.val]) v4.val)]
inductive Family23 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_call_default_2_empty_body (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "option funcbody") (v3 : B m "out") :
      ((v2.val = (m.op "None" [])) ∨ (∃ (local0 : B m "funcbody"), ((v2.val = (m.op "Some" [local0.val])) ∧ (m.holds (m.op "funcbody_empty" [local0.val]))))) →
      Family23 m (.expr v0.val v1.val (m.op "spec_call_default_2" [v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_call_default_3" [(m.op "out_ter" [v0.val, (m.op "res_normal" [(m.op "undef" [])])])]) v3.val)]
  | red_spec_call_default_3_return (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") :
      Family23 m (.expr v0.val v2.val (m.op "spec_call_default_3" [(m.op "out_ter" [v1.val, (m.op "res_return" [v3.val])])]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_spec_call_default_3_normal (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") :
      Family23 m (.expr v0.val v2.val (m.op "spec_call_default_3" [(m.op "out_ter" [v1.val, (m.op "res_normal" [v3.val])])]) (m.op "out_ter" [v1.val, (m.op "undef" [])])) []
  | red_spec_construct_1_default (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list value") (v4 : B m "out") :
      Family23 m (.expr v0.val v1.val (m.op "spec_construct_1" [(m.op "construct_default" []), v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_construct_default" [v2.val, v3.val]) v4.val)]
  | red_spec_construct_default (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list value") (v4 : B m "out") (v5 : B m "out") :
      Family23 m (.expr v0.val v1.val (m.op "spec_construct_default" [v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_object_get" [v2.val, (m.op "\"prototype\"" [])]) v4.val), (.expr v0.val v1.val (m.op "spec_construct_default_1" [v2.val, v3.val, v4.val]) v5.val)]
  | red_spec_construct_default_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "object_loc") (v5 : B m "value") (v6 : B m "object") (v7 : B m "object_loc") (v8 : B m "list value") (v9 : B m "value") (v10 : B m "out") (v11 : B m "out") :
      (v5.val = (choose ((m.op "type_of" [v9.val]) = (m.op "type_object" [])) v9.val (m.op "prealloc_object_proto" []))) →
      (v6.val = (m.op "object_new" [v5.val, (m.op "\"Object\"" [])])) →
      ((m.op "," [v4.val, v2.val]) = (m.op "object_alloc" [v1.val, v6.val])) →
      Family23 m (.expr v0.val v3.val (m.op "spec_construct_default_1" [v7.val, v8.val, (m.op "out_ter" [v1.val, v9.val])]) v11.val) [(.expr v2.val v3.val (m.op "spec_call" [v7.val, (m.op "value_object" [v4.val]), v8.val]) v10.val), (.expr v2.val v3.val (m.op "spec_construct_default_2" [v4.val, v10.val]) v11.val)]
  | red_spec_function_construct_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "value") :
      (v5.val = (choose ((m.op "type_of" [v4.val]) = (m.op "type_object" [])) v4.val v3.val)) →
      Family23 m (.expr v0.val v2.val (m.op "spec_construct_default_2" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) (m.op "out_ter" [v1.val, v5.val])) []
  | red_spec_create_new_function_in (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "list string") (v3 : B m "funcbody") (v4 : B m "out") :
      Family23 m (.expr v0.val v1.val (m.op "spec_create_new_function_in" [v1.val, v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_creating_function_object" [v2.val, v3.val, (m.op "execution_ctx_lexical_env" [v1.val]), (m.op "execution_ctx_strict" [v1.val])]) v4.val)]
  | red_spec_from_descriptor_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") :
      Family23 m (.expr v0.val v2.val (m.op "spec_from_descriptor" [(m.op "ret" [v1.val, (m.op "full_descriptor_undef" [])])]) (m.op "out_ter" [v1.val, (m.op "undef" [])])) []
  | red_spec_from_descriptor_some (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "attributes") (v4 : B m "out") (v5 : B m "out") :
      Family23 m (.expr v0.val v2.val (m.op "spec_from_descriptor" [(m.op "ret" [v1.val, (m.op "full_descriptor_some" [v3.val])])]) v4.val) [(.expr v1.val v2.val (m.op "spec_construct_prealloc" [(m.op "prealloc_object" []), (m.op "nil" [])]) v5.val), (.expr v1.val v2.val (m.op "spec_from_descriptor_1" [v3.val, v5.val]) v4.val)]
  | red_spec_from_descriptor_1_data (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "attributes_data") (v4 : B m "attributes") (v5 : B m "object_loc") (v6 : B m "out") (v7 : B m "out") :
      (v4.val = (m.op "attributes_data_intro_all_true" [(m.op "attributes_data_value" [v3.val])])) →
      Family23 m (.expr v0.val v2.val (m.op "spec_from_descriptor_1" [(m.op "attributes_data_of" [v3.val]), (m.op "out_ter" [v1.val, v5.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop" [v5.val, (m.op "\"value\"" []), (m.op "descriptor_of_attributes" [v4.val]), (m.op "throw_false" [])]) v7.val), (.expr v1.val v2.val (m.op "spec_from_descriptor_2" [v5.val, v3.val, v7.val]) v6.val)]
  | red_spec_from_descriptor_2_data (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "attributes_data") (v4 : B m "attributes") (v5 : B m "object_loc") (v6 : B m "bool") (v7 : B m "out") (v8 : B m "out") :
      (v4.val = (m.op "attributes_data_intro_all_true" [(m.op "attributes_data_writable" [v3.val])])) →
      Family23 m (.expr v0.val v2.val (m.op "spec_from_descriptor_2" [v5.val, v3.val, (m.op "out_ter" [v1.val, v6.val])]) v7.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop" [v5.val, (m.op "\"writable\"" []), (m.op "descriptor_of_attributes" [v4.val]), (m.op "throw_false" [])]) v8.val), (.expr v1.val v2.val (m.op "spec_from_descriptor_4" [v5.val, v3.val, v8.val]) v7.val)]
  | red_spec_from_descriptor_1_accessor (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "attributes_accessor") (v4 : B m "attributes") (v5 : B m "object_loc") (v6 : B m "out") (v7 : B m "out") :
      (v4.val = (m.op "attributes_data_intro_all_true" [(m.op "attributes_accessor_get" [v3.val])])) →
      Family23 m (.expr v0.val v2.val (m.op "spec_from_descriptor_1" [(m.op "attributes_accessor_of" [v3.val]), (m.op "out_ter" [v1.val, v5.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop" [v5.val, (m.op "\"get\"" []), (m.op "descriptor_of_attributes" [v4.val]), (m.op "throw_false" [])]) v7.val), (.expr v1.val v2.val (m.op "spec_from_descriptor_3" [v5.val, v3.val, v7.val]) v6.val)]
  | red_spec_from_descriptor_3_accessor (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "attributes_accessor") (v4 : B m "attributes") (v5 : B m "object_loc") (v6 : B m "bool") (v7 : B m "out") (v8 : B m "out") :
      (v4.val = (m.op "attributes_data_intro_all_true" [(m.op "attributes_accessor_set" [v3.val])])) →
      Family23 m (.expr v0.val v2.val (m.op "spec_from_descriptor_3" [v5.val, v3.val, (m.op "out_ter" [v1.val, v6.val])]) v7.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop" [v5.val, (m.op "\"set\"" []), (m.op "descriptor_of_attributes" [v4.val]), (m.op "throw_false" [])]) v8.val), (.expr v1.val v2.val (m.op "spec_from_descriptor_4" [v5.val, v3.val, v8.val]) v7.val)]
  | red_spec_from_descriptor_4 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "attributes") (v4 : B m "attributes") (v5 : B m "object_loc") (v6 : B m "bool") (v7 : B m "out") (v8 : B m "out") :
      (v4.val = (m.op "attributes_data_intro_all_true" [(m.op "attributes_enumerable" [v3.val])])) →
      Family23 m (.expr v0.val v2.val (m.op "spec_from_descriptor_4" [v5.val, v3.val, (m.op "out_ter" [v1.val, v6.val])]) v7.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop" [v5.val, (m.op "\"enumerable\"" []), (m.op "descriptor_of_attributes" [v4.val]), (m.op "throw_false" [])]) v8.val), (.expr v1.val v2.val (m.op "spec_from_descriptor_5" [v5.val, v3.val, v8.val]) v7.val)]
  | red_spec_from_descriptor_5 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "attributes") (v4 : B m "attributes") (v5 : B m "object_loc") (v6 : B m "bool") (v7 : B m "out") (v8 : B m "out") :
      (v4.val = (m.op "attributes_data_intro_all_true" [(m.op "attributes_configurable" [v3.val])])) →
      Family23 m (.expr v0.val v2.val (m.op "spec_from_descriptor_5" [v5.val, v3.val, (m.op "out_ter" [v1.val, v6.val])]) v7.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop" [v5.val, (m.op "\"configurable\"" []), (m.op "descriptor_of_attributes" [v4.val]), (m.op "throw_false" [])]) v8.val), (.expr v1.val v2.val (m.op "spec_from_descriptor_6" [v5.val, v8.val]) v7.val)]
  | red_spec_from_descriptor_6 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "bool") :
      Family23 m (.expr v0.val v2.val (m.op "spec_from_descriptor_6" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_spec_call_throw_type_error (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "out") (v3 : B m "value") (v4 : B m "list value") :
      Family23 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_throw_type_error" []), v3.val, v4.val]) v2.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v2.val)]
  | red_spec_call_global_eval (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "bool") (v3 : B m "list value") (v4 : B m "value") (v5 : B m "out") :
      (m.holds (m.op "arguments_from" [v3.val, (m.op "::" [v4.val, (m.op "nil" [])])])) →
      Family23 m (.expr v0.val v1.val (m.op "spec_call_global_eval" [v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_call_global_eval_1" [v2.val, v4.val]) v5.val)]
  | red_spec_call_global_eval_1_not_string (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "bool") (v3 : B m "value") :
      ((m.op "type_of" [v3.val]) ≠ (m.op "type_string" [])) →
      Family23 m (.expr v0.val v1.val (m.op "spec_call_global_eval_1" [v2.val, v3.val]) (m.op "out_ter" [v0.val, v3.val])) []
  | red_spec_call_global_eval_1_string_not_parse (v0 : B m "string") (v1 : B m "bool") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "bool") (v5 : B m "out") :
      (∀ (local0 : B m "prog"), (¬ (m.holds (m.op "parse" [v0.val, v1.val, local0.val])))) →
      Family23 m (.expr v2.val v3.val (m.op "spec_call_global_eval_1" [v4.val, v0.val]) v5.val) [(.expr v2.val v3.val (m.op "spec_error" [(m.op "native_error_syntax" [])]) v5.val)]
  | red_spec_call_global_eval_1_string_parse (v0 : B m "string") (v1 : B m "bool") (v2 : B m "prog") (v3 : B m "state") (v4 : B m "execution_ctx") (v5 : B m "bool") (v6 : B m "out") :
      (m.holds (m.op "parse" [v0.val, v1.val, v2.val])) →
      Family23 m (.expr v3.val v4.val (m.op "spec_call_global_eval_1" [v5.val, v0.val]) v6.val) [(.expr v3.val v4.val (m.op "spec_entering_eval_code" [v5.val, (m.op "funcbody_intro" [v2.val, v0.val]), (m.op "spec_call_global_eval_2" [v2.val])]) v6.val)]
  | red_spec_call_global_eval_2 (v0 : B m "out") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "prog") (v4 : B m "out") :
      Family23 m (.expr v1.val v2.val (m.op "spec_call_global_eval_2" [v3.val]) v4.val) [(.prog v1.val v2.val v3.val v0.val), (.expr v1.val v2.val (m.op "spec_call_global_eval_3" [v0.val]) v4.val)]
  | red_spec_call_global_eval_3_normal_value (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") :
      Family23 m (.expr v0.val v2.val (m.op "spec_call_global_eval_3" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, v3.val])) []
inductive Family24 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_call_global_eval_3_normal_empty (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "res") :
      ((m.op "res_type" [v3.val]) = (m.op "restype_normal" [])) →
      ((m.op "res_value" [v3.val]) = (m.op "resvalue_empty" [])) →
      Family24 m (.expr v0.val v2.val (m.op "spec_call_global_eval_3" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, (m.op "undef" [])])) []
  | red_spec_call_global_eval_3_throw (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "res") :
      ((m.op "res_type" [v3.val]) = (m.op "restype_throw" [])) →
      Family24 m (.expr v0.val v2.val (m.op "spec_call_global_eval_3" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, (m.op "res_throw" [(m.op "res_value" [v3.val])])])) []
  | red_spec_call_global_is_nan (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "out") (v5 : B m "value") (v6 : B m "list value") :
      (m.holds (m.op "arguments_from" [v6.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family24 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_global_is_nan" []), v5.val, v6.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_to_number" [v2.val]) v4.val), (.expr v0.val v1.val (m.op "spec_call_global_is_nan_1" [v4.val]) v3.val)]
  | red_spec_call_global_is_nan_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "bool") (v4 : B m "number") :
      (v3.val = (choose (v4.val = (m.op "JsNumber.nan" [])) (m.op "true" []) (m.op "false" []))) →
      Family24 m (.expr v1.val v2.val (m.op "spec_call_global_is_nan_1" [(m.op "out_ter" [v0.val, v4.val])]) (m.op "out_ter" [v0.val, v3.val])) []
  | red_spec_call_global_is_finite (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "out") (v5 : B m "value") (v6 : B m "list value") :
      (m.holds (m.op "arguments_from" [v6.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family24 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_global_is_finite" []), v5.val, v6.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_to_number" [v2.val]) v4.val), (.expr v0.val v1.val (m.op "spec_call_global_is_finite_1" [v4.val]) v3.val)]
  | red_spec_call_global_is_finite_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "bool") (v4 : B m "number") :
      (v3.val = (choose ((v4.val = (m.op "JsNumber.nan" [])) ∨ ((v4.val = (m.op "JsNumber.infinity" [])) ∨ (v4.val = (m.op "JsNumber.neg_infinity" [])))) (m.op "false" []) (m.op "true" []))) →
      Family24 m (.expr v1.val v2.val (m.op "spec_call_global_is_finite_1" [(m.op "out_ter" [v0.val, v4.val])]) (m.op "out_ter" [v0.val, v3.val])) []
  | red_spec_call_object_call (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") (v4 : B m "value") (v5 : B m "out") :
      (m.holds (m.op "arguments_from" [v3.val, (m.op "::" [v4.val, (m.op "nil" [])])])) →
      Family24 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_object" []), v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_call_object_call_1" [v4.val, v3.val]) v5.val)]
  | red_spec_call_object_call_1_null_or_undef (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "list value") :
      ((v2.val = (m.op "null" [])) ∨ (v2.val = (m.op "undef" []))) →
      Family24 m (.expr v0.val v1.val (m.op "spec_call_object_call_1" [v2.val, v4.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_construct_prealloc" [(m.op "prealloc_object" []), v4.val]) v3.val)]
  | red_spec_call_object_call_1_other (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "list value") :
      ((v2.val ≠ (m.op "null" [])) ∧ (v2.val ≠ (m.op "undef" []))) →
      Family24 m (.expr v0.val v1.val (m.op "spec_call_object_call_1" [v2.val, v4.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_to_object" [v2.val]) v3.val)]
  | red_spec_call_object_new (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "list value") (v3 : B m "value") (v4 : B m "out") :
      (m.holds (m.op "arguments_from" [v2.val, (m.op "::" [v3.val, (m.op "nil" [])])])) →
      Family24 m (.expr v0.val v1.val (m.op "spec_construct_prealloc" [(m.op "prealloc_object" []), v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_call_object_new_1" [v3.val]) v4.val)]
  | red_spec_call_object_new_1_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") :
      ((m.op "type_of" [v2.val]) = (m.op "type_object" [])) →
      Family24 m (.expr v0.val v1.val (m.op "spec_call_object_new_1" [v2.val]) (m.op "out_ter" [v0.val, v2.val])) []
  | red_spec_call_object_new_1_prim (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "type") (v4 : B m "out") :
      (v3.val = (m.op "type_of" [v2.val])) →
      ((v3.val = (m.op "type_string" [])) ∨ ((v3.val = (m.op "type_bool" [])) ∨ (v3.val = (m.op "type_number" [])))) →
      Family24 m (.expr v0.val v1.val (m.op "spec_call_object_new_1" [v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_to_object" [v2.val]) v4.val)]
  | red_spec_call_object_new_1_null_or_undef (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "object") (v4 : B m "object_loc") (v5 : B m "state") :
      ((v2.val = (m.op "null" [])) ∨ (v2.val = (m.op "undef" []))) →
      (v3.val = (m.op "object_new" [(m.op "prealloc_object_proto" []), (m.op "\"Object\"" [])])) →
      ((m.op "," [v4.val, v5.val]) = (m.op "object_alloc" [v0.val, v3.val])) →
      Family24 m (.expr v0.val v1.val (m.op "spec_call_object_new_1" [v2.val]) (m.op "out_ter" [v5.val, v4.val])) []
  | red_spec_call_object_get_proto_of (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "list value") (v5 : B m "out") :
      (m.holds (m.op "arguments_from" [v4.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family24 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_object_get_proto_of" []), v3.val, v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_call_object_get_proto_of_1" [v2.val]) v5.val)]
  | red_spec_call_object_get_proto_of_1_not_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "prim") (v3 : B m "out") :
      Family24 m (.expr v0.val v1.val (m.op "spec_call_object_get_proto_of_1" [v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v3.val)]
  | red_spec_call_object_get_proto_of_1_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") :
      (m.holds (m.op "object_proto" [v0.val, v2.val, v3.val])) →
      Family24 m (.expr v0.val v1.val (m.op "spec_call_object_get_proto_of_1" [v2.val]) (m.op "out_ter" [v0.val, v3.val])) []
  | red_spec_call_object_get_own_prop_descriptor (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "out") (v5 : B m "value") (v6 : B m "list value") :
      (m.holds (m.op "arguments_from" [v6.val, (m.op "::" [v2.val, (m.op "::" [v3.val, (m.op "nil" [])])])])) →
      Family24 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_object_get_own_prop_descriptor" []), v5.val, v6.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_call_object_get_own_prop_descriptor_1" [v2.val, v3.val]) v4.val)]
  | red_spec_call_object_get_own_prop_descriptor_1_not_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "out") :
      ((m.op "type_of" [v2.val]) ≠ (m.op "type_object" [])) →
      Family24 m (.expr v0.val v1.val (m.op "spec_call_object_get_own_prop_descriptor_1" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v4.val)]
  | red_spec_call_object_get_own_prop_descriptor_1_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "out") (v5 : B m "out") :
      Family24 m (.expr v0.val v1.val (m.op "spec_call_object_get_own_prop_descriptor_1" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_to_string" [v3.val]) v5.val), (.expr v0.val v1.val (m.op "spec_call_object_get_own_prop_descriptor_2" [v2.val, v5.val]) v4.val)]
  | red_spec_call_object_get_own_prop_descriptor_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "out") (v6 : B m "specret full_descriptor") :
      Family24 m (.expr v0.val v2.val (m.op "spec_call_object_get_own_prop_descriptor_2" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) v5.val) [(.spec v1.val v2.val (m.op "spec_object_get_own_prop" [v3.val, v4.val]) v6.val), (.expr v1.val v2.val (m.op "spec_from_descriptor" [v6.val]) v5.val)]
  | red_spec_call_object_object_create (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "value") (v5 : B m "list value") (v6 : B m "out") :
      (m.holds (m.op "arguments_from" [v5.val, (m.op "::" [v2.val, (m.op "::" [v3.val, (m.op "nil" [])])])])) →
      Family24 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_object_create" []), v4.val, v5.val]) v6.val) [(.expr v0.val v1.val (m.op "spec_call_object_create_1" [v2.val, v3.val]) v6.val)]
  | red_spec_call_object_object_create_1_not_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "out") :
      ((m.op "type_of" [v2.val]) ≠ (m.op "type_object" [])) →
      ((m.op "type_of" [v2.val]) ≠ (m.op "type_null" [])) →
      Family24 m (.expr v0.val v1.val (m.op "spec_call_object_create_1" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v4.val)]
  | red_spec_call_object_object_create_1_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "out") (v5 : B m "out") :
      Family24 m (.expr v0.val v1.val (m.op "spec_call_object_create_1" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_construct_prealloc" [(m.op "prealloc_object" []), (m.op "nil" [])]) v5.val), (.expr v0.val v1.val (m.op "spec_call_object_create_2" [v5.val, v2.val, v3.val]) v4.val)]
  | red_spec_call_object_object_create_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "object") (v5 : B m "object") (v6 : B m "state") (v7 : B m "value") (v8 : B m "value") (v9 : B m "out") :
      (m.holds (m.op "object_binds" [v0.val, v3.val, v4.val])) →
      (v5.val = (m.op "object_set_proto" [v4.val, v7.val])) →
      (v6.val = (m.op "object_write" [v0.val, v3.val, v5.val])) →
      Family24 m (.expr v1.val v2.val (m.op "spec_call_object_create_2" [(m.op "out_ter" [v0.val, v3.val]), v7.val, v8.val]) v9.val) [(.expr v6.val v2.val (m.op "spec_call_object_create_3" [v3.val, v8.val]) v9.val)]
inductive Family25 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_call_object_object_create_3_def (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "out") :
      (v3.val ≠ (m.op "undef" [])) →
      Family25 m (.expr v0.val v1.val (m.op "spec_call_object_create_3" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_call_object_define_props_1" [v2.val, v3.val]) v4.val)]
  | red_spec_call_object_object_create_3_undef (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") :
      Family25 m (.expr v0.val v1.val (m.op "spec_call_object_create_3" [v2.val, (m.op "undef" [])]) (m.op "out_ter" [v0.val, v2.val])) []
  | red_spec_call_object_object_define_prop (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "value") (v5 : B m "out") (v6 : B m "value") (v7 : B m "list value") :
      (m.holds (m.op "arguments_from" [v7.val, (m.op "::" [v2.val, (m.op "::" [v3.val, (m.op "::" [v4.val, (m.op "nil" [])])])])])) →
      Family25 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_object_define_prop" []), v6.val, v7.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_call_object_define_prop_1" [v2.val, v3.val, v4.val]) v5.val)]
  | red_spec_call_object_object_define_prop_1_not_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "value") (v5 : B m "out") :
      ((m.op "type_of" [v2.val]) ≠ (m.op "type_object" [])) →
      Family25 m (.expr v0.val v1.val (m.op "spec_call_object_define_prop_1" [v2.val, v3.val, v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v5.val)]
  | red_spec_call_object_object_define_prop_1_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "value") (v5 : B m "out") (v6 : B m "out") :
      Family25 m (.expr v0.val v1.val (m.op "spec_call_object_define_prop_1" [v2.val, v3.val, v4.val]) v6.val) [(.expr v0.val v1.val (m.op "spec_to_string" [v3.val]) v5.val), (.expr v0.val v1.val (m.op "spec_call_object_define_prop_2" [v2.val, v5.val, v4.val]) v6.val)]
  | red_spec_call_object_object_define_prop_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "value") (v6 : B m "out") (v7 : B m "specret descriptor") :
      Family25 m (.expr v1.val v2.val (m.op "spec_call_object_define_prop_2" [v3.val, (m.op "out_ter" [v0.val, v4.val]), v5.val]) v6.val) [(.spec v0.val v2.val (m.op "spec_to_descriptor" [v5.val]) v7.val), (.expr v0.val v2.val (m.op "spec_call_object_define_prop_3" [v3.val, v4.val, v7.val]) v6.val)]
  | red_spec_call_object_object_define_prop_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "string") (v5 : B m "descriptor") (v6 : B m "out") (v7 : B m "out") :
      Family25 m (.expr v1.val v2.val (m.op "spec_call_object_define_prop_3" [v3.val, v4.val, (m.op "ret" [v0.val, v5.val])]) v7.val) [(.expr v0.val v2.val (m.op "spec_object_define_own_prop" [v3.val, v4.val, v5.val, (m.op "throw_true" [])]) v6.val), (.expr v0.val v2.val (m.op "spec_call_object_define_prop_4" [v3.val, v6.val]) v7.val)]
  | red_spec_call_object_object_define_prop_4 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "bool") :
      Family25 m (.expr v1.val v2.val (m.op "spec_call_object_define_prop_4" [v3.val, (m.op "out_ter" [v0.val, v4.val])]) (m.op "out_ter" [v0.val, v3.val])) []
  | red_spec_call_object_object_define_props (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "out") (v5 : B m "value") (v6 : B m "list value") :
      (m.holds (m.op "arguments_from" [v6.val, (m.op "::" [v2.val, (m.op "::" [v3.val, (m.op "nil" [])])])])) →
      Family25 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_object_define_props" []), v5.val, v6.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_call_object_define_props_1" [v2.val, v3.val]) v4.val)]
  | red_spec_call_object_object_define_props_1_not_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "out") :
      ((m.op "type_of" [v2.val]) ≠ (m.op "type_object" [])) →
      Family25 m (.expr v0.val v1.val (m.op "spec_call_object_define_props_1" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v4.val)]
  | red_spec_call_object_object_define_props_1_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "out") (v5 : B m "out") :
      Family25 m (.expr v0.val v1.val (m.op "spec_call_object_define_props_1" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_to_object" [v3.val]) v5.val), (.expr v0.val v1.val (m.op "spec_call_object_define_props_2" [v5.val, v2.val]) v4.val)]
  | red_spec_call_object_object_define_props_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "object_loc") (v5 : B m "list prop_name") (v6 : B m "out") :
      (m.holds (m.op "object_properties_enumerable_keys_as_list" [v1.val, v4.val, v5.val])) →
      Family25 m (.expr v0.val v2.val (m.op "spec_call_object_define_props_2" [(m.op "out_ter" [v1.val, v4.val]), v3.val]) v6.val) [(.expr v1.val v2.val (m.op "spec_call_object_define_props_3" [v3.val, v4.val, v5.val, (m.op "nil" [])]) v6.val)]
  | red_spec_call_object_define_props_3_nil (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "object_loc") (v4 : B m "list (prop_name * attributes)") (v5 : B m "out") :
      Family25 m (.expr v0.val v1.val (m.op "spec_call_object_define_props_3" [v2.val, v3.val, (m.op "nil" []), v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_call_object_define_props_6" [v2.val, v4.val]) v5.val)]
  | red_spec_call_object_define_props_3_cons (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "list prop_name") (v6 : B m "list (prop_name * attributes)") (v7 : B m "out") (v8 : B m "out") :
      Family25 m (.expr v0.val v1.val (m.op "spec_call_object_define_props_3" [v2.val, v3.val, (m.op "::" [v4.val, v5.val]), v6.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_object_get" [v3.val, v4.val]) v8.val), (.expr v0.val v1.val (m.op "spec_call_object_define_props_4" [v8.val, v2.val, v3.val, v4.val, v5.val, v6.val]) v7.val)]
  | red_spec_call_object_define_props_4 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "object_loc") (v5 : B m "object_loc") (v6 : B m "out") (v7 : B m "out") (v8 : B m "prop_name") (v9 : B m "list prop_name") (v10 : B m "list (prop_name * attributes)") (v11 : B m "specret attributes") :
      Family25 m (.expr v0.val v2.val (m.op "spec_call_object_define_props_4" [(m.op "out_ter" [v1.val, v3.val]), v4.val, v5.val, v8.val, v9.val, v10.val]) v6.val) [(.spec v1.val v2.val (m.op "spec_to_descriptor" [v3.val]) v11.val), (.expr v1.val v2.val (m.op "spec_call_object_define_props_5" [v4.val, v5.val, v8.val, v9.val, v10.val, v11.val]) v7.val)]
  | red_spec_call_object_define_props_5 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "attributes") (v4 : B m "object_loc") (v5 : B m "object_loc") (v6 : B m "out") (v7 : B m "prop_name") (v8 : B m "list prop_name") (v9 : B m "list (prop_name * attributes)") :
      Family25 m (.expr v1.val v2.val (m.op "spec_call_object_define_props_5" [v4.val, v5.val, v7.val, v8.val, v9.val, (m.op "ret" [v0.val, v3.val])]) v6.val) [(.expr v0.val v2.val (m.op "spec_call_object_define_props_3" [v4.val, v5.val, v8.val, (m.op "::" [(m.op "++" [v9.val, (m.op "," [v7.val, v3.val])]), (m.op "nil" [])])]) v6.val)]
  | red_spec_call_object_define_props_6_cons (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "attributes") (v5 : B m "list (prop_name * attributes)") (v6 : B m "out") (v7 : B m "out") :
      Family25 m (.expr v0.val v1.val (m.op "spec_call_object_define_props_6" [v2.val, (m.op "::" [(m.op "," [v3.val, v4.val]), v5.val])]) v7.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop" [v2.val, v3.val, (m.op "descriptor_of_attributes" [v4.val]), (m.op "throw_true" [])]) v6.val), (.expr v0.val v1.val (m.op "spec_call_object_define_props_7" [v6.val, v2.val, v5.val]) v7.val)]
  | red_spec_call_object_define_props_7 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "list (prop_name * attributes)") (v5 : B m "bool") (v6 : B m "out") :
      Family25 m (.expr v0.val v2.val (m.op "spec_call_object_define_props_7" [(m.op "out_ter" [v1.val, v5.val]), v3.val, v4.val]) v6.val) [(.expr v1.val v2.val (m.op "spec_call_object_define_props_6" [v3.val, v4.val]) v6.val)]
  | red_spec_call_object_define_props_6_nil (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") :
      Family25 m (.expr v0.val v1.val (m.op "spec_call_object_define_props_6" [v2.val, (m.op "nil" [])]) (m.op "out_ter" [v0.val, v2.val])) []
  | red_spec_call_object_seal (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "value") (v5 : B m "list value") :
      (m.holds (m.op "arguments_from" [v5.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family25 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_object_seal" []), v4.val, v5.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_call_object_seal_1" [v2.val]) v3.val)]
  | red_spec_call_object_seal_1_not_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") :
      ((m.op "type_of" [v2.val]) ≠ (m.op "type_object" [])) →
      Family25 m (.expr v0.val v1.val (m.op "spec_call_object_seal_1" [v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v3.val)]
  | red_spec_call_object_seal_1_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list prop_name") (v4 : B m "out") :
      (m.holds (m.op "object_properties_keys_as_list" [v0.val, v2.val, v3.val])) →
      Family25 m (.expr v0.val v1.val (m.op "spec_call_object_seal_1" [v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_call_object_seal_2" [v2.val, v3.val]) v4.val)]
  | red_spec_call_object_seal_2_cons (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list prop_name") (v4 : B m "prop_name") (v5 : B m "out") (v6 : B m "specret full_descriptor") :
      Family25 m (.expr v0.val v1.val (m.op "spec_call_object_seal_2" [v2.val, (m.op "::" [v4.val, v3.val])]) v5.val) [(.spec v0.val v1.val (m.op "spec_object_get_own_prop" [v2.val, v4.val]) v6.val), (.expr v0.val v1.val (m.op "spec_call_object_seal_3" [v2.val, v4.val, v3.val, v6.val]) v5.val)]
  | red_spec_call_object_seal_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "list prop_name") (v5 : B m "prop_name") (v6 : B m "attributes") (v7 : B m "attributes") (v8 : B m "out") (v9 : B m "out") :
      (v7.val = (choose (m.holds (m.op "attributes_configurable" [v6.val])) (m.op "attributes_with_configurable" [v6.val, (m.op "false" [])]) v6.val)) →
      Family25 m (.expr v0.val v2.val (m.op "spec_call_object_seal_3" [v3.val, v5.val, v4.val, (m.op "dret" [v1.val, v6.val])]) v9.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop" [v3.val, v5.val, (m.op "descriptor_of_attributes" [v7.val]), (m.op "throw_true" [])]) v8.val), (.expr v1.val v2.val (m.op "spec_call_object_seal_4" [v3.val, v4.val, v8.val]) v9.val)]
inductive Family26 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_call_object_seal_4 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "list prop_name") (v5 : B m "bool") (v6 : B m "out") :
      Family26 m (.expr v0.val v2.val (m.op "spec_call_object_seal_4" [v3.val, v4.val, (m.op "out_ter" [v1.val, v5.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_call_object_seal_2" [v3.val, v4.val]) v6.val)]
  | red_spec_call_object_seal_2_nil (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") :
      (m.holds (m.op "object_heap_set_extensible" [(m.op "false" []), v0.val, v3.val, v1.val])) →
      Family26 m (.expr v0.val v2.val (m.op "spec_call_object_seal_2" [v3.val, (m.op "nil" [])]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_spec_call_object_freeze (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "value") (v5 : B m "list value") :
      (m.holds (m.op "arguments_from" [v5.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family26 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_object_freeze" []), v4.val, v5.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_call_object_freeze_1" [v2.val]) v3.val)]
  | red_spec_call_object_freeze_1_not_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") :
      ((m.op "type_of" [v2.val]) ≠ (m.op "type_object" [])) →
      Family26 m (.expr v0.val v1.val (m.op "spec_call_object_freeze_1" [v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v3.val)]
  | red_spec_call_object_freeze_1_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list prop_name") (v4 : B m "out") :
      (m.holds (m.op "object_properties_keys_as_list" [v0.val, v2.val, v3.val])) →
      Family26 m (.expr v0.val v1.val (m.op "spec_call_object_freeze_1" [v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_call_object_freeze_2" [v2.val, v3.val]) v4.val)]
  | red_spec_call_object_freeze_2_cons (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list prop_name") (v4 : B m "prop_name") (v5 : B m "out") (v6 : B m "specret full_descriptor") :
      Family26 m (.expr v0.val v1.val (m.op "spec_call_object_freeze_2" [v2.val, (m.op "::" [v4.val, v3.val])]) v5.val) [(.spec v0.val v1.val (m.op "spec_object_get_own_prop" [v2.val, v4.val]) v6.val), (.expr v0.val v1.val (m.op "spec_call_object_freeze_3" [v2.val, v4.val, v3.val, v6.val]) v5.val)]
  | red_spec_call_object_freeze_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "attributes") (v4 : B m "attributes") (v5 : B m "list prop_name") (v6 : B m "object_loc") (v7 : B m "prop_name") (v8 : B m "out") :
      ((∃ (local0 : B m "attributes_data"), ((v3.val = (m.op "attributes_data_of" [local0.val])) ∧ (v4.val = (m.op "attributes_data_of" [(choose (m.holds (m.op "attributes_data_writable" [local0.val])) (m.op "attributes_data_with_writable" [local0.val, (m.op "false" [])]) local0.val)])))) ∨ (∃ (local0 : B m "attributes_accessor"), ((v3.val = (m.op "attributes_accessor_of" [local0.val])) ∧ (v4.val = (m.op "attributes_accessor_of" [local0.val]))))) →
      Family26 m (.expr v0.val v2.val (m.op "spec_call_object_freeze_3" [v6.val, v7.val, v5.val, (m.op "dret" [v1.val, v3.val])]) v8.val) [(.expr v1.val v2.val (m.op "spec_call_object_freeze_4" [v6.val, v7.val, v5.val, v4.val]) v8.val)]
  | red_spec_call_object_freeze_4 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "attributes") (v3 : B m "attributes") (v4 : B m "list prop_name") (v5 : B m "object_loc") (v6 : B m "prop_name") (v7 : B m "out") (v8 : B m "out") :
      (v3.val = (choose (m.holds (m.op "attributes_configurable" [v2.val])) (m.op "attributes_with_configurable" [v2.val, (m.op "false" [])]) v2.val)) →
      Family26 m (.expr v0.val v1.val (m.op "spec_call_object_freeze_4" [v5.val, v6.val, v4.val, v2.val]) v8.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop" [v5.val, v6.val, (m.op "descriptor_of_attributes" [v3.val]), (m.op "throw_true" [])]) v7.val), (.expr v0.val v1.val (m.op "spec_call_object_freeze_5" [v5.val, v4.val, v7.val]) v8.val)]
  | red_spec_call_object_freeze_5 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "list prop_name") (v4 : B m "object_loc") (v5 : B m "bool") (v6 : B m "out") :
      Family26 m (.expr v0.val v2.val (m.op "spec_call_object_freeze_5" [v4.val, v3.val, (m.op "out_ter" [v1.val, v5.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_call_object_freeze_2" [v4.val, v3.val]) v6.val)]
  | red_spec_call_object_freeze_2_nil (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") :
      (m.holds (m.op "object_heap_set_extensible" [(m.op "false" []), v0.val, v3.val, v1.val])) →
      Family26 m (.expr v0.val v2.val (m.op "spec_call_object_freeze_2" [v3.val, (m.op "nil" [])]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_spec_call_object_prevent_extensions (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "value") (v5 : B m "list value") :
      (m.holds (m.op "arguments_from" [v5.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family26 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_object_prevent_extensions" []), v4.val, v5.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_call_object_prevent_extensions_1" [v2.val]) v3.val)]
  | red_spec_call_object_prevent_extensions_not_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") :
      ((m.op "type_of" [v2.val]) ≠ (m.op "type_object" [])) →
      Family26 m (.expr v0.val v1.val (m.op "spec_call_object_prevent_extensions_1" [v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v3.val)]
  | red_spec_call_object_prevent_extensions_object (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object") (v4 : B m "object") (v5 : B m "object_loc") :
      (m.holds (m.op "object_binds" [v0.val, v5.val, v3.val])) →
      (v4.val = (m.op "object_with_extension" [v3.val, (m.op "false" [])])) →
      (v1.val = (m.op "object_write" [v0.val, v5.val, v4.val])) →
      Family26 m (.expr v0.val v2.val (m.op "spec_call_object_prevent_extensions_1" [v5.val]) (m.op "out_ter" [v1.val, v5.val])) []
  | red_spec_call_object_is_sealed (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "value") (v5 : B m "list value") :
      (m.holds (m.op "arguments_from" [v5.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family26 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_object_is_sealed" []), v4.val, v5.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_call_object_is_sealed_1" [v2.val]) v3.val)]
  | red_spec_call_object_is_sealed_1_not_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") :
      ((m.op "type_of" [v2.val]) ≠ (m.op "type_object" [])) →
      Family26 m (.expr v0.val v1.val (m.op "spec_call_object_is_sealed_1" [v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v3.val)]
  | red_spec_call_object_is_sealed_1_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list prop_name") (v4 : B m "out") :
      (m.holds (m.op "object_properties_keys_as_list" [v0.val, v2.val, v3.val])) →
      Family26 m (.expr v0.val v1.val (m.op "spec_call_object_is_sealed_1" [v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_call_object_is_sealed_2" [v2.val, v3.val]) v4.val)]
  | red_spec_call_object_is_sealed_2_cons (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list prop_name") (v4 : B m "prop_name") (v5 : B m "out") (v6 : B m "specret full_descriptor") :
      Family26 m (.expr v0.val v1.val (m.op "spec_call_object_is_sealed_2" [v2.val, (m.op "::" [v4.val, v3.val])]) v5.val) [(.spec v0.val v1.val (m.op "spec_object_get_own_prop" [v2.val, v4.val]) v6.val), (.expr v0.val v1.val (m.op "spec_call_object_is_sealed_3" [v2.val, v3.val, v6.val]) v5.val)]
  | red_spec_call_object_is_sealed_3_prop_configurable (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "attributes") (v4 : B m "list prop_name") (v5 : B m "object_loc") :
      ((m.op "attributes_configurable" [v3.val]) = (m.op "true" [])) →
      Family26 m (.expr v0.val v2.val (m.op "spec_call_object_is_sealed_3" [v5.val, v4.val, (m.op "dret" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, (m.op "false" [])])) []
  | red_spec_call_object_is_sealed_3_prop_not_configurable (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "attributes") (v4 : B m "list prop_name") (v5 : B m "object_loc") (v6 : B m "out") :
      ((m.op "attributes_configurable" [v3.val]) = (m.op "false" [])) →
      Family26 m (.expr v0.val v2.val (m.op "spec_call_object_is_sealed_3" [v5.val, v4.val, (m.op "dret" [v1.val, v3.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_call_object_is_sealed_2" [v5.val, v4.val]) v6.val)]
  | red_spec_call_object_is_sealed_2_nil (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "bool") :
      (m.holds (m.op "object_extensible" [v0.val, v2.val, v3.val])) →
      Family26 m (.expr v0.val v1.val (m.op "spec_call_object_is_sealed_2" [v2.val, (m.op "nil" [])]) (m.op "out_ter" [v0.val, (m.op "negb" [v3.val])])) []
  | red_spec_call_object_is_frozen (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "value") (v5 : B m "list value") :
      (m.holds (m.op "arguments_from" [v5.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family26 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_object_is_frozen" []), v4.val, v5.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_call_object_is_frozen_1" [v2.val]) v3.val)]
  | red_spec_call_object_is_frozen_1_not_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") :
      ((m.op "type_of" [v2.val]) ≠ (m.op "type_object" [])) →
      Family26 m (.expr v0.val v1.val (m.op "spec_call_object_is_frozen_1" [v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v3.val)]
  | red_spec_call_object_is_frozen_1_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list prop_name") (v4 : B m "out") :
      (m.holds (m.op "object_properties_keys_as_list" [v0.val, v2.val, v3.val])) →
      Family26 m (.expr v0.val v1.val (m.op "spec_call_object_is_frozen_1" [v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_call_object_is_frozen_2" [v2.val, v3.val]) v4.val)]
  | red_spec_call_object_is_frozen_2_cons (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list prop_name") (v4 : B m "prop_name") (v5 : B m "out") (v6 : B m "specret full_descriptor") :
      Family26 m (.expr v0.val v1.val (m.op "spec_call_object_is_frozen_2" [v2.val, (m.op "::" [v4.val, v3.val])]) v5.val) [(.spec v0.val v1.val (m.op "spec_object_get_own_prop" [v2.val, v4.val]) v6.val), (.expr v0.val v1.val (m.op "spec_call_object_is_frozen_3" [v2.val, v3.val, v6.val]) v5.val)]
inductive Family27 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_call_object_is_frozen_3_desc_is_data (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "attributes") (v4 : B m "list prop_name") (v5 : B m "object_loc") (v6 : B m "out") :
      (m.holds (m.op "attributes_is_data" [v3.val])) →
      Family27 m (.expr v0.val v2.val (m.op "spec_call_object_is_frozen_3" [v5.val, v4.val, (m.op "dret" [v1.val, v3.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_call_object_is_frozen_4" [v5.val, v4.val, v3.val]) v6.val)]
  | red_spec_call_object_is_frozen_3_desc_is_not_data (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "attributes") (v4 : B m "list prop_name") (v5 : B m "object_loc") (v6 : B m "out") :
      (¬ (m.holds (m.op "attributes_is_data" [v3.val]))) →
      Family27 m (.expr v0.val v2.val (m.op "spec_call_object_is_frozen_3" [v5.val, v4.val, (m.op "dret" [v1.val, v3.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_call_object_is_frozen_5" [v5.val, v4.val, v3.val]) v6.val)]
  | red_spec_call_object_is_frozen_4_prop_is_writable (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "attributes") (v3 : B m "list prop_name") (v4 : B m "object_loc") :
      ((m.op "attributes_writable" [v2.val]) = (m.op "true" [])) →
      Family27 m (.expr v0.val v1.val (m.op "spec_call_object_is_frozen_4" [v4.val, v3.val, v2.val]) (m.op "out_ter" [v0.val, (m.op "false" [])])) []
  | red_spec_call_object_is_frozen_4_prop_is_not_writable (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "attributes") (v3 : B m "list prop_name") (v4 : B m "object_loc") (v5 : B m "out") :
      ((m.op "attributes_writable" [v2.val]) = (m.op "false" [])) →
      Family27 m (.expr v0.val v1.val (m.op "spec_call_object_is_frozen_4" [v4.val, v3.val, v2.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_call_object_is_frozen_5" [v4.val, v3.val, v2.val]) v5.val)]
  | red_spec_call_object_is_frozen_5_prop_configurable (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "attributes") (v3 : B m "list prop_name") (v4 : B m "object_loc") :
      ((m.op "attributes_configurable" [v2.val]) = (m.op "true" [])) →
      Family27 m (.expr v0.val v1.val (m.op "spec_call_object_is_frozen_5" [v4.val, v3.val, v2.val]) (m.op "out_ter" [v0.val, (m.op "false" [])])) []
  | red_spec_call_object_is_frozen_5_prop_not_configurable (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "attributes") (v3 : B m "list prop_name") (v4 : B m "object_loc") (v5 : B m "out") :
      ((m.op "attributes_configurable" [v2.val]) = (m.op "false" [])) →
      Family27 m (.expr v0.val v1.val (m.op "spec_call_object_is_frozen_5" [v4.val, v3.val, v2.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_call_object_is_frozen_2" [v4.val, v3.val]) v5.val)]
  | red_spec_call_object_is_frozen_2_nil (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "bool") :
      (m.holds (m.op "object_extensible" [v0.val, v2.val, v3.val])) →
      Family27 m (.expr v0.val v1.val (m.op "spec_call_object_is_frozen_2" [v2.val, (m.op "nil" [])]) (m.op "out_ter" [v0.val, (m.op "negb" [v3.val])])) []
  | red_spec_call_object_is_extensible (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "value") (v5 : B m "list value") :
      (m.holds (m.op "arguments_from" [v5.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family27 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_object_is_extensible" []), v4.val, v5.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_call_object_is_extensible_1" [v2.val]) v3.val)]
  | red_spec_call_object_is_extensible_1_not_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") :
      ((m.op "type_of" [v2.val]) ≠ (m.op "type_object" [])) →
      Family27 m (.expr v0.val v1.val (m.op "spec_call_object_is_extensible_1" [v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v3.val)]
  | red_spec_call_object_is_extensible_1_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "bool") :
      (m.holds (m.op "object_extensible" [v0.val, v2.val, v3.val])) →
      Family27 m (.expr v0.val v1.val (m.op "spec_call_object_is_extensible_1" [v2.val]) (m.op "out_ter" [v0.val, v3.val])) []
  | red_spec_call_object_proto_to_string (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") (v4 : B m "out") :
      Family27 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_object_proto_to_string" []), v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_call_object_proto_to_string_1" [v2.val]) v4.val)]
  | red_spec_call_object_proto_to_string_1_undef (v0 : B m "state") (v1 : B m "execution_ctx") :
      Family27 m (.expr v0.val v1.val (m.op "spec_call_object_proto_to_string_1" [(m.op "undef" [])]) (m.op "out_ter" [v0.val, (m.op "%string" [(m.op "\"[object Undefined]\"" [])])])) []
  | red_spec_call_object_proto_to_string_1_null (v0 : B m "state") (v1 : B m "execution_ctx") :
      Family27 m (.expr v0.val v1.val (m.op "spec_call_object_proto_to_string_1" [(m.op "null" [])]) (m.op "out_ter" [v0.val, (m.op "%string" [(m.op "\"[object Null]\"" [])])])) []
  | red_spec_call_object_proto_to_string_1_other (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "out") :
      (¬ ((v2.val = (m.op "null" [])) ∨ (v2.val = (m.op "undef" [])))) →
      Family27 m (.expr v0.val v1.val (m.op "spec_call_object_proto_to_string_1" [v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_to_object" [v2.val]) v4.val), (.expr v0.val v1.val (m.op "spec_call_object_proto_to_string_2" [v4.val]) v3.val)]
  | red_spec_call_object_proto_to_string_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "string") (v5 : B m "string") :
      (m.holds (m.op "object_class" [v1.val, v3.val, v5.val])) →
      (v4.val = (m.op "++" [(m.op "\"[object \"" []), (m.op "++" [v5.val, (m.op "\"]\"" [])])])) →
      Family27 m (.expr v0.val v2.val (m.op "spec_call_object_proto_to_string_2" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, v4.val])) []
  | red_spec_call_object_proto_value_of (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") (v4 : B m "out") :
      Family27 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_object_proto_value_of" []), v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_to_object" [v2.val]) v4.val)]
  | red_spec_call_object_proto_has_own_prop (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "list value") (v5 : B m "out") (v6 : B m "out") :
      (m.holds (m.op "arguments_from" [v4.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family27 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_object_proto_has_own_prop" []), v3.val, v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_to_string" [v2.val]) v6.val), (.expr v0.val v1.val (m.op "spec_call_object_proto_has_own_prop_1" [v6.val, v3.val]) v5.val)]
  | red_spec_call_object_proto_has_own_prop_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "string") (v5 : B m "out") (v6 : B m "out") :
      Family27 m (.expr v0.val v2.val (m.op "spec_call_object_proto_has_own_prop_1" [(m.op "out_ter" [v1.val, v4.val]), v3.val]) v5.val) [(.expr v1.val v2.val (m.op "spec_to_object" [v3.val]) v6.val), (.expr v1.val v2.val (m.op "spec_call_object_proto_has_own_prop_2" [v6.val, v4.val]) v5.val)]
  | red_spec_call_object_proto_has_own_prop_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "string") (v5 : B m "out") (v6 : B m "specret full_descriptor") :
      Family27 m (.expr v0.val v2.val (m.op "spec_call_object_proto_has_own_prop_2" [(m.op "out_ter" [v1.val, v3.val]), v4.val]) v5.val) [(.spec v1.val v2.val (m.op "spec_object_get_own_prop" [v3.val, v4.val]) v6.val), (.expr v1.val v2.val (m.op "spec_call_object_proto_has_own_prop_3" [v6.val]) v5.val)]
  | red_spec_call_object_proto_has_own_prop_3_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") :
      Family27 m (.expr v0.val v2.val (m.op "spec_call_object_proto_has_own_prop_3" [(m.op "ret" [v1.val, (m.op "full_descriptor_undef" [])])]) (m.op "out_ter" [v1.val, (m.op "false" [])])) []
  | red_spec_call_object_proto_has_own_prop_3_not_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "attributes") :
      Family27 m (.expr v0.val v2.val (m.op "spec_call_object_proto_has_own_prop_3" [(m.op "dret" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, (m.op "true" [])])) []
  | red_spec_call_object_proto_is_prototype_of_not_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") (v4 : B m "value") (v5 : B m "out") :
      (m.holds (m.op "arguments_from" [v3.val, (m.op "::" [v4.val, (m.op "nil" [])])])) →
      Family27 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_object_proto_is_prototype_of" []), v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_call_object_proto_is_prototype_of_2_1" [v4.val, v2.val]) v5.val)]
  | red_spec_call_object_proto_is_prototype_of_1_not_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") :
      ((m.op "type_of" [v2.val]) ≠ (m.op "type_object" [])) →
      Family27 m (.expr v0.val v1.val (m.op "spec_call_object_proto_is_prototype_of_2_1" [v2.val, v3.val]) (m.op "out_ter" [v0.val, (m.op "false" [])])) []
  | red_spec_call_object_proto_is_prototype_of_1_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "out") (v5 : B m "out") :
      Family27 m (.expr v0.val v1.val (m.op "spec_call_object_proto_is_prototype_of_2_1" [v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_to_object" [v3.val]) v4.val), (.expr v0.val v1.val (m.op "spec_call_object_proto_is_prototype_of_2_2" [v4.val, v2.val]) v5.val)]
inductive Family28 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_call_object_proto_is_prototype_of_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "object_loc") (v5 : B m "out") :
      Family28 m (.expr v0.val v2.val (m.op "spec_call_object_proto_is_prototype_of_2_2" [(m.op "out_ter" [v1.val, v4.val]), v3.val]) v5.val) [(.expr v1.val v2.val (m.op "spec_call_object_proto_is_prototype_of_2_3" [v4.val, v3.val]) v5.val)]
  | red_spec_call_object_proto_is_prototype_of_3 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "out") :
      (m.holds (m.op "object_proto" [v0.val, v2.val, v4.val])) →
      Family28 m (.expr v0.val v1.val (m.op "spec_call_object_proto_is_prototype_of_2_3" [v3.val, v2.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_call_object_proto_is_prototype_of_2_4" [v3.val, v4.val]) v5.val)]
  | red_spec_call_object_proto_is_prototype_of_4_null (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") :
      Family28 m (.expr v0.val v1.val (m.op "spec_call_object_proto_is_prototype_of_2_4" [v2.val, (m.op "null" [])]) (m.op "out_ter" [v0.val, (m.op "false" [])])) []
  | red_spec_call_object_proto_is_prototype_of_4_equal (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") :
      Family28 m (.expr v0.val v1.val (m.op "spec_call_object_proto_is_prototype_of_2_4" [v2.val, v2.val]) (m.op "out_ter" [v0.val, (m.op "true" [])])) []
  | red_spec_call_object_proto_is_prototype_of_4_not_equal (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "object_loc") (v4 : B m "out") :
      (v3.val ≠ v2.val) →
      Family28 m (.expr v0.val v1.val (m.op "spec_call_object_proto_is_prototype_of_2_4" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_call_object_proto_is_prototype_of_2_3" [v2.val, v3.val]) v4.val)]
  | red_spec_call_object_proto_prop_is_enumerable (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "value") (v5 : B m "list value") :
      (m.holds (m.op "arguments_from" [v5.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family28 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_object_proto_prop_is_enumerable" []), v4.val, v5.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_call_object_proto_prop_is_enumerable_1" [v2.val, v4.val]) v3.val)]
  | red_spec_call_object_proto_prop_is_enumerable_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "value") (v4 : B m "out") (v5 : B m "out") :
      Family28 m (.expr v0.val v1.val (m.op "spec_call_object_proto_prop_is_enumerable_1" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_to_string" [v2.val]) v5.val), (.expr v0.val v1.val (m.op "spec_call_object_proto_prop_is_enumerable_2" [v3.val, v5.val]) v4.val)]
  | red_spec_call_object_proto_prop_is_enumerable_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "string") (v5 : B m "out") (v6 : B m "out") :
      Family28 m (.expr v0.val v2.val (m.op "spec_call_object_proto_prop_is_enumerable_2" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) v5.val) [(.expr v1.val v2.val (m.op "spec_to_object" [v3.val]) v6.val), (.expr v1.val v2.val (m.op "spec_call_object_proto_prop_is_enumerable_3" [v6.val, v4.val]) v5.val)]
  | red_spec_call_object_proto_prop_is_enumerable_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "out") (v6 : B m "specret full_descriptor") :
      Family28 m (.expr v0.val v2.val (m.op "spec_call_object_proto_prop_is_enumerable_3" [(m.op "out_ter" [v1.val, v3.val]), v4.val]) v5.val) [(.spec v1.val v2.val (m.op "spec_object_get_own_prop" [v3.val, v4.val]) v6.val), (.expr v1.val v2.val (m.op "spec_call_object_proto_prop_is_enumerable_4" [v6.val]) v5.val)]
  | red_spec_call_object_proto_prop_is_enumerable_4_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") :
      Family28 m (.expr v1.val v2.val (m.op "spec_call_object_proto_prop_is_enumerable_4" [(m.op "dret" [v0.val, (m.op "full_descriptor_undef" [])])]) (m.op "out_ter" [v0.val, (m.op "false" [])])) []
  | red_spec_call_object_proto_prop_is_enumerable_4_not_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "attributes") (v4 : B m "bool") :
      (v4.val = (m.op "attributes_enumerable" [v3.val])) →
      Family28 m (.expr v1.val v2.val (m.op "spec_call_object_proto_prop_is_enumerable_4" [(m.op "dret" [v0.val, v3.val])]) (m.op "out_ter" [v0.val, v4.val])) []
  | red_spec_call_function_proto_invoked (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") :
      Family28 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_function_proto" []), v2.val, v3.val]) (m.op "out_ter" [v0.val, (m.op "undef" [])])) []
  | red_spec_object_get_1_function (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "out") (v6 : B m "out") :
      Family28 m (.expr v0.val v1.val (m.op "spec_object_get_1" [(m.op "builtin_get_function" []), v2.val, v3.val, v4.val]) v6.val) [(.expr v0.val v1.val (m.op "spec_object_get_1" [(m.op "builtin_get_default" []), v2.val, v3.val, v4.val]) v5.val), (.expr v0.val v1.val (m.op "spec_function_get_1" [v3.val, v4.val, v5.val]) v6.val)]
  | red_spec_function_get_1_error (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "value") (v6 : B m "out") :
      (m.holds (m.op "spec_function_get_error_case" [v1.val, v4.val, v5.val])) →
      Family28 m (.expr v0.val v2.val (m.op "spec_function_get_1" [v3.val, v4.val, (m.op "out_ter" [v1.val, v5.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_error" [(m.op "native_error_type" [])]) v6.val)]
  | red_spec_function_get_1_normal (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "value") :
      (¬ (m.holds (m.op "spec_function_get_error_case" [v1.val, v4.val, v5.val]))) →
      Family28 m (.expr v0.val v2.val (m.op "spec_function_get_1" [v3.val, v4.val, (m.op "out_ter" [v1.val, v5.val])]) (m.op "out_ter" [v1.val, v5.val])) []
  | red_spec_call_function_not_callable (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "out") (v3 : B m "value") (v4 : B m "list value") :
      (¬ (m.holds (m.op "is_callable" [v0.val, v3.val]))) →
      Family28 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_function_proto_call" []), v3.val, v4.val]) v2.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v2.val)]
  | red_spec_call_function_callable (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "out") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "list value") (v6 : B m "value") (v7 : B m "list value") :
      (v4.val = (m.op "value_object" [v3.val])) →
      (m.holds (m.op "is_callable" [v0.val, v3.val])) →
      (m.holds (m.op "arguments_first_and_rest" [v5.val, (m.op "," [v6.val, v7.val])])) →
      Family28 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_function_proto_call" []), v4.val, v5.val]) v2.val) [(.expr v0.val v1.val (m.op "spec_call" [v3.val, v6.val, v7.val]) v2.val)]
  | red_spec_object_has_instance_1_function_prim (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prim") :
      Family28 m (.expr v0.val v1.val (m.op "spec_object_has_instance_1" [(m.op "builtin_has_instance_function" []), v2.val, (m.op "value_prim" [v3.val])]) (m.op "out_ter" [v0.val, (m.op "false" [])])) []
  | red_spec_object_has_instance_1_function_object (v0 : B m "out") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "object_loc") (v5 : B m "out") :
      Family28 m (.expr v1.val v2.val (m.op "spec_object_has_instance_1" [(m.op "builtin_has_instance_function" []), v3.val, (m.op "value_object" [v4.val])]) v5.val) [(.expr v1.val v2.val (m.op "spec_object_get" [v3.val, (m.op "\"prototype\"" [])]) v0.val), (.expr v1.val v2.val (m.op "spec_function_has_instance_1" [v4.val, v0.val]) v5.val)]
  | red_spec_function_has_instance_1_prim (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "out") :
      ((m.op "type_of" [v4.val]) ≠ (m.op "type_object" [])) →
      Family28 m (.expr v0.val v2.val (m.op "spec_function_has_instance_1" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) v5.val) [(.expr v1.val v2.val (m.op "spec_error" [(m.op "native_error_type" [])]) v5.val)]
  | red_spec_function_has_instance_1_object (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "object_loc") (v5 : B m "out") :
      Family28 m (.expr v0.val v2.val (m.op "spec_function_has_instance_1" [v3.val, (m.op "out_ter" [v1.val, (m.op "value_object" [v4.val])])]) v5.val) [(.expr v1.val v2.val (m.op "spec_function_has_instance_2" [v4.val, v3.val]) v5.val)]
  | red_spec_function_has_instance_2 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "out") :
      (m.holds (m.op "object_proto" [v0.val, v3.val, v4.val])) →
      Family28 m (.expr v0.val v1.val (m.op "spec_function_has_instance_2" [v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_function_has_instance_3" [v2.val, v4.val]) v5.val)]
  | red_spec_function_has_instance_3_null (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") :
      Family28 m (.expr v0.val v1.val (m.op "spec_function_has_instance_3" [v2.val, (m.op "null" [])]) (m.op "out_ter" [v0.val, (m.op "false" [])])) []
  | red_spec_function_has_instance_3_eq (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") :
      (v3.val = v2.val) →
      Family28 m (.expr v0.val v1.val (m.op "spec_function_has_instance_3" [v2.val, v3.val]) (m.op "out_ter" [v0.val, (m.op "true" [])])) []
inductive Family29 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_function_has_instance_3_neq (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "object_loc") (v4 : B m "out") :
      (v3.val ≠ v2.val) →
      Family29 m (.expr v0.val v1.val (m.op "spec_function_has_instance_3" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_function_has_instance_2" [v2.val, v3.val]) v4.val)]
  | red_spec_function_proto_to_string_not_callable (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") (v4 : B m "out") :
      (¬ (m.holds (m.op "is_callable" [v0.val, v2.val]))) →
      Family29 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_function_proto_to_string" []), v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v4.val)]
  | red_spec_function_apply_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "list value") :
      (¬ (m.holds (m.op "is_callable" [v0.val, v2.val]))) →
      Family29 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_function_proto_apply" []), v2.val, v4.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v3.val)]
  | red_spec_function_apply_1_2 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "object_loc") (v5 : B m "list value") (v6 : B m "value") (v7 : B m "value") :
      (m.holds (m.op "is_callable" [v0.val, v2.val])) →
      (v2.val = (m.op "value_object" [v4.val])) →
      (m.holds (m.op "arguments_from" [v5.val, (m.op "::" [v6.val, (m.op "::" [v7.val, (m.op "nil" [])])])])) →
      Family29 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_function_proto_apply" []), v2.val, v5.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_function_proto_apply" [v4.val, v6.val, v7.val]) v3.val)]
  | red_spec_function_apply_2 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "value") (v5 : B m "out") :
      ((v4.val = (m.op "null" [])) ∨ (v4.val = (m.op "undef" []))) →
      Family29 m (.expr v0.val v1.val (m.op "spec_function_proto_apply" [v2.val, v3.val, v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_call" [v2.val, v3.val, (m.op "nil" [])]) v5.val)]
  | red_spec_function_apply_3 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "value") (v5 : B m "object_loc") (v6 : B m "out") :
      ((v4.val ≠ (m.op "null" [])) ∧ ((v4.val ≠ (m.op "undef" [])) ∧ (v4.val ≠ (m.op "value_object" [v5.val])))) →
      Family29 m (.expr v0.val v1.val (m.op "spec_function_proto_apply" [v2.val, v3.val, v4.val]) v6.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v6.val)]
  | red_spec_function_apply_4 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "value") (v5 : B m "object_loc") (v6 : B m "out") (v7 : B m "out") :
      (v4.val = (m.op "value_object" [v5.val])) →
      Family29 m (.expr v0.val v1.val (m.op "spec_function_proto_apply" [v2.val, v3.val, v4.val]) v7.val) [(.expr v0.val v1.val (m.op "spec_object_get" [v5.val, (m.op "\"length\"" [])]) v6.val), (.expr v0.val v1.val (m.op "spec_function_proto_apply_1" [v2.val, v3.val, v5.val, v6.val]) v7.val)]
  | red_spec_function_apply_5 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "object_loc") (v6 : B m "value") (v7 : B m "specret int") (v8 : B m "out") :
      Family29 m (.expr v0.val v2.val (m.op "spec_function_proto_apply_1" [v3.val, v4.val, v5.val, (m.op "out_ter" [v1.val, v6.val])]) v8.val) [(.spec v1.val v2.val (m.op "spec_to_uint32" [v6.val]) v7.val), (.expr v1.val v2.val (m.op "spec_function_proto_apply_2" [v3.val, v4.val, v5.val, v7.val]) v8.val)]
  | red_spec_function_apply_6 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "object_loc") (v6 : B m "int") (v7 : B m "specret (list value)") (v8 : B m "out") :
      Family29 m (.expr v0.val v2.val (m.op "spec_function_proto_apply_2" [v3.val, v4.val, v5.val, (m.op "ret" [v1.val, v6.val])]) v8.val) [(.spec v1.val v2.val (m.op "spec_function_proto_apply_get_args" [v5.val, (m.op "0" []), v6.val]) v7.val), (.expr v1.val v2.val (m.op "spec_function_proto_apply_3" [v3.val, v4.val, v7.val]) v8.val)]
  | red_spec_function_apply_7 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "list value") (v6 : B m "out") :
      Family29 m (.expr v0.val v2.val (m.op "spec_function_proto_apply_3" [v3.val, v4.val, (m.op "ret" [v1.val, v5.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_call" [v3.val, v4.val, v5.val]) v6.val)]
  | red_spec_function_bind_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "list value") :
      (¬ (m.holds (m.op "is_callable" [v0.val, v2.val]))) →
      Family29 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_function_proto_bind" []), v2.val, v4.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v3.val)]
  | red_spec_function_bind_2 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "list value") (v6 : B m "out") (v7 : B m "list value") :
      (m.holds (m.op "is_callable" [v0.val, v2.val])) →
      (v2.val = (m.op "value_object" [v3.val])) →
      (m.holds (m.op "arguments_first_and_rest" [v7.val, (m.op "," [v4.val, v5.val])])) →
      Family29 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_function_proto_bind" []), v2.val, v7.val]) v6.val) [(.expr v0.val v1.val (m.op "spec_function_proto_bind_1" [v3.val, v4.val, v5.val]) v6.val)]
  | red_spec_function_bind_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "object_loc") (v5 : B m "value") (v6 : B m "list value") (v7 : B m "object") (v8 : B m "object") (v9 : B m "object") (v10 : B m "object") (v11 : B m "object") (v12 : B m "object") (v13 : B m "object") (v14 : B m "out") :
      (v7.val = (m.op "object_new" [(m.op "prealloc_object_proto" []), (m.op "\"Object\"" [])])) →
      (v8.val = (m.op "object_with_get" [v7.val, (m.op "builtin_get_function" [])])) →
      (v9.val = (m.op "object_with_details" [v8.val, (m.op "None" []), (m.op "None" []), (m.op "None" []), (m.op "Some" [v4.val]), (m.op "Some" [v5.val]), (m.op "Some" [v6.val]), (m.op "None" [])])) →
      (v10.val = (m.op "object_set_class" [v9.val, (m.op "\"Function\"" [])])) →
      (v11.val = (m.op "object_set_proto" [v10.val, (m.op "prealloc_function_proto" [])])) →
      (v12.val = (m.op "object_with_invokation" [v11.val, (m.op "Some" [(m.op "construct_after_bind" [])]), (m.op "Some" [(m.op "call_after_bind" [])]), (m.op "Some" [(m.op "builtin_has_instance_after_bind" [])])])) →
      (v13.val = (m.op "object_set_extensible" [v12.val, (m.op "true" [])])) →
      ((m.op "," [v3.val, v1.val]) = (m.op "object_alloc" [v0.val, v13.val])) →
      Family29 m (.expr v0.val v2.val (m.op "spec_function_proto_bind_1" [v4.val, v5.val, v6.val]) v14.val) [(.expr v1.val v2.val (m.op "spec_function_proto_bind_2" [v3.val, v4.val, v6.val]) v14.val)]
  | red_spec_function_bind_4 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "object_loc") (v4 : B m "list value") (v5 : B m "specret int") (v6 : B m "out") :
      Family29 m (.expr v0.val v1.val (m.op "spec_function_proto_bind_2" [v2.val, v3.val, v4.val]) v6.val) [(.spec v0.val v1.val (m.op "spec_function_proto_bind_length" [v3.val, v4.val]) v5.val), (.expr v0.val v1.val (m.op "spec_function_proto_bind_3" [v2.val, v5.val]) v6.val)]
  | red_spec_function_bind_5 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "out") :
      Family29 m (.expr v0.val v2.val (m.op "spec_function_proto_bind_3" [v3.val, (m.op "ret" [v1.val, v4.val])]) v5.val) [(.expr v1.val v2.val (m.op "spec_function_proto_bind_4" [v3.val, v4.val]) v5.val)]
  | red_spec_function_bind_6 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "attributes") (v6 : B m "out") :
      (v5.val = (m.op "attributes_data_intro" [(m.op "JsNumber.of_int" [v4.val]), (m.op "false" []), (m.op "false" []), (m.op "false" [])])) →
      (m.holds (m.op "object_set_property" [v0.val, v3.val, (m.op "\"length\"" []), v5.val, v1.val])) →
      Family29 m (.expr v0.val v2.val (m.op "spec_function_proto_bind_4" [v3.val, v4.val]) v6.val) [(.expr v1.val v2.val (m.op "spec_function_proto_bind_5" [v3.val]) v6.val)]
  | red_spec_function_bind_7 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "out") (v4 : B m "out") (v5 : B m "value") (v6 : B m "attributes") :
      (v5.val = (m.op "value_object" [(m.op "prealloc_throw_type_error" [])])) →
      (v6.val = (m.op "attributes_accessor_intro" [v5.val, v5.val, (m.op "false" []), (m.op "false" [])])) →
      Family29 m (.expr v0.val v1.val (m.op "spec_function_proto_bind_5" [v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_object_define_own_prop" [v2.val, (m.op "\"caller\"" []), v6.val, (m.op "false" [])]) v4.val), (.expr v0.val v1.val (m.op "spec_function_proto_bind_6" [v2.val, v4.val]) v3.val)]
  | red_spec_function_bind_8 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "out") (v5 : B m "out") (v6 : B m "value") (v7 : B m "attributes") (v8 : B m "bool") :
      (v6.val = (m.op "value_object" [(m.op "prealloc_throw_type_error" [])])) →
      (v7.val = (m.op "attributes_accessor_intro" [v6.val, v6.val, (m.op "false" []), (m.op "false" [])])) →
      Family29 m (.expr v0.val v2.val (m.op "spec_function_proto_bind_6" [v3.val, (m.op "out_ter" [v1.val, v8.val])]) v4.val) [(.expr v1.val v2.val (m.op "spec_object_define_own_prop" [v3.val, (m.op "\"arguments\"" []), v7.val, (m.op "false" [])]) v5.val), (.expr v1.val v2.val (m.op "spec_function_proto_bind_7" [v3.val, v5.val]) v4.val)]
  | red_spec_function_bind_9 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "bool") :
      Family29 m (.expr v0.val v2.val (m.op "spec_function_proto_bind_7" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_spec_call_1_after_bind_full (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "list value") (v5 : B m "out") (v6 : B m "list value") (v7 : B m "value") (v8 : B m "object_loc") (v9 : B m "list value") :
      (m.holds (m.op "object_method" [(m.op "object_bound_args_" []), v0.val, v2.val, (m.op "Some" [v6.val])])) →
      (m.holds (m.op "object_method" [(m.op "object_bound_this_" []), v0.val, v2.val, (m.op "Some" [v7.val])])) →
      (m.holds (m.op "object_method" [(m.op "object_target_function_" []), v0.val, v2.val, (m.op "Some" [v8.val])])) →
      (v9.val = (m.op "LibList.append" [v6.val, v4.val])) →
      Family29 m (.expr v0.val v1.val (m.op "spec_call_1" [(m.op "call_after_bind" []), v2.val, v3.val, v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_call" [v8.val, v7.val, v9.val]) v5.val)]
  | red_spec_construct_1_after_bind (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list value") (v4 : B m "out") (v5 : B m "object_loc") :
      (m.holds (m.op "object_method" [(m.op "object_target_function_" []), v0.val, v2.val, (m.op "Some" [v5.val])])) →
      Family29 m (.expr v0.val v1.val (m.op "spec_construct_1" [(m.op "construct_after_bind" []), v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_construct_1_after_bind" [v2.val, v3.val, v5.val]) v4.val)]
  | red_spec_construct_1_after_bind_1_some (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list value") (v4 : B m "construct") (v5 : B m "out") (v6 : B m "object_loc") (v7 : B m "list value") (v8 : B m "list value") :
      (m.holds (m.op "object_method" [(m.op "object_construct_" []), v0.val, v6.val, (m.op "Some" [v4.val])])) →
      (m.holds (m.op "object_method" [(m.op "object_bound_args_" []), v0.val, v2.val, (m.op "Some" [v7.val])])) →
      (v8.val = (m.op "LibList.append" [v7.val, v3.val])) →
      Family29 m (.expr v0.val v1.val (m.op "spec_construct_1_after_bind" [v2.val, v3.val, v6.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_construct_1" [v4.val, v6.val, v8.val]) v5.val)]
  | red_spec_construct_1_after_bind_1_none (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list value") (v4 : B m "object_loc") (v5 : B m "out") :
      (m.holds (m.op "object_method" [(m.op "object_construct_" []), v0.val, v4.val, (m.op "None" [])])) →
      Family29 m (.expr v0.val v1.val (m.op "spec_construct_1_after_bind" [v2.val, v3.val, v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v5.val)]
  | red_spec_object_has_instance_after_bind (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "out") :
      Family29 m (.expr v0.val v1.val (m.op "spec_object_has_instance_1" [(m.op "builtin_has_instance_after_bind" []), v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_function_has_instance_after_bind_1" [v2.val, v3.val]) v4.val)]
inductive Family30 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_function_has_instance_after_bind_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "out") :
      (m.holds (m.op "object_method" [(m.op "object_target_function_" []), v0.val, v2.val, (m.op "Some" [v3.val])])) →
      Family30 m (.expr v0.val v1.val (m.op "spec_function_has_instance_after_bind_1" [v2.val, v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_function_has_instance_after_bind_2" [v3.val, v4.val]) v5.val)]
  | red_spec_function_has_instance_after_bind_2_none (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "out") :
      (m.holds (m.op "object_method" [(m.op "object_has_instance_" []), v0.val, v2.val, (m.op "None" [])])) →
      Family30 m (.expr v0.val v1.val (m.op "spec_function_has_instance_after_bind_2" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v4.val)]
  | red_spec_function_has_instance_after_bind_2_some (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "builtin_has_instance") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "out") :
      (m.holds (m.op "object_method" [(m.op "object_has_instance_" []), v0.val, v3.val, (m.op "Some" [v2.val])])) →
      Family30 m (.expr v0.val v1.val (m.op "spec_function_has_instance_after_bind_2" [v3.val, v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_object_has_instance_1" [v2.val, v3.val, v4.val]) v5.val)]
  | red_spec_call_to_construct_array (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") (v4 : B m "out") :
      Family30 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_array" []), v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_construct_prealloc" [(m.op "prealloc_array" []), v3.val]) v4.val)]
  | red_spec_call_array_new_no_args (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "list value") (v3 : B m "out") :
      (v2.val = (m.op "nil" [])) →
      Family30 m (.expr v0.val v1.val (m.op "spec_construct_prealloc" [(m.op "prealloc_array" []), v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_call_array_new_1" [v2.val]) v3.val)]
  | red_spec_call_array_new_multiple_args (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "list value") (v3 : B m "value") (v4 : B m "value") (v5 : B m "list value") (v6 : B m "out") :
      (v2.val = (m.op "::" [v3.val, (m.op "::" [v4.val, v5.val])])) →
      Family30 m (.expr v0.val v1.val (m.op "spec_construct_prealloc" [(m.op "prealloc_array" []), v2.val]) v6.val) [(.expr v0.val v1.val (m.op "spec_call_array_new_1" [v2.val]) v6.val)]
  | red_spec_call_array_new_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "list value") (v4 : B m "object") (v5 : B m "object") (v6 : B m "object_loc") (v7 : B m "out") :
      (v5.val = (m.op "object_new" [(m.op "prealloc_array_proto" []), (m.op "\"Array\"" [])])) →
      (v4.val = (m.op "object_for_array" [v5.val, (m.op "builtin_define_own_prop_array" [])])) →
      ((m.op "," [v6.val, v1.val]) = (m.op "object_alloc" [v0.val, v4.val])) →
      Family30 m (.expr v0.val v2.val (m.op "spec_call_array_new_1" [v3.val]) v7.val) [(.expr v1.val v2.val (m.op "spec_call_array_new_2" [v6.val, v3.val]) v7.val)]
  | red_spec_call_array_new_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "list value") (v5 : B m "out") :
      (m.holds (m.op "object_set_property" [v0.val, v3.val, (m.op "\"length\"" []), (m.op "attributes_data_intro" [(m.op "JsNumber.of_int" [(m.op "length" [v4.val])]), (m.op "true" []), (m.op "false" []), (m.op "false" [])]), v1.val])) →
      Family30 m (.expr v0.val v2.val (m.op "spec_call_array_new_2" [v3.val, v4.val]) v5.val) [(.expr v1.val v2.val (m.op "spec_call_array_new_3" [v3.val, v4.val, (m.op "0" [])]) v5.val)]
  | red_spec_call_array_new_3_nonempty (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "list value") (v6 : B m "int") (v7 : B m "out") :
      (m.holds (m.op "object_set_property" [v0.val, v3.val, (m.op "JsNumber.to_string" [(m.op "JsNumber.of_int" [v6.val])]), (m.op "attributes_data_intro" [v4.val, (m.op "true" []), (m.op "true" []), (m.op "true" [])]), v1.val])) →
      Family30 m (.expr v0.val v2.val (m.op "spec_call_array_new_3" [v3.val, (m.op "::" [v4.val, v5.val]), v6.val]) v7.val) [(.expr v1.val v2.val (m.op "spec_call_array_new_3" [v3.val, v5.val, (m.op "+" [v6.val, (m.op "1" [])])]) v7.val)]
  | red_spec_call_array_new_3_empty (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") :
      Family30 m (.expr v0.val v1.val (m.op "spec_call_array_new_3" [v2.val, (m.op "nil" []), v3.val]) (m.op "out_ter" [v0.val, v2.val])) []
  | red_spec_call_array_new_single_arg (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "list value") (v3 : B m "value") (v4 : B m "out") :
      (v2.val = (m.op "::" [v3.val, (m.op "nil" [])])) →
      Family30 m (.expr v0.val v1.val (m.op "spec_construct_prealloc" [(m.op "prealloc_array" []), v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_call_array_new_single_1" [v3.val]) v4.val)]
  | red_spec_call_array_new_single_allocate (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "object") (v5 : B m "object") (v6 : B m "object_loc") (v7 : B m "out") :
      (v5.val = (m.op "object_new" [(m.op "prealloc_array_proto" []), (m.op "\"Array\"" [])])) →
      (v4.val = (m.op "object_for_array" [v5.val, (m.op "builtin_define_own_prop_array" [])])) →
      ((m.op "," [v6.val, v1.val]) = (m.op "object_alloc" [v0.val, v4.val])) →
      Family30 m (.expr v0.val v2.val (m.op "spec_call_array_new_single_1" [v3.val]) v7.val) [(.expr v1.val v2.val (m.op "spec_call_array_new_single_2" [v6.val, v3.val]) v7.val)]
  | red_spec_call_array_new_single_not_prim_number (v0 : B m "state") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "object_loc") (v5 : B m "value") (v6 : B m "number") :
      (v5.val ≠ (m.op "value_prim" [(m.op "prim_number" [v6.val])])) →
      (m.holds (m.op "object_set_property" [v0.val, v4.val, (m.op "\"0\"" []), (m.op "attributes_data_intro" [v5.val, (m.op "true" []), (m.op "true" []), (m.op "true" [])]), v1.val])) →
      (m.holds (m.op "object_set_property" [v1.val, v4.val, (m.op "\"length\"" []), (m.op "attributes_data_intro" [(m.op "JsNumber.of_int" [(m.op "1" [])]), (m.op "true" []), (m.op "false" []), (m.op "false" [])]), v2.val])) →
      Family30 m (.expr v0.val v3.val (m.op "spec_call_array_new_single_2" [v4.val, v5.val]) (m.op "out_ter" [v2.val, v4.val])) []
  | red_spec_call_array_new_single_prim_number (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "out") (v5 : B m "number") (v6 : B m "specret int") :
      (v3.val = (m.op "value_prim" [(m.op "prim_number" [v5.val])])) →
      Family30 m (.expr v0.val v1.val (m.op "spec_call_array_new_single_2" [v2.val, v3.val]) v4.val) [(.spec v0.val v1.val (m.op "spec_to_uint32" [v5.val]) v6.val), (.expr v0.val v1.val (m.op "spec_call_array_new_single_3" [v2.val, v5.val, v6.val]) v4.val)]
  | red_spec_call_array_new_single_number_correct (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "number") (v5 : B m "int") (v6 : B m "out") :
      ((m.op "JsNumber.of_int" [v5.val]) = v4.val) →
      Family30 m (.expr v0.val v2.val (m.op "spec_call_array_new_single_3" [v3.val, v4.val, (m.op "ret" [v1.val, v5.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_call_array_new_single_4" [v3.val, v5.val]) v6.val)]
  | red_spec_call_array_new_single_set_length (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") :
      (m.holds (m.op "object_set_property" [v0.val, v3.val, (m.op "\"length\"" []), (m.op "attributes_data_intro" [(m.op "JsNumber.of_int" [v4.val]), (m.op "true" []), (m.op "false" []), (m.op "false" [])]), v1.val])) →
      Family30 m (.expr v0.val v2.val (m.op "spec_call_array_new_single_4" [v3.val, v4.val]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_spec_call_array_new_single_number_incorrect (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "number") (v5 : B m "int") (v6 : B m "out") :
      ((m.op "JsNumber.of_int" [v5.val]) ≠ v4.val) →
      Family30 m (.expr v0.val v2.val (m.op "spec_call_array_new_single_3" [v3.val, v4.val, (m.op "ret" [v1.val, v5.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_error" [(m.op "native_error_range" [])]) v6.val)]
  | red_spec_call_array_is_array_fetch_arg (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "list value") (v5 : B m "value") :
      (m.holds (m.op "arguments_from" [v4.val, (m.op "::" [v5.val, (m.op "nil" [])])])) →
      Family30 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_array_is_array" []), v2.val, v4.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_call_array_is_array_1" [v5.val]) v3.val)]
  | red_spec_call_array_is_array_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") :
      ((m.op "type_of" [v2.val]) ≠ (m.op "type_object" [])) →
      Family30 m (.expr v0.val v1.val (m.op "spec_call_array_is_array_1" [v2.val]) (m.op "out_ter" [v0.val, (m.op "false" [])])) []
  | red_spec_call_array_is_array_2_branch (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "object_loc") (v4 : B m "class_name") (v5 : B m "out") :
      (v2.val = (m.op "value_object" [v3.val])) →
      (m.holds (m.op "object_method" [(m.op "object_class_" []), v0.val, v3.val, v4.val])) →
      Family30 m (.expr v0.val v1.val (m.op "spec_call_array_is_array_1" [v2.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_call_array_is_array_2_3" [v4.val]) v5.val)]
  | red_spec_call_array_is_array_2 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "class_name") :
      (v2.val = (m.op "\"Array\"" [])) →
      Family30 m (.expr v0.val v1.val (m.op "spec_call_array_is_array_2_3" [v2.val]) (m.op "out_ter" [v0.val, (m.op "true" [])])) []
  | red_spec_call_array_is_array_3 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "class_name") :
      Family30 m (.expr v0.val v1.val (m.op "spec_call_array_is_array_2_3" [v2.val]) (m.op "out_ter" [v0.val, (m.op "false" [])])) []
  | red_spec_call_array_proto_to_string (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") (v4 : B m "out") (v5 : B m "out") :
      Family30 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_array_proto_to_string" []), v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_to_object" [v2.val]) v4.val), (.expr v0.val v1.val (m.op "spec_call_array_proto_to_string" [v4.val]) v5.val)]
  | red_spec_call_array_proto_to_string_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "out") (v5 : B m "out") :
      Family30 m (.expr v0.val v2.val (m.op "spec_call_array_proto_to_string" [(m.op "out_ter" [v1.val, v3.val])]) v4.val) [(.expr v1.val v2.val (m.op "spec_object_get" [v3.val, (m.op "\"join\"" [])]) v5.val), (.expr v1.val v2.val (m.op "spec_call_array_proto_to_string_1" [v3.val, v5.val]) v4.val)]
inductive Family31 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_call_array_proto_to_string_2_false (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "out") (v5 : B m "value") :
      (¬ (m.holds (m.op "is_callable" [v1.val, v5.val]))) →
      Family31 m (.expr v0.val v2.val (m.op "spec_call_array_proto_to_string_1" [v3.val, (m.op "out_ter" [v1.val, v5.val])]) v4.val) [(.expr v1.val v2.val (m.op "spec_call_prealloc" [(m.op "prealloc_object_proto_to_string" []), v3.val, (m.op "nil" [])]) v4.val)]
  | red_spec_call_array_proto_to_string_2_true (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "out") (v5 : B m "value") (v6 : B m "object_loc") :
      (m.holds (m.op "is_callable" [v1.val, v5.val])) →
      (v5.val = (m.op "value_object" [v6.val])) →
      Family31 m (.expr v0.val v2.val (m.op "spec_call_array_proto_to_string_1" [v3.val, (m.op "out_ter" [v1.val, v5.val])]) v4.val) [(.expr v1.val v2.val (m.op "spec_call" [v6.val, v3.val, (m.op "nil" [])]) v4.val)]
  | red_spec_call_array_proto_join (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") (v4 : B m "out") (v5 : B m "out") :
      Family31 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_array_proto_join" []), v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_to_object" [v2.val]) v4.val), (.expr v0.val v1.val (m.op "spec_call_array_proto_join" [v4.val, v3.val]) v5.val)]
  | red_spec_call_array_proto_join_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "out") (v5 : B m "out") (v6 : B m "list value") :
      Family31 m (.expr v0.val v2.val (m.op "spec_call_array_proto_join" [(m.op "out_ter" [v1.val, v3.val]), v6.val]) v4.val) [(.expr v1.val v2.val (m.op "spec_object_get" [v3.val, (m.op "\"length\"" [])]) v5.val), (.expr v1.val v2.val (m.op "spec_call_array_proto_join_1" [v3.val, v5.val, v6.val]) v4.val)]
  | red_spec_call_array_proto_join_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "out") (v6 : B m "specret int") (v7 : B m "list value") :
      Family31 m (.expr v0.val v2.val (m.op "spec_call_array_proto_join_1" [v3.val, (m.op "out_ter" [v1.val, v4.val]), v7.val]) v5.val) [(.spec v1.val v2.val (m.op "spec_to_uint32" [v4.val]) v6.val), (.expr v1.val v2.val (m.op "spec_call_array_proto_join_2" [v3.val, v6.val, v7.val]) v5.val)]
  | red_spec_call_array_proto_join_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "out") (v6 : B m "list value") (v7 : B m "value") :
      (m.holds (m.op "arguments_from" [v6.val, (m.op "::" [v7.val, (m.op "nil" [])])])) →
      Family31 m (.expr v0.val v2.val (m.op "spec_call_array_proto_join_2" [v3.val, (m.op "ret" [v1.val, v4.val]), v6.val]) v5.val) [(.expr v1.val v2.val (m.op "spec_call_array_proto_join_3" [v3.val, v4.val, v7.val]) v5.val)]
  | red_spec_call_array_proto_join_3_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "out") (v6 : B m "out") (v7 : B m "value") :
      (v7.val = (m.op "undef" [])) →
      Family31 m (.expr v0.val v2.val (m.op "spec_call_array_proto_join_3" [v3.val, v4.val, v7.val]) v5.val) [(.expr v1.val v2.val (m.op "spec_to_string" [(m.op "\",\"" [])]) v6.val), (.expr v1.val v2.val (m.op "spec_call_array_proto_join_4" [v3.val, v4.val, v6.val]) v5.val)]
  | red_spec_call_array_proto_join_3_other (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "out") (v6 : B m "out") (v7 : B m "value") :
      (v7.val ≠ (m.op "undef" [])) →
      Family31 m (.expr v0.val v2.val (m.op "spec_call_array_proto_join_3" [v3.val, v4.val, v7.val]) v5.val) [(.expr v1.val v2.val (m.op "spec_to_string" [v7.val]) v6.val), (.expr v1.val v2.val (m.op "spec_call_array_proto_join_4" [v3.val, v4.val, v6.val]) v5.val)]
  | red_spec_call_array_proto_join_4 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "string") :
      (v4.val = (m.op "0" [])) →
      Family31 m (.expr v0.val v2.val (m.op "spec_call_array_proto_join_4" [v3.val, v4.val, (m.op "out_ter" [v1.val, v5.val])]) (m.op "out_ter" [v1.val, (m.op "\"\"" [])])) []
  | red_spec_call_array_proto_join_5 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "string") (v6 : B m "out") (v7 : B m "specret string") :
      (v4.val ≠ (m.op "0" [])) →
      Family31 m (.expr v0.val v2.val (m.op "spec_call_array_proto_join_4" [v3.val, v4.val, (m.op "out_ter" [v1.val, v5.val])]) v6.val) [(.spec v1.val v2.val (m.op "spec_call_array_proto_join_vtsfj" [v3.val, (m.op "%Z" [(m.op "0" [])])]) v7.val), (.expr v1.val v2.val (m.op "spec_call_array_proto_join_5" [v3.val, v4.val, v5.val, v7.val]) v6.val)]
  | red_spec_call_array_proto_join_6 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "string") (v6 : B m "string") (v7 : B m "out") :
      Family31 m (.expr v0.val v2.val (m.op "spec_call_array_proto_join_5" [v3.val, v4.val, v5.val, (m.op "ret" [v1.val, v6.val])]) v7.val) [(.expr v1.val v2.val (m.op "spec_call_array_proto_join_elements" [v3.val, (m.op "%Z" [(m.op "1" [])]), v4.val, v5.val, v6.val]) v7.val)]
  | red_spec_call_array_proto_join_elements_exit (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") (v4 : B m "int") (v5 : B m "string") (v6 : B m "string") :
      (¬ (m.holds (m.op "<" [v3.val, v4.val]))) →
      Family31 m (.expr v0.val v1.val (m.op "spec_call_array_proto_join_elements" [v2.val, v3.val, v4.val, v5.val, v6.val]) (m.op "out_ter" [v0.val, v6.val])) []
  | red_spec_call_array_proto_join_elements_continue (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") (v4 : B m "int") (v5 : B m "string") (v6 : B m "string") (v7 : B m "string") (v8 : B m "out") :
      (m.holds (m.op "<" [v3.val, v4.val])) →
      (v7.val = (m.op "++" [v6.val, v5.val])) →
      Family31 m (.expr v0.val v1.val (m.op "spec_call_array_proto_join_elements" [v2.val, v3.val, v4.val, v5.val, v6.val]) v8.val) [(.expr v0.val v1.val (m.op "spec_call_array_proto_join_elements_1" [v2.val, v3.val, v4.val, v5.val, v7.val]) v8.val)]
  | red_spec_call_array_proto_join_elements_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") (v4 : B m "int") (v5 : B m "string") (v6 : B m "string") (v7 : B m "specret string") (v8 : B m "out") :
      Family31 m (.expr v0.val v1.val (m.op "spec_call_array_proto_join_elements_1" [v2.val, v3.val, v4.val, v5.val, v6.val]) v8.val) [(.spec v0.val v1.val (m.op "spec_call_array_proto_join_vtsfj" [v2.val, v3.val]) v7.val), (.expr v0.val v1.val (m.op "spec_call_array_proto_join_elements_2" [v2.val, v3.val, v4.val, v5.val, v6.val, v7.val]) v8.val)]
  | red_spec_call_array_proto_join_elements_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "int") (v6 : B m "string") (v7 : B m "string") (v8 : B m "string") (v9 : B m "out") :
      Family31 m (.expr v0.val v2.val (m.op "spec_call_array_proto_join_elements_2" [v3.val, v4.val, v5.val, v6.val, v7.val, (m.op "ret" [v1.val, v8.val])]) v9.val) [(.expr v1.val v2.val (m.op "spec_call_array_proto_join_elements" [v3.val, (m.op "+" [v4.val, (m.op "1" [])]), v5.val, v6.val, (m.op "++" [v7.val, v8.val])]) v9.val)]
  | red_spec_call_array_proto_pop (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "out") (v5 : B m "list value") :
      Family31 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_array_proto_pop" []), v2.val, v5.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_to_object" [v2.val]) v4.val), (.expr v0.val v1.val (m.op "spec_call_array_proto_pop_1" [v4.val]) v3.val)]
  | red_spec_call_array_proto_pop_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "out") (v5 : B m "out") :
      Family31 m (.expr v0.val v2.val (m.op "spec_call_array_proto_pop_1" [(m.op "out_ter" [v1.val, v3.val])]) v4.val) [(.expr v1.val v2.val (m.op "spec_object_get" [v3.val, (m.op "\"length\"" [])]) v5.val), (.expr v1.val v2.val (m.op "spec_call_array_proto_pop_2" [v3.val, v5.val]) v4.val)]
  | red_spec_call_array_proto_pop_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "out") (v6 : B m "specret int") :
      Family31 m (.expr v0.val v2.val (m.op "spec_call_array_proto_pop_2" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) v5.val) [(.spec v1.val v2.val (m.op "spec_to_uint32" [v4.val]) v6.val), (.expr v1.val v2.val (m.op "spec_call_array_proto_pop_3" [v3.val, v6.val]) v5.val)]
  | red_spec_call_array_proto_pop_3_empty (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "out") :
      Family31 m (.expr v0.val v2.val (m.op "spec_call_array_proto_pop_3" [v3.val, (m.op "ret" [v1.val, (m.op "asType" [(m.op "0" []), (m.op "int" [])])])]) v4.val) [(.expr v1.val v2.val (m.op "spec_call_array_proto_pop_3_empty_1" [v3.val]) v4.val)]
  | red_spec_call_array_proto_pop_3_empty_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "out") (v4 : B m "out") :
      Family31 m (.expr v0.val v1.val (m.op "spec_call_array_proto_pop_3_empty_1" [v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_object_put" [v2.val, (m.op "\"length\"" []), (m.op "JsNumber.zero" []), (m.op "throw_true" [])]) v4.val), (.expr v0.val v1.val (m.op "spec_call_array_proto_pop_3_empty_2" [v4.val]) v3.val)]
  | red_spec_call_array_proto_pop_3_empty_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "res") :
      Family31 m (.expr v0.val v2.val (m.op "spec_call_array_proto_pop_3_empty_2" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, (m.op "undef" [])])) []
  | red_spec_call_array_proto_pop_3_nonempty (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "out") :
      (v4.val ≠ (m.op "0" [])) →
      Family31 m (.expr v0.val v2.val (m.op "spec_call_array_proto_pop_3" [v3.val, (m.op "ret" [v1.val, v4.val])]) v5.val) [(.expr v1.val v2.val (m.op "spec_call_array_proto_pop_3_nonempty_1" [v3.val, v4.val]) v5.val)]
  | red_spec_call_array_proto_pop_3_nonempty_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") (v4 : B m "out") (v5 : B m "out") :
      Family31 m (.expr v0.val v1.val (m.op "spec_call_array_proto_pop_3_nonempty_1" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_to_string" [(m.op "%Z" [(m.op "-" [v3.val, (m.op "1" [])])])]) v5.val), (.expr v0.val v1.val (m.op "spec_call_array_proto_pop_3_nonempty_2" [v2.val, v5.val]) v4.val)]
  | red_spec_call_array_proto_pop_3_nonempty_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "string") (v5 : B m "out") (v6 : B m "out") :
      Family31 m (.expr v0.val v2.val (m.op "spec_call_array_proto_pop_3_nonempty_2" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) v5.val) [(.expr v1.val v2.val (m.op "spec_object_get" [v3.val, v4.val]) v6.val), (.expr v1.val v2.val (m.op "spec_call_array_proto_pop_3_nonempty_3" [v3.val, v4.val, v6.val]) v5.val)]
inductive Family32 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_call_array_proto_pop_3_nonempty_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "string") (v5 : B m "value") (v6 : B m "out") (v7 : B m "out") :
      Family32 m (.expr v0.val v2.val (m.op "spec_call_array_proto_pop_3_nonempty_3" [v3.val, v4.val, (m.op "out_ter" [v1.val, v5.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_object_delete_1" [(m.op "builtin_delete_default" []), v3.val, v4.val, (m.op "throw_true" [])]) v7.val), (.expr v1.val v2.val (m.op "spec_call_array_proto_pop_3_nonempty_4" [v3.val, v4.val, v5.val, v7.val]) v6.val)]
  | red_spec_call_array_proto_pop_3_nonempty_4 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "value") (v6 : B m "out") (v7 : B m "out") (v8 : B m "res") :
      Family32 m (.expr v0.val v2.val (m.op "spec_call_array_proto_pop_3_nonempty_4" [v3.val, v4.val, v5.val, (m.op "out_ter" [v1.val, v8.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_object_put" [v3.val, (m.op "\"length\"" []), v4.val, (m.op "throw_true" [])]) v7.val), (.expr v1.val v2.val (m.op "spec_call_array_proto_pop_3_nonempty_5" [v5.val, v7.val]) v6.val)]
  | red_spec_call_array_proto_pop_3_nonempty_5 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "res") :
      Family32 m (.expr v0.val v2.val (m.op "spec_call_array_proto_pop_3_nonempty_5" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_spec_call_array_proto_push (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") (v4 : B m "out") (v5 : B m "out") :
      Family32 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_array_proto_push" []), v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_to_object" [v2.val]) v5.val), (.expr v0.val v1.val (m.op "spec_call_array_proto_push_1" [v5.val, v3.val]) v4.val)]
  | red_spec_call_array_proto_push_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "list value") (v5 : B m "out") (v6 : B m "out") :
      Family32 m (.expr v0.val v2.val (m.op "spec_call_array_proto_push_1" [(m.op "out_ter" [v1.val, v3.val]), v4.val]) v5.val) [(.expr v1.val v2.val (m.op "spec_object_get" [v3.val, (m.op "\"length\"" [])]) v6.val), (.expr v1.val v2.val (m.op "spec_call_array_proto_push_2" [v3.val, v4.val, v6.val]) v5.val)]
  | red_spec_call_array_proto_push_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "list value") (v5 : B m "value") (v6 : B m "specret int") (v7 : B m "out") :
      Family32 m (.expr v0.val v2.val (m.op "spec_call_array_proto_push_2" [v3.val, v4.val, (m.op "out_ter" [v1.val, v5.val])]) v7.val) [(.spec v1.val v2.val (m.op "spec_to_uint32" [v5.val]) v6.val), (.expr v1.val v2.val (m.op "spec_call_array_proto_push_3" [v3.val, v4.val, v6.val]) v7.val)]
  | red_spec_call_array_proto_push_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "list value") (v5 : B m "int") (v6 : B m "out") :
      Family32 m (.expr v0.val v2.val (m.op "spec_call_array_proto_push_3" [v3.val, v4.val, (m.op "ret" [v1.val, v5.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_call_array_proto_push_4" [v3.val, v4.val, v5.val]) v6.val)]
  | red_spec_call_array_proto_push_4_empty (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") (v4 : B m "out") :
      Family32 m (.expr v0.val v1.val (m.op "spec_call_array_proto_push_4" [v2.val, (m.op "nil" []), v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_call_array_proto_push_5" [v2.val, (m.op "JsNumber.of_int" [v3.val])]) v4.val)]
  | red_spec_call_array_proto_push_4_nonempty (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "list value") (v5 : B m "int") (v6 : B m "out") :
      Family32 m (.expr v0.val v1.val (m.op "spec_call_array_proto_push_4" [v2.val, (m.op "::" [v3.val, v4.val]), v5.val]) v6.val) [(.expr v0.val v1.val (m.op "spec_call_array_proto_push_4_nonempty_1" [v2.val, v4.val, v5.val, v3.val]) v6.val)]
  | red_spec_call_array_proto_push_4_nonempty_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "list value") (v5 : B m "int") (v6 : B m "out") (v7 : B m "out") :
      Family32 m (.expr v0.val v1.val (m.op "spec_call_array_proto_push_4_nonempty_1" [v2.val, v4.val, v5.val, v3.val]) v6.val) [(.expr v0.val v1.val (m.op "spec_to_string" [(m.op "JsNumber.of_int" [v5.val])]) v7.val), (.expr v0.val v1.val (m.op "spec_call_array_proto_push_4_nonempty_2" [v2.val, v4.val, v5.val, v3.val, v7.val]) v6.val)]
  | red_spec_call_array_proto_push_4_nonempty_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "string") (v5 : B m "value") (v6 : B m "list value") (v7 : B m "int") (v8 : B m "out") (v9 : B m "out") :
      Family32 m (.expr v0.val v2.val (m.op "spec_call_array_proto_push_4_nonempty_2" [v3.val, v6.val, v7.val, v5.val, (m.op "out_ter" [v1.val, v4.val])]) v8.val) [(.expr v1.val v2.val (m.op "spec_object_put" [v3.val, v4.val, v5.val, (m.op "throw_true" [])]) v9.val), (.expr v1.val v2.val (m.op "spec_call_array_proto_push_4_nonempty_3" [v3.val, v6.val, v7.val, v5.val, v9.val]) v8.val)]
  | red_spec_call_array_proto_push_4_nonempty_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "list value") (v6 : B m "int") (v7 : B m "out") (v8 : B m "res") :
      Family32 m (.expr v0.val v2.val (m.op "spec_call_array_proto_push_4_nonempty_3" [v3.val, v5.val, v6.val, v4.val, (m.op "out_ter" [v1.val, v8.val])]) v7.val) [(.expr v1.val v2.val (m.op "spec_call_array_proto_push_4" [v3.val, v5.val, (m.op "+" [v6.val, (m.op "1" [])])]) v7.val)]
  | red_spec_call_array_proto_push_5 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "out") (v5 : B m "out") :
      Family32 m (.expr v0.val v1.val (m.op "spec_call_array_proto_push_5" [v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_object_put" [v2.val, (m.op "\"length\"" []), v3.val, (m.op "throw_true" [])]) v5.val), (.expr v0.val v1.val (m.op "spec_call_array_proto_push_6" [v3.val, v5.val]) v4.val)]
  | red_spec_call_array_proto_push_6 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "res") :
      Family32 m (.expr v0.val v2.val (m.op "spec_call_array_proto_push_6" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_spec_call_string_non_empty (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "list value") (v3 : B m "out") (v4 : B m "out") (v5 : B m "value") (v6 : B m "value") :
      (m.holds (m.op "arguments_from" [v2.val, (m.op "::" [v5.val, (m.op "nil" [])])])) →
      Family32 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_string" []), v6.val, v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_to_string" [v5.val]) v4.val), (.expr v0.val v1.val (m.op "spec_call_string_non_empty" [v4.val]) v3.val)]
  | red_spec_call_string_non_empty_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "string") :
      Family32 m (.expr v0.val v2.val (m.op "spec_call_string_non_empty" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, v3.val])) []
  | red_spec_call_string_empty (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") :
      Family32 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_string" []), v2.val, (m.op "nil" [])]) (m.op "out_ter" [v0.val, (m.op "\"\"" [])])) []
  | red_spec_construct_string_non_empty (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") (v4 : B m "out") :
      (v3.val ≠ (m.op "nil" [])) →
      (m.holds (m.op "arguments_from" [v3.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family32 m (.expr v0.val v1.val (m.op "spec_construct_prealloc" [(m.op "prealloc_string" []), v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_construct_string_1" [v2.val]) v4.val)]
  | red_spec_construct_string_empty (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "out") :
      Family32 m (.expr v0.val v1.val (m.op "spec_construct_prealloc" [(m.op "prealloc_string" []), (m.op "nil" [])]) v2.val) [(.expr v0.val v1.val (m.op "spec_construct_string_2" [(m.op "out_ter" [v0.val, (m.op "\"\"" [])])]) v2.val)]
  | red_spec_construct_string_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "out") :
      Family32 m (.expr v0.val v1.val (m.op "spec_construct_string_1" [v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_to_string" [v2.val]) v3.val), (.expr v0.val v1.val (m.op "spec_construct_string_2" [v3.val]) v4.val)]
  | red_spec_construct_string_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "state") (v3 : B m "state") (v4 : B m "execution_ctx") (v5 : B m "object_loc") (v6 : B m "string") (v7 : B m "object") :
      ((m.op "object_proto_" [v7.val]) = (m.op "prealloc_string_proto" [])) →
      ((m.op "object_class_" [v7.val]) = (m.op "\"String\"" [])) →
      ((m.op "object_extensible_" [v7.val]) = (m.op "true" [])) →
      ((m.op "object_prim_value_" [v7.val]) = (m.op "Some" [(m.op "asType" [v6.val, (m.op "value" [])])])) →
      ((m.op "object_get_own_prop_" [v7.val]) = (m.op "builtin_get_own_prop_string" [])) →
      ((m.op "," [v5.val, v2.val]) = (m.op "object_alloc" [v1.val, v7.val])) →
      (m.holds (m.op "object_set_property" [v2.val, v5.val, (m.op "\"length\"" []), (m.op "attributes_data_intro_constant" [(m.op "JsNumber.of_int" [(m.op "String.length" [v6.val])])]), v3.val])) →
      Family32 m (.expr v0.val v4.val (m.op "spec_construct_string_2" [(m.op "out_ter" [v1.val, v6.val])]) (m.op "out_ter" [v3.val, v5.val])) []
  | red_spec_call_string_proto_to_string (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") (v4 : B m "out") :
      Family32 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_string_proto_to_string" []), v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_string_proto_value_of" []), v2.val, v3.val]) v4.val)]
  | red_spec_call_string_proto_value_of_prim_string (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") :
      ((m.op "type_of" [v2.val]) = (m.op "type_string" [])) →
      Family32 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_string_proto_value_of" []), v2.val, v3.val]) (m.op "out_ter" [v0.val, v2.val])) []
  | red_spec_call_string_proto_value_of_obj_string (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "list value") :
      (m.holds (m.op "object_class" [v0.val, v2.val, (m.op "\"String\"" [])])) →
      (m.holds (m.op "object_prim_value" [v0.val, v2.val, v3.val])) →
      Family32 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_string_proto_value_of" []), (m.op "value_object" [v2.val]), v4.val]) (m.op "out_ter" [v0.val, v3.val])) []
inductive Family33 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_call_string_proto_value_of_obj_other (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list value") (v4 : B m "out") :
      (¬ (m.holds (m.op "object_class" [v0.val, v2.val, (m.op "\"String\"" [])]))) →
      Family33 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_string_proto_value_of" []), (m.op "value_object" [v2.val]), v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v4.val)]
  | red_spec_call_string_proto_value_of_bad_type (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") (v4 : B m "out") :
      ((m.op "type_of" [v2.val]) ≠ (m.op "type_string" [])) →
      ((m.op "type_of" [v2.val]) ≠ (m.op "type_object" [])) →
      Family33 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_string_proto_value_of" []), v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v4.val)]
  | red_spec_call_bool (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "value") (v5 : B m "list value") :
      (m.holds (m.op "arguments_from" [v5.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family33 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_bool" []), v4.val, v5.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_to_boolean" [v2.val]) v3.val)]
  | red_spec_construct_bool (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "out") (v5 : B m "list value") :
      (m.holds (m.op "arguments_from" [v5.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family33 m (.expr v0.val v1.val (m.op "spec_construct_prealloc" [(m.op "prealloc_bool" []), v5.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_to_boolean" [v2.val]) v4.val), (.expr v0.val v1.val (m.op "spec_construct_bool_1" [v4.val]) v3.val)]
  | red_spec_construct_bool_1 (v0 : B m "object") (v1 : B m "object_loc") (v2 : B m "bool") (v3 : B m "state") (v4 : B m "state") (v5 : B m "state") (v6 : B m "execution_ctx") :
      ((m.op "," [v1.val, v3.val]) = (m.op "object_alloc" [v4.val, (m.op "object_with_primitive_value" [(m.op "object_new" [(m.op "prealloc_bool_proto" []), (m.op "\"Boolean\"" [])]), v2.val])])) →
      Family33 m (.expr v5.val v6.val (m.op "spec_construct_bool_1" [(m.op "out_ter" [v4.val, v2.val])]) (m.op "out_ter" [v3.val, v1.val])) []
  | red_spec_call_bool_proto_to_string_bool (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") (v4 : B m "string") (v5 : B m "out") (v6 : B m "bool") :
      (m.holds (m.op "value_viewable_as" [(m.op "\"Boolean\"" []), v0.val, v2.val, v6.val])) →
      (v4.val = (m.op "convert_bool_to_string" [v6.val])) →
      Family33 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_bool_proto_to_string" []), v2.val, v3.val]) v5.val) []
  | red_spec_call_bool_proto_to_string_not_bool (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") (v4 : B m "out") :
      (∀ (local0 : B m "bool"), (¬ (m.holds (m.op "value_viewable_as" [(m.op "\"Boolean\"" []), v0.val, v2.val, local0.val])))) →
      Family33 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_bool_proto_to_string" []), v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v4.val)]
  | red_spec_call_bool_proto_value_of_bool (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") (v4 : B m "bool") :
      (m.holds (m.op "value_viewable_as" [(m.op "\"Boolean\"" []), v0.val, v2.val, v4.val])) →
      Family33 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_bool_proto_value_of" []), v2.val, v3.val]) (m.op "out_ter" [v0.val, v4.val])) []
  | red_spec_call_bool_proto_value_of_not_bool (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") (v4 : B m "out") :
      (∀ (local0 : B m "bool"), (¬ (m.holds (m.op "value_viewable_as" [(m.op "\"Boolean\"" []), v0.val, v2.val, local0.val])))) →
      Family33 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_bool_proto_value_of" []), v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v4.val)]
  | red_spec_call_number_nil (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") :
      Family33 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_number" []), v2.val, (m.op "nil" [])]) (m.op "out_ter" [v0.val, (m.op "JsNumber.zero" [])])) []
  | red_spec_call_number_not_nil (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "value") (v5 : B m "list value") :
      (v5.val ≠ (m.op "nil" [])) →
      (m.holds (m.op "arguments_from" [v5.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family33 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_number" []), v4.val, v5.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_to_number" [v2.val]) v3.val)]
  | red_spec_construct_number_nil (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "out") :
      Family33 m (.expr v0.val v1.val (m.op "spec_construct_prealloc" [(m.op "prealloc_number" []), (m.op "nil" [])]) v2.val) [(.expr v0.val v1.val (m.op "spec_construct_number_1" [(m.op "out_ter" [v0.val, (m.op "JsNumber.zero" [])])]) v2.val)]
  | red_spec_construct_number_not_nil (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "out") (v5 : B m "list value") :
      (v5.val ≠ (m.op "nil" [])) →
      (m.holds (m.op "arguments_from" [v5.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family33 m (.expr v0.val v1.val (m.op "spec_construct_prealloc" [(m.op "prealloc_number" []), v5.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_to_number" [v2.val]) v4.val), (.expr v0.val v1.val (m.op "spec_construct_number_1" [v4.val]) v3.val)]
  | red_spec_construct_number_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "state") (v4 : B m "object") (v5 : B m "object_loc") (v6 : B m "number") :
      ((m.op "," [v5.val, v3.val]) = (m.op "object_alloc" [v1.val, (m.op "object_with_primitive_value" [(m.op "object_new" [(m.op "prealloc_number_proto" []), (m.op "\"Number\"" [])]), v6.val])])) →
      Family33 m (.expr v0.val v2.val (m.op "spec_construct_number_1" [(m.op "out_ter" [v1.val, v6.val])]) (m.op "out_ter" [v3.val, v5.val])) []
  | red_spec_call_number_proto_value_of_number (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") (v4 : B m "number") :
      (m.holds (m.op "value_viewable_as" [(m.op "\"Number\"" []), v0.val, v2.val, v4.val])) →
      Family33 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_number_proto_value_of" []), v2.val, v3.val]) (m.op "out_ter" [v0.val, v4.val])) []
  | red_spec_call_number_proto_value_of_not_number (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "list value") (v4 : B m "out") :
      (∀ (local0 : B m "number"), (¬ (m.holds (m.op "value_viewable_as" [(m.op "\"Number\"" []), v0.val, v2.val, local0.val])))) →
      Family33 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_number_proto_value_of" []), v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v4.val)]
  | red_spec_error (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "native_error") (v3 : B m "out") (v4 : B m "out") :
      Family33 m (.expr v0.val v1.val (m.op "spec_error" [v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_build_error" [(m.op "prealloc_native_error_proto" [v2.val]), (m.op "undef" [])]) v3.val), (.expr v0.val v1.val (m.op "spec_error_1" [v3.val]) v4.val)]
  | red_spec_error_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") :
      Family33 m (.expr v0.val v2.val (m.op "spec_error_1" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "out_ter" [v1.val, (m.op "res_throw" [v3.val])])) []
  | red_spec_error_or_cst_true (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "native_error") (v3 : B m "value") (v4 : B m "out") :
      Family33 m (.expr v0.val v1.val (m.op "spec_error_or_cst" [(m.op "true" []), v2.val, v3.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_error" [v2.val]) v4.val)]
  | red_spec_error_or_cst_false (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "native_error") (v3 : B m "value") :
      Family33 m (.expr v0.val v1.val (m.op "spec_error_or_cst" [(m.op "false" []), v2.val, v3.val]) (m.op "out_ter" [v0.val, v3.val])) []
  | red_spec_error_or_void_true (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "native_error") (v3 : B m "out") :
      Family33 m (.expr v0.val v1.val (m.op "spec_error_or_void" [(m.op "true" []), v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_error" [v2.val]) v3.val)]
  | red_spec_error_or_void_false (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "native_error") :
      Family33 m (.expr v0.val v1.val (m.op "spec_error_or_void" [(m.op "false" []), v2.val]) (m.op "out_void" [v0.val])) []
  | red_spec_build_error (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object") (v3 : B m "value") (v4 : B m "value") (v5 : B m "object_loc") (v6 : B m "state") (v7 : B m "out") :
      (v2.val = (m.op "object_new" [v3.val, (m.op "\"Error\"" [])])) →
      ((m.op "," [v5.val, v6.val]) = (m.op "object_alloc" [v0.val, v2.val])) →
      Family33 m (.expr v0.val v1.val (m.op "spec_build_error" [v3.val, v4.val]) v7.val) [(.expr v6.val v1.val (m.op "spec_build_error_1" [v5.val, v4.val]) v7.val)]
  | red_spec_build_error_1_no_msg (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") :
      (v3.val = (m.op "undef" [])) →
      Family33 m (.expr v0.val v1.val (m.op "spec_build_error_1" [v2.val, v3.val]) (m.op "out_ter" [v0.val, v2.val])) []
inductive Family34 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_build_error_1_msg (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "value") (v4 : B m "out") (v5 : B m "out") :
      (v3.val ≠ (m.op "undef" [])) →
      Family34 m (.expr v0.val v1.val (m.op "spec_build_error_1" [v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_to_string" [v3.val]) v4.val), (.expr v0.val v1.val (m.op "spec_build_error_2" [v2.val, v4.val]) v5.val)]
  | red_spec_build_error_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "object_loc") (v5 : B m "string") :
      (m.holds (m.op "object_set_property" [v1.val, v4.val, (m.op "\"message\"" []), (m.op "attributes_data_intro" [v5.val, (m.op "true" []), (m.op "false" []), (m.op "true" [])]), v2.val])) →
      Family34 m (.expr v0.val v3.val (m.op "spec_build_error_2" [v4.val, (m.op "out_ter" [v1.val, v5.val])]) (m.op "out_ter" [v2.val, v4.val])) []
  | red_spec_call_error (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "value") (v5 : B m "list value") :
      (m.holds (m.op "arguments_from" [v5.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family34 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_error" []), v4.val, v5.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_build_error" [(m.op "prealloc_error_proto" []), v2.val]) v3.val)]
  | red_spec_construct_error (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "list value") :
      (m.holds (m.op "arguments_from" [v4.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family34 m (.expr v0.val v1.val (m.op "spec_construct_prealloc" [(m.op "prealloc_error" []), v4.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_build_error" [(m.op "prealloc_error_proto" []), v2.val]) v3.val)]
  | red_spec_call_error_proto_to_string (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "list value") (v3 : B m "value") (v4 : B m "out") :
      Family34 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_error_proto_to_string" []), v3.val, v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_call_error_proto_to_string_1" [v3.val]) v4.val)]
  | red_spec_call_error_proto_to_string_1_not_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") :
      ((m.op "type_of" [v2.val]) ≠ (m.op "type_object" [])) →
      Family34 m (.expr v0.val v1.val (m.op "spec_call_error_proto_to_string_1" [v2.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_error" [(m.op "native_error_type" [])]) v3.val)]
  | red_spec_call_error_proto_to_string_1_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "out") (v4 : B m "out") :
      Family34 m (.expr v0.val v1.val (m.op "spec_call_error_proto_to_string_1" [v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_object_get" [v2.val, (m.op "\"name\"" [])]) v3.val), (.expr v0.val v1.val (m.op "spec_call_error_proto_to_string_2" [v2.val, v3.val]) v4.val)]
  | red_spec_call_error_proto_to_string_2_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "out") :
      Family34 m (.expr v0.val v2.val (m.op "spec_call_error_proto_to_string_2" [v3.val, (m.op "out_ter" [v1.val, (m.op "undef" [])])]) v4.val) [(.expr v1.val v2.val (m.op "spec_call_error_proto_to_string_3" [v3.val, (m.op "out_ter" [v1.val, (m.op "\"Error\"" [])])]) v4.val)]
  | red_spec_call_error_proto_to_string_2_not_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "out") (v6 : B m "out") :
      (v4.val ≠ (m.op "undef" [])) →
      Family34 m (.expr v0.val v2.val (m.op "spec_call_error_proto_to_string_2" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_to_string" [v4.val]) v5.val), (.expr v1.val v2.val (m.op "spec_call_error_proto_to_string_3" [v3.val, v5.val]) v6.val)]
  | red_spec_call_error_proto_to_string_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "string") (v5 : B m "out") (v6 : B m "out") :
      Family34 m (.expr v0.val v2.val (m.op "spec_call_error_proto_to_string_3" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_object_get" [v3.val, (m.op "\"message\"" [])]) v5.val), (.expr v1.val v2.val (m.op "spec_call_error_proto_to_string_4" [v3.val, v4.val, v5.val]) v6.val)]
  | red_spec_call_error_proto_to_string_4_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "string") (v5 : B m "out") :
      Family34 m (.expr v0.val v2.val (m.op "spec_call_error_proto_to_string_4" [v3.val, v4.val, (m.op "out_ter" [v1.val, (m.op "undef" [])])]) v5.val) [(.expr v1.val v2.val (m.op "spec_call_error_proto_to_string_5" [v3.val, v4.val, (m.op "out_ter" [v1.val, (m.op "\"\"" [])])]) v5.val)]
  | red_spec_call_error_proto_to_string_4_not_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "string") (v5 : B m "value") (v6 : B m "out") (v7 : B m "out") :
      (v5.val ≠ (m.op "undef" [])) →
      Family34 m (.expr v0.val v2.val (m.op "spec_call_error_proto_to_string_4" [v3.val, v4.val, (m.op "out_ter" [v1.val, v5.val])]) v7.val) [(.expr v1.val v2.val (m.op "spec_to_string" [v5.val]) v6.val), (.expr v1.val v2.val (m.op "spec_call_error_proto_to_string_5" [v3.val, v4.val, v6.val]) v7.val)]
  | red_spec_call_error_proto_to_string_5_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "string") (v5 : B m "out") :
      Family34 m (.expr v0.val v2.val (m.op "spec_call_error_proto_to_string_5" [v3.val, v4.val, (m.op "out_ter" [v1.val, (m.op "undef" [])])]) v5.val) [(.expr v1.val v2.val (m.op "spec_call_error_proto_to_string_6" [v3.val, v4.val, (m.op "out_ter" [v1.val, (m.op "\"\"" [])])]) v5.val)]
  | red_spec_call_error_proto_to_string_5_not_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "string") (v5 : B m "value") (v6 : B m "out") (v7 : B m "out") :
      (v5.val ≠ (m.op "undef" [])) →
      Family34 m (.expr v0.val v2.val (m.op "spec_call_error_proto_to_string_5" [v3.val, v4.val, (m.op "out_ter" [v1.val, v5.val])]) v7.val) [(.expr v1.val v2.val (m.op "spec_to_string" [v5.val]) v6.val), (.expr v1.val v2.val (m.op "spec_call_error_proto_to_string_6" [v3.val, v4.val, v6.val]) v7.val)]
  | red_spec_call_error_proto_to_string_6 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "string") (v5 : B m "string") (v6 : B m "string") :
      (v6.val = (choose (v4.val = (m.op "\"\"" [])) v5.val (choose (v5.val = (m.op "\"\"" [])) v4.val (m.op "string_concat" [(m.op "string_concat" [v4.val, (m.op "\": \"" [])]), v5.val])))) →
      Family34 m (.expr v0.val v2.val (m.op "spec_call_error_proto_to_string_6" [v3.val, v4.val, (m.op "out_ter" [v1.val, v5.val])]) (m.op "out_ter" [v1.val, v6.val])) []
  | red_spec_call_native_error (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "native_error") (v5 : B m "value") (v6 : B m "list value") :
      (m.holds (m.op "arguments_from" [v6.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family34 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [(m.op "prealloc_native_error" [v4.val]), v5.val, v6.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_build_error" [(m.op "prealloc_native_error_proto" [v4.val]), v2.val]) v3.val)]
  | red_spec_construct_native_error (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "native_error") (v5 : B m "list value") :
      (m.holds (m.op "arguments_from" [v5.val, (m.op "::" [v2.val, (m.op "nil" [])])])) →
      Family34 m (.expr v0.val v1.val (m.op "spec_construct_prealloc" [(m.op "prealloc_native_error" [v4.val]), v5.val]) v3.val) [(.expr v0.val v1.val (m.op "spec_build_error" [(m.op "prealloc_native_error_proto" [v4.val]), v2.val]) v3.val)]
  | red_spec_construct_implementation (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "prealloc") (v3 : B m "list value") (v4 : B m "out") :
      (m.holds (m.op "implementation_prealloc" [v2.val])) →
      Family34 m (.expr v0.val v1.val (m.op "spec_construct_prealloc" [v2.val, v3.val]) v4.val) []
  | red_spec_call_implementation (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "prealloc") (v3 : B m "value") (v4 : B m "list value") (v5 : B m "out") :
      (m.holds (m.op "implementation_prealloc" [v2.val])) →
      Family34 m (.expr v0.val v1.val (m.op "spec_call_prealloc" [v2.val, v3.val, v4.val]) v5.val) []
  | red_spec_abort (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "ext_spec") (v3 : B m "Type") (v4 : B m "out") :
      ((m.op "out_of_ext_spec" [v2.val]) = (m.op "Some" [v4.val])) →
      (m.holds (m.op "abort" [v4.val])) →
      (¬ (m.holds (m.op "abort_intercepted_spec" [v2.val]))) →
      Family34 m (.spec v0.val v1.val v2.val (m.op "@specret_out" [v3.val, v4.val])) []
  | red_spec_to_int32 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "specret int") :
      Family34 m (.spec v0.val v1.val (m.op "spec_to_int32" [v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_to_number" [v2.val]) v3.val), (.spec v0.val v1.val (m.op "spec_to_int32_1" [v3.val]) v4.val)]
  | red_spec_to_int32_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "number") :
      Family34 m (.spec v0.val v2.val (m.op "spec_to_int32_1" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "ret" [v1.val, (m.op "JsNumber.to_int32" [v3.val])])) []
  | red_spec_to_uint32 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "out") (v4 : B m "specret int") :
      Family34 m (.spec v0.val v1.val (m.op "spec_to_uint32" [v2.val]) v4.val) [(.expr v0.val v1.val (m.op "spec_to_number" [v2.val]) v3.val), (.spec v0.val v1.val (m.op "spec_to_uint32_1" [v3.val]) v4.val)]
  | red_spec_to_uint32_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "number") :
      Family34 m (.spec v0.val v2.val (m.op "spec_to_uint32_1" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "ret" [v1.val, (m.op "JsNumber.to_uint32" [v3.val])])) []
inductive Family35 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_convert_twice (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "ext_expr") (v3 : B m "ext_expr") (v4 : B m "out") (v5 : B m "specret (value * value)") :
      Family35 m (.spec v0.val v1.val (m.op "spec_convert_twice" [v2.val, v3.val]) v5.val) [(.expr v0.val v1.val v2.val v4.val), (.spec v0.val v1.val (m.op "spec_convert_twice_1" [v4.val, v3.val]) v5.val)]
  | red_spec_convert_twice_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "ext_expr") (v5 : B m "out") (v6 : B m "specret (value * value)") :
      Family35 m (.spec v0.val v2.val (m.op "spec_convert_twice_1" [(m.op "out_ter" [v1.val, v3.val]), v4.val]) v6.val) [(.expr v1.val v2.val v4.val v5.val), (.spec v1.val v2.val (m.op "spec_convert_twice_2" [v3.val, v5.val]) v6.val)]
  | red_spec_convert_twice_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "value") :
      Family35 m (.spec v0.val v2.val (m.op "spec_convert_twice_2" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) (m.op "ret" [v1.val, (m.op "," [v3.val, v4.val])])) []
  | red_spec_expr_get_value_conv (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "expr") (v3 : B m "(value -> ext_expr)") (v4 : B m "specret value") (v5 : B m "specret value") :
      Family35 m (.spec v0.val v1.val (m.op "spec_expr_get_value_conv" [v3.val, v2.val]) v4.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value" [v2.val]) v5.val), (.spec v0.val v1.val (m.op "spec_expr_get_value_conv_1" [v3.val, v5.val]) v4.val)]
  | red_spec_expr_get_value_conv_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "(value -> ext_expr)") (v4 : B m "value") (v5 : B m "out") (v6 : B m "specret value") :
      Family35 m (.spec v0.val v2.val (m.op "spec_expr_get_value_conv_1" [v3.val, (m.op "ret" [v1.val, v4.val])]) v6.val) [(.expr v1.val v2.val (m.op "apply" [v3.val, v4.val]) v5.val), (.spec v0.val v2.val (m.op "spec_expr_get_value_conv_2" [v5.val]) v6.val)]
  | red_spec_expr_get_value_conv_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") :
      Family35 m (.spec v0.val v2.val (m.op "spec_expr_get_value_conv_2" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "vret" [v1.val, v3.val])) []
  | red_spec_list_expr (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "list expr") (v3 : B m "specret (list value)") :
      Family35 m (.spec v0.val v1.val (m.op "spec_list_expr" [v2.val]) v3.val) [(.spec v0.val v1.val (m.op "spec_list_expr_1" [(m.op "nil" []), v2.val]) v3.val)]
  | red_spec_list_expr_1_nil (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "list value") :
      Family35 m (.spec v0.val v1.val (m.op "spec_list_expr_1" [v2.val, (m.op "nil" [])]) (m.op "ret" [v0.val, v2.val])) []
  | red_spec_list_expr_1_cons (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "list value") (v3 : B m "list expr") (v4 : B m "expr") (v5 : B m "specret value") (v6 : B m "specret (list value)") :
      Family35 m (.spec v0.val v1.val (m.op "spec_list_expr_1" [v2.val, (m.op "::" [v4.val, v3.val])]) v6.val) [(.spec v0.val v1.val (m.op "spec_expr_get_value" [v4.val]) v5.val), (.spec v0.val v1.val (m.op "spec_list_expr_2" [v2.val, v5.val, v3.val]) v6.val)]
  | red_spec_list_expr_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "list value") (v5 : B m "list expr") (v6 : B m "specret (list value)") :
      Family35 m (.spec v0.val v2.val (m.op "spec_list_expr_2" [v4.val, (m.op "ret" [v1.val, v3.val]), v5.val]) v6.val) [(.spec v1.val v2.val (m.op "spec_list_expr_1" [(m.op "&" [v4.val, v3.val]), v5.val]) v6.val)]
  | red_spec_to_descriptor_not_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") (v3 : B m "specret descriptor") :
      ((m.op "type_of" [v2.val]) ≠ (m.op "type_object" [])) →
      Family35 m (.spec v0.val v1.val (m.op "spec_to_descriptor" [v2.val]) v3.val) [(.spec v0.val v1.val (m.op "spec_error_spec" [(m.op "native_error_type" [])]) v3.val)]
  | red_spec_to_descriptor_object (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "descriptor") (v4 : B m "specret descriptor") :
      (v3.val = (m.op "descriptor_intro_empty" [])) →
      Family35 m (.spec v0.val v1.val (m.op "spec_to_descriptor" [v2.val]) v4.val) [(.spec v0.val v1.val (m.op "spec_to_descriptor_1a" [v2.val, v3.val]) v4.val)]
  | red_spec_to_descriptor_1a (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "out") (v3 : B m "object_loc") (v4 : B m "descriptor") (v5 : B m "specret descriptor") :
      Family35 m (.spec v0.val v1.val (m.op "spec_to_descriptor_1a" [v3.val, v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_object_has_prop" [v3.val, (m.op "\"enumerable\"" [])]) v2.val), (.spec v0.val v1.val (m.op "spec_to_descriptor_1b" [v2.val, v3.val, v4.val]) v5.val)]
  | red_spec_to_descriptor_1b_false (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "descriptor") (v5 : B m "specret descriptor") :
      Family35 m (.spec v0.val v2.val (m.op "spec_to_descriptor_1b" [(m.op "out_ter" [v1.val, (m.op "false" [])]), v3.val, v4.val]) v5.val) [(.spec v1.val v2.val (m.op "spec_to_descriptor_2a" [v3.val, v4.val]) v5.val)]
  | red_spec_to_descriptor_1b_true (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "out") (v4 : B m "object_loc") (v5 : B m "descriptor") (v6 : B m "specret descriptor") :
      Family35 m (.spec v0.val v2.val (m.op "spec_to_descriptor_1b" [(m.op "out_ter" [v1.val, (m.op "true" [])]), v4.val, v5.val]) v6.val) [(.expr v1.val v2.val (m.op "spec_object_get" [v4.val, (m.op "\"enumerable\"" [])]) v3.val), (.spec v1.val v2.val (m.op "spec_to_descriptor_1c" [v3.val, v4.val, v5.val]) v6.val)]
  | red_spec_to_descriptor_1c (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "bool") (v6 : B m "descriptor") (v7 : B m "descriptor") (v8 : B m "specret descriptor") :
      (v5.val = (m.op "convert_value_to_boolean" [v4.val])) →
      (v7.val = (m.op "descriptor_with_enumerable" [v6.val, (m.op "Some" [v5.val])])) →
      Family35 m (.spec v0.val v2.val (m.op "spec_to_descriptor_1c" [(m.op "out_ter" [v1.val, v4.val]), v3.val, v6.val]) v8.val) [(.spec v1.val v2.val (m.op "spec_to_descriptor_2a" [v3.val, v7.val]) v8.val)]
  | red_spec_to_descriptor_2a (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "out") (v3 : B m "object_loc") (v4 : B m "descriptor") (v5 : B m "specret descriptor") :
      Family35 m (.spec v0.val v1.val (m.op "spec_to_descriptor_2a" [v3.val, v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_object_has_prop" [v3.val, (m.op "\"configurable\"" [])]) v2.val), (.spec v0.val v1.val (m.op "spec_to_descriptor_2b" [v2.val, v3.val, v4.val]) v5.val)]
  | red_spec_to_descriptor_2b_false (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "descriptor") (v5 : B m "specret descriptor") :
      Family35 m (.spec v0.val v2.val (m.op "spec_to_descriptor_2b" [(m.op "out_ter" [v1.val, (m.op "false" [])]), v3.val, v4.val]) v5.val) [(.spec v1.val v2.val (m.op "spec_to_descriptor_3a" [v3.val, v4.val]) v5.val)]
  | red_spec_to_descriptor_2b_true (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "out") (v4 : B m "object_loc") (v5 : B m "descriptor") (v6 : B m "specret descriptor") :
      Family35 m (.spec v0.val v2.val (m.op "spec_to_descriptor_2b" [(m.op "out_ter" [v1.val, (m.op "true" [])]), v4.val, v5.val]) v6.val) [(.expr v1.val v2.val (m.op "spec_object_get" [v4.val, (m.op "\"configurable\"" [])]) v3.val), (.spec v1.val v2.val (m.op "spec_to_descriptor_2c" [v3.val, v4.val, v5.val]) v6.val)]
  | red_spec_to_descriptor_2c (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "bool") (v6 : B m "descriptor") (v7 : B m "descriptor") (v8 : B m "specret descriptor") :
      (v5.val = (m.op "convert_value_to_boolean" [v4.val])) →
      (v7.val = (m.op "descriptor_with_configurable" [v6.val, (m.op "Some" [v5.val])])) →
      Family35 m (.spec v0.val v2.val (m.op "spec_to_descriptor_2c" [(m.op "out_ter" [v1.val, v4.val]), v3.val, v6.val]) v8.val) [(.spec v1.val v2.val (m.op "spec_to_descriptor_3a" [v3.val, v7.val]) v8.val)]
  | red_spec_to_descriptor_3a (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "out") (v3 : B m "object_loc") (v4 : B m "descriptor") (v5 : B m "specret descriptor") :
      Family35 m (.spec v0.val v1.val (m.op "spec_to_descriptor_3a" [v3.val, v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_object_has_prop" [v3.val, (m.op "\"value\"" [])]) v2.val), (.spec v0.val v1.val (m.op "spec_to_descriptor_3b" [v2.val, v3.val, v4.val]) v5.val)]
  | red_spec_to_descriptor_3b_false (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "descriptor") (v5 : B m "specret descriptor") :
      Family35 m (.spec v0.val v2.val (m.op "spec_to_descriptor_3b" [(m.op "out_ter" [v1.val, (m.op "false" [])]), v3.val, v4.val]) v5.val) [(.spec v1.val v2.val (m.op "spec_to_descriptor_4a" [v3.val, v4.val]) v5.val)]
  | red_spec_to_descriptor_3b_true (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "out") (v4 : B m "object_loc") (v5 : B m "descriptor") (v6 : B m "specret descriptor") :
      Family35 m (.spec v0.val v2.val (m.op "spec_to_descriptor_3b" [(m.op "out_ter" [v1.val, (m.op "true" [])]), v4.val, v5.val]) v6.val) [(.expr v1.val v2.val (m.op "spec_object_get" [v4.val, (m.op "\"value\"" [])]) v3.val), (.spec v1.val v2.val (m.op "spec_to_descriptor_3c" [v3.val, v4.val, v5.val]) v6.val)]
  | red_spec_to_descriptor_3c (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "descriptor") (v6 : B m "descriptor") (v7 : B m "specret descriptor") :
      (v6.val = (m.op "descriptor_with_value" [v5.val, (m.op "Some" [v4.val])])) →
      Family35 m (.spec v0.val v2.val (m.op "spec_to_descriptor_3c" [(m.op "out_ter" [v1.val, v4.val]), v3.val, v5.val]) v7.val) [(.spec v1.val v2.val (m.op "spec_to_descriptor_4a" [v3.val, v6.val]) v7.val)]
inductive Family36 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_to_descriptor_4a (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "out") (v3 : B m "object_loc") (v4 : B m "descriptor") (v5 : B m "specret descriptor") :
      Family36 m (.spec v0.val v1.val (m.op "spec_to_descriptor_4a" [v3.val, v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_object_has_prop" [v3.val, (m.op "\"writable\"" [])]) v2.val), (.spec v0.val v1.val (m.op "spec_to_descriptor_4b" [v2.val, v3.val, v4.val]) v5.val)]
  | red_spec_to_descriptor_4b_false (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "descriptor") (v5 : B m "specret descriptor") :
      Family36 m (.spec v0.val v2.val (m.op "spec_to_descriptor_4b" [(m.op "out_ter" [v1.val, (m.op "false" [])]), v3.val, v4.val]) v5.val) [(.spec v1.val v2.val (m.op "spec_to_descriptor_5a" [v3.val, v4.val]) v5.val)]
  | red_spec_to_descriptor_4b_true (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "out") (v4 : B m "object_loc") (v5 : B m "descriptor") (v6 : B m "specret descriptor") :
      Family36 m (.spec v0.val v2.val (m.op "spec_to_descriptor_4b" [(m.op "out_ter" [v1.val, (m.op "true" [])]), v4.val, v5.val]) v6.val) [(.expr v1.val v2.val (m.op "spec_object_get" [v4.val, (m.op "\"writable\"" [])]) v3.val), (.spec v1.val v2.val (m.op "spec_to_descriptor_4c" [v3.val, v4.val, v5.val]) v6.val)]
  | red_spec_to_descriptor_4c (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "bool") (v6 : B m "descriptor") (v7 : B m "descriptor") (v8 : B m "specret descriptor") :
      (v5.val = (m.op "convert_value_to_boolean" [v4.val])) →
      (v7.val = (m.op "descriptor_with_writable" [v6.val, (m.op "Some" [v5.val])])) →
      Family36 m (.spec v0.val v2.val (m.op "spec_to_descriptor_4c" [(m.op "out_ter" [v1.val, v4.val]), v3.val, v6.val]) v8.val) [(.spec v1.val v2.val (m.op "spec_to_descriptor_5a" [v3.val, v7.val]) v8.val)]
  | red_spec_to_descriptor_5a (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "out") (v3 : B m "object_loc") (v4 : B m "descriptor") (v5 : B m "specret descriptor") :
      Family36 m (.spec v0.val v1.val (m.op "spec_to_descriptor_5a" [v3.val, v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_object_has_prop" [v3.val, (m.op "\"get\"" [])]) v2.val), (.spec v0.val v1.val (m.op "spec_to_descriptor_5b" [v2.val, v3.val, v4.val]) v5.val)]
  | red_spec_to_descriptor_5b_false (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "descriptor") (v5 : B m "specret descriptor") :
      Family36 m (.spec v0.val v2.val (m.op "spec_to_descriptor_5b" [(m.op "out_ter" [v1.val, (m.op "false" [])]), v3.val, v4.val]) v5.val) [(.spec v1.val v2.val (m.op "spec_to_descriptor_6a" [v3.val, v4.val]) v5.val)]
  | red_spec_to_descriptor_5b_true (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "out") (v4 : B m "object_loc") (v5 : B m "descriptor") (v6 : B m "specret descriptor") :
      Family36 m (.spec v0.val v2.val (m.op "spec_to_descriptor_5b" [(m.op "out_ter" [v1.val, (m.op "true" [])]), v4.val, v5.val]) v6.val) [(.expr v1.val v2.val (m.op "spec_object_get" [v4.val, (m.op "\"get\"" [])]) v3.val), (.spec v1.val v2.val (m.op "spec_to_descriptor_5c" [v3.val, v4.val, v5.val]) v6.val)]
  | red_spec_to_descriptor_5c_error (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "descriptor") (v6 : B m "specret descriptor") :
      (((m.op "is_callable" [v1.val, v4.val]) = (m.op "false" [])) ∧ (v4.val ≠ (m.op "undef" []))) →
      Family36 m (.spec v0.val v2.val (m.op "spec_to_descriptor_5c" [(m.op "out_ter" [v1.val, v4.val]), v3.val, v5.val]) v6.val) [(.spec v1.val v2.val (m.op "spec_error_spec" [(m.op "native_error_type" [])]) v6.val)]
  | red_spec_to_descriptor_5c_ok (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "descriptor") (v6 : B m "descriptor") (v7 : B m "specret descriptor") :
      (¬ (((m.op "is_callable" [v1.val, v4.val]) = (m.op "false" [])) ∧ (v4.val ≠ (m.op "undef" [])))) →
      (v6.val = (m.op "descriptor_with_get" [v5.val, (m.op "Some" [v4.val])])) →
      Family36 m (.spec v0.val v2.val (m.op "spec_to_descriptor_5c" [(m.op "out_ter" [v1.val, v4.val]), v3.val, v5.val]) v7.val) [(.spec v1.val v2.val (m.op "spec_to_descriptor_6a" [v3.val, v6.val]) v7.val)]
  | red_spec_to_descriptor_6a (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "out") (v3 : B m "object_loc") (v4 : B m "descriptor") (v5 : B m "specret descriptor") :
      Family36 m (.spec v0.val v1.val (m.op "spec_to_descriptor_6a" [v3.val, v4.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_object_has_prop" [v3.val, (m.op "\"set\"" [])]) v2.val), (.spec v0.val v1.val (m.op "spec_to_descriptor_6b" [v2.val, v3.val, v4.val]) v5.val)]
  | red_spec_to_descriptor_6b_false (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "descriptor") (v5 : B m "specret descriptor") :
      Family36 m (.spec v0.val v2.val (m.op "spec_to_descriptor_6b" [(m.op "out_ter" [v1.val, (m.op "false" [])]), v3.val, v4.val]) v5.val) [(.spec v1.val v2.val (m.op "spec_to_descriptor_7" [v3.val, v4.val]) v5.val)]
  | red_spec_to_descriptor_6b_true (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "out") (v4 : B m "object_loc") (v5 : B m "descriptor") (v6 : B m "specret descriptor") :
      Family36 m (.spec v0.val v2.val (m.op "spec_to_descriptor_6b" [(m.op "out_ter" [v1.val, (m.op "true" [])]), v4.val, v5.val]) v6.val) [(.expr v1.val v2.val (m.op "spec_object_get" [v4.val, (m.op "\"set\"" [])]) v3.val), (.spec v1.val v2.val (m.op "spec_to_descriptor_6c" [v3.val, v4.val, v5.val]) v6.val)]
  | red_spec_to_descriptor_6c_error (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "descriptor") (v6 : B m "specret descriptor") :
      (((m.op "is_callable" [v1.val, v4.val]) = (m.op "false" [])) ∧ (v4.val ≠ (m.op "undef" []))) →
      Family36 m (.spec v0.val v2.val (m.op "spec_to_descriptor_6c" [(m.op "out_ter" [v1.val, v4.val]), v3.val, v5.val]) v6.val) [(.spec v1.val v2.val (m.op "spec_error_spec" [(m.op "native_error_type" [])]) v6.val)]
  | red_spec_to_descriptor_6c_ok (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "descriptor") (v6 : B m "descriptor") (v7 : B m "specret descriptor") :
      (¬ (((m.op "is_callable" [v1.val, v4.val]) = (m.op "false" [])) ∧ (v4.val ≠ (m.op "undef" [])))) →
      (v6.val = (m.op "descriptor_with_set" [v5.val, (m.op "Some" [v4.val])])) →
      Family36 m (.spec v0.val v2.val (m.op "spec_to_descriptor_6c" [(m.op "out_ter" [v1.val, v4.val]), v3.val, v5.val]) v7.val) [(.spec v1.val v2.val (m.op "spec_to_descriptor_7" [v3.val, v6.val]) v7.val)]
  | red_spec_to_descriptor_7_error (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "descriptor") (v4 : B m "specret descriptor") :
      (m.holds (m.op "descriptor_inconsistent" [v3.val])) →
      Family36 m (.spec v0.val v1.val (m.op "spec_to_descriptor_7" [v2.val, v3.val]) v4.val) [(.spec v0.val v1.val (m.op "spec_error_spec" [(m.op "native_error_type" [])]) v4.val)]
  | red_spec_to_descriptor_7_ok (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "descriptor") :
      (¬ (m.holds (m.op "descriptor_inconsistent" [v3.val]))) →
      Family36 m (.spec v0.val v1.val (m.op "spec_to_descriptor_7" [v2.val, v3.val]) (m.op "ret" [v0.val, v3.val])) []
  | red_spec_object_get_own_prop (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "builtin_get_own_prop") (v5 : B m "specret full_descriptor") :
      (m.holds (m.op "object_method" [(m.op "object_get_own_prop_" []), v0.val, v2.val, v4.val])) →
      Family36 m (.spec v0.val v1.val (m.op "spec_object_get_own_prop" [v2.val, v3.val]) v5.val) [(.spec v0.val v1.val (m.op "spec_object_get_own_prop_1" [v4.val, v2.val, v3.val]) v5.val)]
  | red_spec_object_get_own_prop_1_default (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "option attributes") (v5 : B m "specret full_descriptor") :
      (m.holds (m.op "object_property" [v0.val, v2.val, v3.val, v4.val])) →
      Family36 m (.spec v0.val v1.val (m.op "spec_object_get_own_prop_1" [(m.op "builtin_get_own_prop_default" []), v2.val, v3.val]) v5.val) [(.spec v0.val v1.val (m.op "spec_object_get_own_prop_2" [v2.val, v3.val, v4.val]) v5.val)]
  | red_spec_object_get_own_prop_2_none (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") :
      Family36 m (.spec v0.val v1.val (m.op "spec_object_get_own_prop_2" [v2.val, v3.val, (m.op "None" [])]) (m.op "dret" [v0.val, (m.op "full_descriptor_undef" [])])) []
  | red_spec_object_get_own_prop_2_some_data (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "attributes") :
      Family36 m (.spec v0.val v1.val (m.op "spec_object_get_own_prop_2" [v2.val, v3.val, (m.op "Some" [v4.val])]) (m.op "ret" [v0.val, (m.op "full_descriptor_some" [v4.val])])) []
  | red_spec_object_get_own_prop_args_obj (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "specret full_descriptor") (v5 : B m "specret full_descriptor") :
      Family36 m (.spec v0.val v1.val (m.op "spec_object_get_own_prop_1" [(m.op "builtin_get_own_prop_args_obj" []), v2.val, v3.val]) v4.val) [(.spec v0.val v1.val (m.op "spec_object_get_own_prop_1" [(m.op "builtin_get_own_prop_default" []), v2.val, v3.val]) v5.val), (.spec v0.val v1.val (m.op "spec_args_obj_get_own_prop_1" [v2.val, v3.val, v5.val]) v4.val)]
  | red_spec_object_get_own_prop_args_obj_1_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") :
      Family36 m (.spec v0.val v2.val (m.op "spec_args_obj_get_own_prop_1" [v3.val, v4.val, (m.op "ret" [v1.val, (m.op "full_descriptor_undef" [])])]) (m.op "ret" [v1.val, (m.op "full_descriptor_undef" [])])) []
  | red_spec_object_get_own_prop_args_obj_1_attrs (v0 : B m "object_loc") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "object_loc") (v5 : B m "prop_name") (v6 : B m "attributes") (v7 : B m "specret full_descriptor") (v8 : B m "specret full_descriptor") :
      (m.holds (m.op "object_method" [(m.op "object_parameter_map_" []), v2.val, v4.val, (m.op "Some" [v0.val])])) →
      Family36 m (.spec v1.val v3.val (m.op "spec_args_obj_get_own_prop_1" [v4.val, v5.val, (m.op "ret" [v2.val, (m.op "full_descriptor_some" [v6.val])])]) v7.val) [(.spec v2.val v3.val (m.op "spec_object_get_own_prop" [v0.val, v5.val]) v8.val), (.spec v2.val v3.val (m.op "spec_args_obj_get_own_prop_2" [v4.val, v5.val, v0.val, v6.val, v8.val]) v7.val)]
  | red_spec_object_get_own_prop_args_obj_2_attrs (v0 : B m "out") (v1 : B m "state") (v2 : B m "state") (v3 : B m "execution_ctx") (v4 : B m "object_loc") (v5 : B m "prop_name") (v6 : B m "object_loc") (v7 : B m "attributes") (v8 : B m "attributes") (v9 : B m "specret full_descriptor") :
      Family36 m (.spec v2.val v3.val (m.op "spec_args_obj_get_own_prop_2" [v4.val, v5.val, v6.val, v7.val, (m.op "ret" [v1.val, (m.op "full_descriptor_some" [v8.val])])]) v9.val) [(.expr v1.val v3.val (m.op "spec_object_get" [v6.val, v5.val]) v0.val), (.spec v1.val v3.val (m.op "spec_args_obj_get_own_prop_3" [v7.val, v0.val]) v9.val)]
inductive Family37 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_object_get_own_prop_args_obj_3 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "attributes_data") (v3 : B m "state") (v4 : B m "value") (v5 : B m "specret full_descriptor") :
      Family37 m (.spec v0.val v1.val (m.op "spec_args_obj_get_own_prop_3" [(m.op "attributes_data_of" [v2.val]), (m.op "out_ter" [v3.val, v4.val])]) v5.val) [(.spec v3.val v1.val (m.op "spec_args_obj_get_own_prop_4" [(m.op "attributes_data_with_value" [v2.val, v4.val])]) v5.val)]
  | red_spec_object_get_own_prop_args_obj_2_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "object_loc") (v6 : B m "attributes") (v7 : B m "specret full_descriptor") :
      Family37 m (.spec v1.val v2.val (m.op "spec_args_obj_get_own_prop_2" [v3.val, v4.val, v5.val, v6.val, (m.op "ret" [v0.val, (m.op "full_descriptor_undef" [])])]) v7.val) [(.spec v0.val v2.val (m.op "spec_args_obj_get_own_prop_4" [v6.val]) v7.val)]
  | red_spec_object_get_own_prop_args_obj_4 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "attributes") :
      Family37 m (.spec v0.val v1.val (m.op "spec_args_obj_get_own_prop_4" [v2.val]) (m.op "ret" [v0.val, (m.op "full_descriptor_some" [v2.val])])) []
  | red_spec_object_get_own_prop_string (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "specret full_descriptor") (v5 : B m "specret full_descriptor") :
      Family37 m (.spec v0.val v1.val (m.op "spec_object_get_own_prop_1" [(m.op "builtin_get_own_prop_string" []), v2.val, v3.val]) v4.val) [(.spec v0.val v1.val (m.op "spec_object_get_own_prop_1" [(m.op "builtin_get_own_prop_default" []), v2.val, v3.val]) v5.val), (.spec v0.val v1.val (m.op "spec_string_get_own_prop_1" [v2.val, v3.val, v5.val]) v4.val)]
  | red_spec_object_get_own_prop_string_1_attrs (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "attributes") :
      Family37 m (.spec v0.val v2.val (m.op "spec_string_get_own_prop_1" [v3.val, v4.val, (m.op "ret" [v1.val, (m.op "full_descriptor_some" [v5.val])])]) (m.op "ret" [v1.val, (m.op "full_descriptor_some" [v5.val])])) []
  | red_spec_object_get_own_prop_string_1_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "specret int") (v6 : B m "specret full_descriptor") :
      Family37 m (.spec v0.val v2.val (m.op "spec_string_get_own_prop_1" [v3.val, v4.val, (m.op "ret" [v1.val, (m.op "full_descriptor_undef" [])])]) v6.val) [(.spec v1.val v2.val (m.op "spec_to_int32" [v4.val]) v5.val), (.spec v1.val v2.val (m.op "spec_string_get_own_prop_2" [v3.val, v4.val, v5.val]) v6.val)]
  | red_spec_object_get_own_prop_string_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "int") (v6 : B m "out") (v7 : B m "specret full_descriptor") :
      Family37 m (.spec v0.val v2.val (m.op "spec_string_get_own_prop_2" [v3.val, v4.val, (m.op "ret" [v1.val, v5.val])]) v7.val) [(.expr v1.val v2.val (m.op "spec_to_string" [(m.op "abs" [v5.val])]) v6.val), (.spec v1.val v2.val (m.op "spec_string_get_own_prop_3" [v3.val, v4.val, v6.val]) v7.val)]
  | red_spec_object_get_own_prop_string_3_different (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "prop_name") :
      (v4.val ≠ v5.val) →
      Family37 m (.spec v0.val v2.val (m.op "spec_string_get_own_prop_3" [v3.val, v4.val, (m.op "out_ter" [v1.val, v5.val])]) (m.op "ret" [v1.val, (m.op "full_descriptor_undef" [])])) []
  | red_spec_object_get_own_prop_string_3_same (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "string") (v5 : B m "prop_name") (v6 : B m "specret full_descriptor") :
      (m.holds (m.op "object_prim_value" [v1.val, v3.val, v4.val])) →
      Family37 m (.spec v0.val v2.val (m.op "spec_string_get_own_prop_3" [v3.val, v5.val, (m.op "out_ter" [v1.val, v5.val])]) v6.val) [(.spec v1.val v2.val (m.op "spec_string_get_own_prop_4" [v5.val, v4.val]) v6.val)]
  | red_spec_object_get_own_prop_string_4 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "prop_name") (v3 : B m "string") (v4 : B m "specret int") (v5 : B m "specret full_descriptor") :
      Family37 m (.spec v0.val v1.val (m.op "spec_string_get_own_prop_4" [v2.val, v3.val]) v5.val) [(.spec v0.val v1.val (m.op "spec_to_int32" [v2.val]) v4.val), (.spec v0.val v1.val (m.op "spec_string_get_own_prop_5" [v3.val, v4.val]) v5.val)]
  | red_spec_object_get_own_prop_string_5 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "string") (v4 : B m "int") (v5 : B m "int") (v6 : B m "specret full_descriptor") :
      (v5.val = (m.op "String.length" [v3.val])) →
      Family37 m (.spec v0.val v2.val (m.op "spec_string_get_own_prop_5" [v3.val, (m.op "ret" [v1.val, v4.val])]) v6.val) [(.spec v1.val v2.val (m.op "spec_string_get_own_prop_6" [v3.val, v4.val, v5.val]) v6.val)]
  | red_spec_object_get_own_prop_string_6_outofbounds (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "string") (v3 : B m "int") (v4 : B m "int") :
      (m.holds (m.op "<=" [v4.val, v3.val])) →
      Family37 m (.spec v0.val v1.val (m.op "spec_string_get_own_prop_6" [v2.val, v3.val, v4.val]) (m.op "ret" [v0.val, (m.op "full_descriptor_undef" [])])) []
  | red_spec_object_get_own_prop_string_6_inbounds (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "string") (v3 : B m "int") (v4 : B m "int") :
      (m.holds (m.op ">" [v4.val, v3.val])) →
      Family37 m (.spec v0.val v1.val (m.op "spec_string_get_own_prop_6" [v2.val, v3.val, v4.val]) (m.op "ret" [v0.val, (m.op "full_descriptor_some" [(m.op "attributes_data_intro" [(m.op "string_sub" [v2.val, v3.val, (m.op "1" [])]), (m.op "false" []), (m.op "true" []), (m.op "false" [])])])])) []
  | red_spec_ref_get_value_value (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "value") :
      Family37 m (.spec v0.val v1.val (m.op "spec_get_value" [v2.val]) (m.op "ret" [v0.val, v2.val])) []
  | red_spec_ref_get_value_ref_a (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "ref") (v3 : B m "specret value") :
      (m.holds (m.op "ref_is_unresolvable" [v2.val])) →
      Family37 m (.spec v0.val v1.val (m.op "spec_get_value" [v2.val]) v3.val) [(.spec v0.val v1.val (m.op "spec_error_spec" [(m.op "native_error_ref" [])]) v3.val)]
  | red_spec_ref_get_value_ref_b_has_primitive_base (v0 : B m "value") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "ref") (v4 : B m "out") (v5 : B m "specret value") :
      (m.holds (m.op "ref_is_property" [v3.val])) →
      ((m.op "ref_base" [v3.val]) = (m.op "ref_base_type_value" [v0.val])) →
      (m.holds (m.op "ref_has_primitive_base" [v3.val])) →
      Family37 m (.spec v1.val v2.val (m.op "spec_get_value" [v3.val]) v5.val) [(.expr v1.val v2.val (m.op "spec_prim_value_get" [v0.val, (m.op "ref_name" [v3.val])]) v4.val), (.spec v1.val v2.val (m.op "spec_get_value_ref_b_1" [v4.val]) v5.val)]
  | red_spec_ref_get_value_ref_b_has_not_primitive_base (v0 : B m "object_loc") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "ref") (v4 : B m "out") (v5 : B m "specret value") :
      (m.holds (m.op "ref_is_property" [v3.val])) →
      ((m.op "ref_base" [v3.val]) = (m.op "ref_base_type_value" [v0.val])) →
      (¬ (m.holds (m.op "ref_has_primitive_base" [v3.val]))) →
      Family37 m (.spec v1.val v2.val (m.op "spec_get_value" [v3.val]) v5.val) [(.expr v1.val v2.val (m.op "spec_object_get" [v0.val, (m.op "ref_name" [v3.val])]) v4.val), (.spec v1.val v2.val (m.op "spec_get_value_ref_b_1" [v4.val]) v5.val)]
  | red_spec_ref_get_value_ref_b_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") :
      Family37 m (.spec v0.val v2.val (m.op "spec_get_value_ref_b_1" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "ret" [v1.val, v3.val])) []
  | red_spec_ref_get_value_ref_c (v0 : B m "env_loc") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "ref") (v4 : B m "out") (v5 : B m "specret value") :
      ((m.op "ref_base" [v3.val]) = (m.op "ref_base_type_env_loc" [v0.val])) →
      Family37 m (.spec v1.val v2.val (m.op "spec_get_value" [v3.val]) v5.val) [(.expr v1.val v2.val (m.op "spec_env_record_get_binding_value" [v0.val, (m.op "ref_name" [v3.val]), (m.op "ref_strict" [v3.val])]) v4.val), (.spec v1.val v2.val (m.op "spec_get_value_ref_c_1" [v4.val]) v5.val)]
  | red_spec_ref_get_value_ref_c_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") :
      Family37 m (.spec v0.val v2.val (m.op "spec_get_value_ref_c_1" [(m.op "out_ter" [v1.val, v3.val])]) (m.op "ret" [v1.val, v3.val])) []
  | red_spec_expr_get_value (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "expr") (v3 : B m "out") (v4 : B m "specret value") :
      Family37 m (.spec v0.val v1.val (m.op "spec_expr_get_value" [v2.val]) v4.val) [(.expr v0.val v1.val v2.val v3.val), (.spec v0.val v1.val (m.op "spec_expr_get_value_1" [v3.val]) v4.val)]
  | red_spec_expr_get_value_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "resvalue") (v4 : B m "specret value") :
      Family37 m (.spec v0.val v2.val (m.op "spec_expr_get_value_1" [(m.op "out_ter" [v1.val, v3.val])]) v4.val) [(.spec v1.val v2.val (m.op "spec_get_value" [v3.val]) v4.val)]
  | red_spec_lexical_env_get_identifier_ref_nil (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "prop_name") (v3 : B m "strictness_flag") (v4 : B m "ref") :
      (v4.val = (m.op "ref_create_value" [(m.op "undef" []), v2.val, v3.val])) →
      Family37 m (.spec v0.val v1.val (m.op "spec_lexical_env_get_identifier_ref" [(m.op "nil" []), v2.val, v3.val]) (m.op "ret" [v0.val, v4.val])) []
  | red_spec_lexical_env_get_identifier_ref_cons (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "env_loc") (v3 : B m "lexical_env") (v4 : B m "prop_name") (v5 : B m "strictness_flag") (v6 : B m "specret ref") :
      Family37 m (.spec v0.val v1.val (m.op "spec_lexical_env_get_identifier_ref" [(m.op "::" [v2.val, v3.val]), v4.val, v5.val]) v6.val) [(.spec v0.val v1.val (m.op "spec_lexical_env_get_identifier_ref_1" [v2.val, v3.val, v4.val, v5.val]) v6.val)]
inductive Family38 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_lexical_env_get_identifier_ref_cons_1 (v0 : B m "out") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "env_loc") (v4 : B m "lexical_env") (v5 : B m "prop_name") (v6 : B m "strictness_flag") (v7 : B m "specret ref") :
      Family38 m (.spec v1.val v2.val (m.op "spec_lexical_env_get_identifier_ref_1" [v3.val, v4.val, v5.val, v6.val]) v7.val) [(.expr v1.val v2.val (m.op "spec_env_record_has_binding" [v3.val, v5.val]) v0.val), (.spec v1.val v2.val (m.op "spec_lexical_env_get_identifier_ref_2" [v3.val, v4.val, v5.val, v6.val, v0.val]) v7.val)]
  | red_spec_lexical_env_get_identifier_ref_cons_2_true (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "env_loc") (v3 : B m "lexical_env") (v4 : B m "prop_name") (v5 : B m "strictness_flag") (v6 : B m "state") (v7 : B m "ref") :
      (v7.val = (m.op "ref_create_env_loc" [v2.val, v4.val, v5.val])) →
      Family38 m (.spec v0.val v1.val (m.op "spec_lexical_env_get_identifier_ref_2" [v2.val, v3.val, v4.val, v5.val, (m.op "out_ter" [v6.val, (m.op "true" [])])]) (m.op "ret" [v6.val, v7.val])) []
  | red_spec_lexical_env_get_identifier_ref_cons_2_false (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "env_loc") (v3 : B m "lexical_env") (v4 : B m "prop_name") (v5 : B m "strictness_flag") (v6 : B m "state") (v7 : B m "specret ref") :
      Family38 m (.spec v0.val v1.val (m.op "spec_lexical_env_get_identifier_ref_2" [v2.val, v3.val, v4.val, v5.val, (m.op "out_ter" [v6.val, (m.op "false" [])])]) v7.val) [(.spec v6.val v1.val (m.op "spec_lexical_env_get_identifier_ref" [v3.val, v4.val, v5.val]) v7.val)]
  | red_spec_error_spec (v0 : B m "Type") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "native_error") (v4 : B m "out") (v5 : B m "specret T") :
      Family38 m (.spec v1.val v2.val (m.op "spec_error_spec" [v3.val]) v5.val) [(.expr v1.val v2.val (m.op "spec_error" [v3.val]) v4.val), (.spec v1.val v2.val (m.op "spec_error_spec_1" [v4.val]) v5.val)]
  | red_spec_object_get_prop (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "builtin_get_prop") (v5 : B m "specret full_descriptor") :
      (m.holds (m.op "object_method" [(m.op "object_get_prop_" []), v0.val, v2.val, v4.val])) →
      Family38 m (.spec v0.val v1.val (m.op "spec_object_get_prop" [v2.val, v3.val]) v5.val) [(.spec v0.val v1.val (m.op "spec_object_get_prop_1" [v4.val, v2.val, v3.val]) v5.val)]
  | red_spec_object_get_prop_1_default (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "specret full_descriptor") (v5 : B m "specret full_descriptor") :
      Family38 m (.spec v0.val v1.val (m.op "spec_object_get_prop_1" [(m.op "builtin_get_prop_default" []), v2.val, v3.val]) v5.val) [(.spec v0.val v1.val (m.op "spec_object_get_own_prop" [v2.val, v3.val]) v4.val), (.spec v0.val v1.val (m.op "spec_object_get_prop_2" [v2.val, v3.val, v4.val]) v5.val)]
  | red_spec_object_get_prop_2_not_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "attributes") :
      Family38 m (.spec v0.val v2.val (m.op "spec_object_get_prop_2" [v3.val, v4.val, (m.op "ret" [v1.val, (m.op "full_descriptor_some" [v5.val])])]) (m.op "ret" [v1.val, (m.op "full_descriptor_some" [v5.val])])) []
  | red_spec_object_get_prop_2_undef (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "value") (v6 : B m "specret full_descriptor") :
      (m.holds (m.op "object_proto" [v1.val, v3.val, v5.val])) →
      Family38 m (.spec v0.val v2.val (m.op "spec_object_get_prop_2" [v3.val, v4.val, (m.op "ret" [v1.val, (m.op "full_descriptor_undef" [])])]) v6.val) [(.spec v1.val v2.val (m.op "spec_object_get_prop_3" [v3.val, v4.val, v5.val]) v6.val)]
  | red_spec_object_get_prop_3_null (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") :
      Family38 m (.spec v0.val v1.val (m.op "spec_object_get_prop_3" [v2.val, v3.val, (m.op "null" [])]) (m.op "dret" [v0.val, (m.op "full_descriptor_undef" [])])) []
  | red_spec_object_get_prop_3_not_null (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "prop_name") (v4 : B m "object_loc") (v5 : B m "specret full_descriptor") :
      Family38 m (.spec v0.val v1.val (m.op "spec_object_get_prop_3" [v2.val, v3.val, v4.val]) v5.val) [(.spec v0.val v1.val (m.op "spec_object_get_prop" [v4.val, v3.val]) v5.val)]
  | red_spec_function_apply_get_args_false (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") (v4 : B m "int") :
      (¬ (m.holds (m.op "<" [v3.val, v4.val]))) →
      Family38 m (.spec v0.val v1.val (m.op "spec_function_proto_apply_get_args" [v2.val, v3.val, v4.val]) (m.op "ret" [v0.val, (m.op "@nil" [(m.op "value" [])])])) []
  | red_spec_function_apply_get_args_true (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") (v4 : B m "int") (v5 : B m "out") (v6 : B m "specret (list value)") :
      (m.holds (m.op "<" [v3.val, v4.val])) →
      Family38 m (.spec v0.val v1.val (m.op "spec_function_proto_apply_get_args" [v2.val, v3.val, v4.val]) v6.val) [(.expr v0.val v1.val (m.op "spec_to_string" [(m.op "JsNumber.of_int" [v3.val])]) v5.val), (.spec v0.val v1.val (m.op "spec_function_proto_apply_get_args_1" [v2.val, v3.val, v4.val, v5.val]) v6.val)]
  | red_spec_function_apply_get_args_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "int") (v6 : B m "prop_name") (v7 : B m "out") (v8 : B m "specret (list value)") :
      Family38 m (.spec v0.val v2.val (m.op "spec_function_proto_apply_get_args_1" [v3.val, v4.val, v5.val, (m.op "out_ter" [v1.val, v6.val])]) v8.val) [(.expr v1.val v2.val (m.op "spec_object_get" [v3.val, v6.val]) v7.val), (.spec v1.val v2.val (m.op "spec_function_proto_apply_get_args_2" [v3.val, v4.val, v5.val, v7.val]) v8.val)]
  | red_spec_function_apply_get_args_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "int") (v5 : B m "int") (v6 : B m "value") (v7 : B m "specret (list value)") (v8 : B m "specret (list value)") :
      Family38 m (.spec v0.val v2.val (m.op "spec_function_proto_apply_get_args_2" [v3.val, v4.val, v5.val, (m.op "out_ter" [v1.val, v6.val])]) v8.val) [(.spec v1.val v2.val (m.op "spec_function_proto_apply_get_args" [v3.val, (m.op "+" [v4.val, (m.op "1" [])]), v5.val]) v7.val), (.spec v1.val v2.val (m.op "spec_function_proto_apply_get_args_3" [v6.val, v7.val]) v8.val)]
  | red_spec_function_apply_get_args_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "value") (v4 : B m "object_loc") :
      Family38 m (.spec v0.val v2.val (m.op "spec_function_proto_apply_get_args_3" [v3.val, (m.op "ret" [v1.val, v4.val])]) (m.op "ret" [v1.val, (m.op "::" [v3.val, v4.val])])) []
  | red_spec_function_bind_length_true (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list value") (v4 : B m "specret int") :
      (m.holds (m.op "object_method" [(m.op "object_class_" []), v0.val, v2.val, (m.op "\"Function\"" [])])) →
      Family38 m (.spec v0.val v1.val (m.op "spec_function_proto_bind_length" [v2.val, v3.val]) v4.val) [(.spec v0.val v1.val (m.op "spec_function_proto_bind_length_1" [v2.val, v3.val]) v4.val)]
  | red_spec_function_bind_length_false (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list value") (v4 : B m "class_name") :
      (m.holds (m.op "object_method" [(m.op "object_class_" []), v0.val, v2.val, v4.val])) →
      (v4.val ≠ (m.op "\"Function\"" [])) →
      Family38 m (.spec v0.val v1.val (m.op "spec_function_proto_bind_length" [v2.val, v3.val]) (m.op "ret" [v0.val, (m.op "%Z" [(m.op "0" [])])])) []
  | red_spec_function_bind_length_1 (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "list value") (v4 : B m "out") (v5 : B m "specret int") :
      Family38 m (.spec v0.val v1.val (m.op "spec_function_proto_bind_length_1" [v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_object_get" [v2.val, (m.op "\"length\"" [])]) v4.val), (.spec v0.val v1.val (m.op "spec_function_proto_bind_length_2" [v3.val, v4.val]) v5.val)]
  | red_spec_function_bind_length_2 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "list value") (v4 : B m "specret int") (v5 : B m "specret int") (v6 : B m "number") :
      Family38 m (.spec v0.val v2.val (m.op "spec_function_proto_bind_length_2" [v3.val, (m.op "out_ter" [v1.val, v6.val])]) v4.val) [(.spec v1.val v2.val (m.op "spec_to_int32" [v6.val]) v5.val), (.spec v1.val v2.val (m.op "spec_function_proto_bind_length_3" [v5.val, v3.val]) v4.val)]
  | red_spec_function_bind_length_3_zero (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "int") (v4 : B m "list value") :
      (m.holds (m.op "<" [v3.val, (m.op "length" [v4.val])])) →
      Family38 m (.spec v0.val v2.val (m.op "spec_function_proto_bind_length_3" [(m.op "ret" [v1.val, v3.val]), v4.val]) (m.op "ret" [v1.val, (m.op "%Z" [(m.op "0" [])])])) []
  | red_spec_function_bind_length_3_L (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "int") (v4 : B m "list value") :
      (¬ (m.holds (m.op "<" [v3.val, (m.op "length" [v4.val])]))) →
      Family38 m (.spec v0.val v2.val (m.op "spec_function_proto_bind_length_3" [(m.op "ret" [v1.val, v3.val]), v4.val]) (m.op "ret" [v1.val, (m.op "%Z" [(m.op "-" [v3.val, (m.op "length" [v4.val])])])])) []
  | red_spec_call_array_proto_join_vtsfj (v0 : B m "state") (v1 : B m "execution_ctx") (v2 : B m "object_loc") (v3 : B m "int") (v4 : B m "out") (v5 : B m "specret string") :
      Family38 m (.spec v0.val v1.val (m.op "spec_call_array_proto_join_vtsfj" [v2.val, v3.val]) v5.val) [(.expr v0.val v1.val (m.op "spec_to_string" [v3.val]) v4.val), (.spec v0.val v1.val (m.op "spec_call_array_proto_join_vtsfj_1" [v2.val, v4.val]) v5.val)]
  | red_spec_call_array_proto_join_vtsfj_1 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "prop_name") (v5 : B m "out") (v6 : B m "specret string") :
      Family38 m (.spec v0.val v2.val (m.op "spec_call_array_proto_join_vtsfj_1" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_object_get" [v3.val, v4.val]) v5.val), (.spec v1.val v2.val (m.op "spec_call_array_proto_join_vtsfj_2" [v3.val, v5.val]) v6.val)]
  | red_spec_call_array_proto_join_vtsfj_2_undef_null (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") :
      ((v4.val = (m.op "undef" [])) ∨ (v4.val = (m.op "null" []))) →
      Family38 m (.spec v0.val v2.val (m.op "spec_call_array_proto_join_vtsfj_2" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) (m.op "ret" [v1.val, (m.op "\"\"" [])])) []
inductive Family39 (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | red_spec_call_array_proto_join_vtsfj_2_other (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "value") (v5 : B m "out") (v6 : B m "specret string") :
      (¬ ((v4.val = (m.op "undef" [])) ∨ (v4.val = (m.op "null" [])))) →
      Family39 m (.spec v0.val v2.val (m.op "spec_call_array_proto_join_vtsfj_2" [v3.val, (m.op "out_ter" [v1.val, v4.val])]) v6.val) [(.expr v1.val v2.val (m.op "spec_to_string" [v4.val]) v5.val), (.spec v1.val v2.val (m.op "spec_call_array_proto_join_vtsfj_3" [v5.val]) v6.val)]
  | red_spec_call_array_proto_join_vtsfj_3 (v0 : B m "state") (v1 : B m "state") (v2 : B m "execution_ctx") (v3 : B m "object_loc") (v4 : B m "string") :
      Family39 m (.spec v0.val v2.val (m.op "spec_call_array_proto_join_vtsfj_3" [(m.op "out_ter" [v1.val, v4.val])]) (m.op "ret" [v1.val, v4.val])) []
inductive Applies (m : Model) : Goal m.D → List (Goal m.D) → Prop where
  | useFamily00 : Family00 m g xs → Applies m g xs
  | useFamily01 : Family01 m g xs → Applies m g xs
  | useFamily02 : Family02 m g xs → Applies m g xs
  | useFamily03 : Family03 m g xs → Applies m g xs
  | useFamily04 : Family04 m g xs → Applies m g xs
  | useFamily05 : Family05 m g xs → Applies m g xs
  | useFamily06 : Family06 m g xs → Applies m g xs
  | useFamily07 : Family07 m g xs → Applies m g xs
  | useFamily08 : Family08 m g xs → Applies m g xs
  | useFamily09 : Family09 m g xs → Applies m g xs
  | useFamily10 : Family10 m g xs → Applies m g xs
  | useFamily11 : Family11 m g xs → Applies m g xs
  | useFamily12 : Family12 m g xs → Applies m g xs
  | useFamily13 : Family13 m g xs → Applies m g xs
  | useFamily14 : Family14 m g xs → Applies m g xs
  | useFamily15 : Family15 m g xs → Applies m g xs
  | useFamily16 : Family16 m g xs → Applies m g xs
  | useFamily17 : Family17 m g xs → Applies m g xs
  | useFamily18 : Family18 m g xs → Applies m g xs
  | useFamily19 : Family19 m g xs → Applies m g xs
  | useFamily20 : Family20 m g xs → Applies m g xs
  | useFamily21 : Family21 m g xs → Applies m g xs
  | useFamily22 : Family22 m g xs → Applies m g xs
  | useFamily23 : Family23 m g xs → Applies m g xs
  | useFamily24 : Family24 m g xs → Applies m g xs
  | useFamily25 : Family25 m g xs → Applies m g xs
  | useFamily26 : Family26 m g xs → Applies m g xs
  | useFamily27 : Family27 m g xs → Applies m g xs
  | useFamily28 : Family28 m g xs → Applies m g xs
  | useFamily29 : Family29 m g xs → Applies m g xs
  | useFamily30 : Family30 m g xs → Applies m g xs
  | useFamily31 : Family31 m g xs → Applies m g xs
  | useFamily32 : Family32 m g xs → Applies m g xs
  | useFamily33 : Family33 m g xs → Applies m g xs
  | useFamily34 : Family34 m g xs → Applies m g xs
  | useFamily35 : Family35 m g xs → Applies m g xs
  | useFamily36 : Family36 m g xs → Applies m g xs
  | useFamily37 : Family37 m g xs → Applies m g xs
  | useFamily38 : Family38 m g xs → Applies m g xs
  | useFamily39 : Family39 m g xs → Applies m g xs
end JsProof.JSCert
