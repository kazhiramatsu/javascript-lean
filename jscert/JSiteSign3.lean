import JSiteDomain
namespace JsProof.JSCert.Typed.SiteModel
open Concrete Total
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem checked24 {k ts s} (h : Sign24 k ts s) : Checked k ts s := by
  cases h with
  | spec_function_proto_bind_3_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_function_proto_bind_4_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_function_proto_bind_5_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_function_proto_bind_6_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_function_proto_bind_7_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_function_proto_bind_length_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_function_proto_bind_length_1_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_function_proto_bind_length_2_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_function_proto_bind_length_3_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_get_value_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_get_value_ref_b_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_get_value_ref_c_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_lexical_env_get_identifier_ref_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_lexical_env_get_identifier_ref_1_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_lexical_env_get_identifier_ref_2_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_list_expr_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_list_expr_1_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_list_expr_2_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_make_arg_getter_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_make_arg_setter_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_can_put_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_can_put_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_can_put_2_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_can_put_4_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_can_put_5_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_can_put_6_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_default_value_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_default_value_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_default_value_2_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_default_value_3_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_default_value_4_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_default_value_sub_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
theorem checked25 {k ts s} (h : Sign25 k ts s) : Checked k ts s := by
  cases h with
  | spec_object_default_value_sub_2_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_default_value_sub_3_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_1_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_2_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_3_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_4_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_5_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_6a_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_6b_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_6c_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_2_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_2_1_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_3_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_3c_7 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_3d_e_7 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_3f_g_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_3h_i_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_3j_7 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_3k_l_8 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_3l_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_3l_ii_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_3l_ii_1_7 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_3l_ii_2_7 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_3l_iii_1_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_3l_iii_2_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_3l_iii_3_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_3l_iii_4_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_3m_n_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_4a_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_4b_7 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_4c_7 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
theorem checked26 {k ts s} (h : Sign26 k ts s) : Checked k ts s := by
  cases h with
  | spec_object_define_own_prop_array_5_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_branch_3_4_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_branch_4_5_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_branch_4_5_a_7 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_array_branch_4_5_b_8 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_reject_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_define_own_prop_write_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_delete_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_delete_1_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_delete_2_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_get_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_get_1_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_get_2_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_get_3_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_get_own_prop_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_get_own_prop_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_get_own_prop_2_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_get_prop_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_get_prop_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_get_prop_2_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_get_prop_3_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_has_instance_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_has_instance_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_has_prop_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_has_prop_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_has_prop_2_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_put_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_put_1_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_put_2_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_put_3_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_put_4_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_object_put_5_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
theorem checked27 {k ts s} (h : Sign27 k ts s) : Checked k ts s := by
  cases h with
  | spec_prim_new_object_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_prim_value_get_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_prim_value_get_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_prim_value_put_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_prim_value_put_1_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_put_value_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_returns_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_string_get_own_prop_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_string_get_own_prop_2_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_string_get_own_prop_3_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_string_get_own_prop_4_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_string_get_own_prop_5_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_string_get_own_prop_6_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_boolean_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_boolean_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_descriptor_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_descriptor_1a_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_descriptor_1b_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_descriptor_1c_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_descriptor_2a_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_descriptor_2b_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_descriptor_2c_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_descriptor_3a_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_descriptor_3b_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_descriptor_3c_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_descriptor_4a_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_descriptor_4b_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_descriptor_4c_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_descriptor_5a_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_descriptor_5b_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_descriptor_5c_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_descriptor_6a_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
theorem checked28 {k ts s} (h : Sign28 k ts s) : Checked k ts s := by
  cases h with
  | spec_to_descriptor_6b_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_descriptor_6c_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_descriptor_7_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_int32_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_int32_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_int32_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_integer_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_integer_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_number_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_number_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_number_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_object_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_object_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_primitive_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_primitive_auto_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_string_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_string_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_uint32_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_uint32_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_to_uint32_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_block_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_block_1_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_block_2_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_break_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_continue_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_debugger_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_do_while_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_do_while_1_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_do_while_2_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_do_while_3_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_do_while_4_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_do_while_5_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
theorem checked29 {k ts s} (h : Sign29 k ts s) : Checked k ts s := by
  cases h with
  | stat_do_while_6_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_do_while_7_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_expr_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_expr_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_for_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_for_1_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_for_2_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_for_3_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_for_4_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_for_5_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_for_6_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_for_7_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_for_8_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_for_9_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_for_var_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_for_var_1_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_if_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_if_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_label_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_label_1_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_return_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_return_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_2_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_default_5_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_default_6_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_default_7_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_default_8_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_default_A_1_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_default_A_2_7 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_default_A_3_7 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
theorem checked30 {k ts s} (h : Sign30 k ts s) : Checked k ts s := by
  cases h with
  | stat_switch_default_A_4_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_default_A_5_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_default_B_1_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_default_B_2_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_default_B_3_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_default_B_4_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_nodefault_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_nodefault_2_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_nodefault_3_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_nodefault_4_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_nodefault_5_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_switch_nodefault_6_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_throw_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_throw_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_try_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_try_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_try_2_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_try_3_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_try_4_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_try_5_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_var_decl_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_var_decl_1_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_var_decl_item_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_var_decl_item_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_var_decl_item_2_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_var_decl_item_3_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_while_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_while_1_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_while_2_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_while_3_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_while_4_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_while_5_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
theorem checked31 {k ts s} (h : Sign31 k ts s) : Checked k ts s := by
  cases h with
  | stat_while_6_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_with_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | stat_with_1_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | switchbody_nodefault_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | switchbody_withdefault_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | switchclause_intro_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | type_bool_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | type_null_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | type_number_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | type_object_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | type_string_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | type_undef_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | unary_op_add_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | unary_op_bitwise_not_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | unary_op_delete_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | unary_op_neg_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | unary_op_not_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | unary_op_typeof_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | unary_op_void_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | value_object_1 => exact excluded r1015 (by decide)
  | value_prim_1 => exact excluded r1016 (by decide)
  | apply_2 => exact excluded r82 (by decide)
  | apply_3 => exact excluded r83 (by decide)
  | alt0 => exact excluded r82 (by decide)
  | alt1 => exact excluded r82 (by decide)
  | alt2 => exact excluded r83 (by decide)
  | alt3 => exact excluded r41 (by decide)
end JsProof.JSCert.Typed.SiteModel
