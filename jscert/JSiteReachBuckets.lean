import JSiteReachBucket

namespace JsProof.JSCert.Typed.Reach
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

def rows0 : List Row := [
  ("expr_unary_op_neg_1",0,false),
  ("expr_unary_op_not_1",0,false),
  ("expr_binary_op_in_1",1,false),
  ("spec_object_define_own_prop_array_3d_e",1,false),
  ("spec_object_define_own_prop_array_3k_l",1,false),
  ("spec_binding_inst_2",6,false),
  ("spec_binding_inst_4",7,false),
  ("spec_binding_inst_6",7,false),
  ("spec_binding_inst_7",3,false),
  ("spec_args_obj_get_1",4,true),
  ("spec_function_get_1",2,false),
  ("spec_call_default_3",0,false),
  ("spec_call_array_proto_pop_3_nonempty_2",1,false),
  ("spec_call_array_proto_pop_3_nonempty_3",2,false),
  ("spec_call_array_proto_pop_3_nonempty_4",3,false),
  ("spec_call_array_proto_pop_3_nonempty_5",1,false)]
theorem bucket0 : narrowed 0 = rows0 := by decide +kernel

def rows1 : List Row := [
  ("expr_binary_op_add_1",0,true),
  ("expr_inequality_op_2",2,true),
  ("spec_object_delete_2",3,true),
  ("spec_from_descriptor",0,true),
  ("spec_call_array_proto_push_4_nonempty_2",4,false),
  ("spec_call_array_proto_push_4_nonempty_3",4,false),
  ("stat_var_decl_item_1",1,true),
  ("stat_var_decl_item_2",2,true),
  ("stat_var_decl_item_3",1,false),
  ("spec_convert_twice_1",0,false),
  ("spec_convert_twice_2",1,false)]
theorem bucket1 : narrowed 1 = rows1 := by decide +kernel

def rows2 : List Row := [
  ("expr_array_add_length",2,false),
  ("spec_object_can_put_2",2,true),
  ("spec_object_can_put_5",1,true),
  ("spec_prim_value_get_1",2,false),
  ("spec_prim_value_put_1",4,false),
  ("spec_env_record_create_mutable_binding_2",4,false),
  ("spec_env_record_create_mutable_binding_3",0,false),
  ("spec_construct_bool_1",0,false),
  ("stat_switch_default_6",0,false),
  ("stat_switch_default_8",1,false),
  ("spec_to_descriptor_1b",0,false),
  ("spec_to_descriptor_1c",0,false),
  ("spec_to_descriptor_2b",0,false),
  ("spec_to_descriptor_2c",0,false),
  ("spec_to_descriptor_3b",0,false),
  ("spec_to_descriptor_3c",0,false),
  ("spec_to_descriptor_4b",0,false),
  ("spec_to_descriptor_4c",0,false),
  ("spec_to_descriptor_5b",0,false),
  ("spec_to_descriptor_5c",0,false),
  ("spec_to_descriptor_6b",0,false),
  ("spec_to_descriptor_6c",0,false),
  ("spec_expr_get_value_1",0,false)]
theorem bucket2 : narrowed 2 = rows2 := by decide +kernel

def rows3 : List Row := [
  ("spec_object_has_prop_2",0,true),
  ("spec_object_define_own_prop_array_3l_ii_1",6,false),
  ("spec_object_define_own_prop_array_3l_ii_2",6,false),
  ("spec_from_descriptor_1",1,false),
  ("spec_from_descriptor_2",2,false),
  ("spec_from_descriptor_3",2,false),
  ("spec_from_descriptor_4",2,false),
  ("spec_from_descriptor_5",2,false),
  ("spec_from_descriptor_6",1,false),
  ("spec_args_obj_delete_1",4,true),
  ("spec_args_obj_delete_2",5,false),
  ("spec_args_obj_delete_3",0,false),
  ("spec_object_get_prop_2",2,true),
  ("spec_get_value_ref_b_1",0,false),
  ("spec_get_value_ref_c_1",0,false)]
theorem bucket3 : narrowed 3 = rows3 := by decide +kernel

def rows4 : List Row := [
  ("expr_array_add_length_1",2,false),
  ("expr_array_add_length_2",1,true),
  ("expr_array_add_length_3",1,true),
  ("expr_array_add_length_4",1,false),
  ("spec_object_define_own_prop_array_3l_iii_4",2,false),
  ("spec_call_global_eval_3",0,false),
  ("spec_construct_number_1",0,false),
  ("spec_call_object_seal_3",3,true),
  ("spec_call_object_seal_4",2,false),
  ("spec_call_object_get_own_prop_descriptor_2",1,false),
  ("spec_call_object_proto_is_prototype_of_2_2",0,false),
  ("spec_construct_string_2",0,false),
  ("stat_switch_nodefault_2",0,true),
  ("stat_switch_nodefault_4",0,false),
  ("stat_switch_nodefault_6",1,false),
  ("stat_switch_default_A_2",0,true),
  ("stat_switch_default_A_5",1,false),
  ("stat_switch_default_B_2",0,true),
  ("stat_switch_default_B_4",0,false)]
theorem bucket4 : narrowed 4 = rows4 := by decide +kernel

def rows5 : List Row := [
  ("spec_construct_default_1",2,false),
  ("spec_construct_default_2",1,false),
  ("spec_call_object_proto_prop_is_enumerable_2",1,false),
  ("spec_call_object_proto_prop_is_enumerable_3",0,false),
  ("spec_call_object_proto_prop_is_enumerable_4",0,true)]
theorem bucket5 : narrowed 5 = rows5 := by decide +kernel

def rows6 : List Row := [
  ("expr_binary_op_disequal_1",0,false),
  ("spec_object_define_own_prop_array_branch_3_4",5,true),
  ("spec_env_record_create_set_mutable_binding_1",0,false),
  ("spec_entering_eval_code_2",0,false),
  ("spec_entering_func_code_2",3,false),
  ("spec_entering_func_code_4",0,false),
  ("spec_call_global_is_nan_1",0,false),
  ("spec_call_object_create_2",0,false),
  ("spec_call_object_freeze_3",3,true),
  ("spec_call_object_freeze_5",2,false),
  ("prog_1",0,false),
  ("prog_2",1,false)]
theorem bucket6 : narrowed 6 = rows6 := by decide +kernel

def rows7 : List Row := [
  ("spec_function_proto_bind_3",1,true),
  ("spec_function_proto_bind_6",1,false),
  ("spec_function_proto_bind_7",1,false),
  ("spec_call_array_proto_join",0,false),
  ("spec_call_string_non_empty",0,false),
  ("spec_expr_get_value_conv_1",1,true),
  ("spec_expr_get_value_conv_2",0,false),
  ("spec_string_get_own_prop_1",2,true),
  ("spec_string_get_own_prop_2",2,true),
  ("spec_string_get_own_prop_3",2,false),
  ("spec_string_get_own_prop_5",1,true)]
theorem bucket7 : narrowed 7 = rows7 := by decide +kernel

def rows8 : List Row := [
  ("expr_unary_op_bitwise_not_1",0,true),
  ("expr_binary_op_add_string_1",0,true),
  ("spec_object_define_own_prop_array_branch_4_5_a",2,true),
  ("spec_object_define_own_prop_array_branch_4_5_b",3,false),
  ("spec_binding_inst_arg_obj_1",2,false),
  ("spec_binding_inst_arg_obj_2",2,false),
  ("spec_arguments_object_map_1",5,false),
  ("spec_arguments_object_map_3",8,false),
  ("spec_arguments_object_map_5",9,false),
  ("spec_arguments_object_map_6",9,false),
  ("spec_arguments_object_map_7",8,false),
  ("spec_function_proto_apply_1",3,false),
  ("spec_function_proto_apply_2",3,true),
  ("spec_function_proto_apply_3",2,true),
  ("spec_call_array_proto_pop_1",0,false),
  ("spec_call_array_proto_pop_2",1,false),
  ("spec_call_array_proto_pop_3",1,true)]
theorem bucket8 : narrowed 8 = rows8 := by decide +kernel

def rows9 : List Row := [
  ("spec_function_has_instance_1",1,false),
  ("spec_init_throw_type_error_1",0,false),
  ("spec_call_global_is_finite_1",0,false),
  ("spec_call_object_is_sealed_3",2,true),
  ("spec_call_object_is_frozen_3",2,true),
  ("spec_call_array_new_single_3",2,true),
  ("spec_call_array_proto_join_1",1,false),
  ("spec_call_array_proto_join_2",1,true),
  ("spec_call_array_proto_join_4",2,false),
  ("spec_call_array_proto_join_5",3,true),
  ("spec_call_array_proto_push_1",0,false),
  ("spec_call_array_proto_push_2",2,false),
  ("spec_call_array_proto_push_3",2,true),
  ("spec_call_array_proto_push_6",1,false),
  ("stat_if_1",0,true),
  ("spec_args_obj_get_own_prop_1",2,true),
  ("spec_args_obj_get_own_prop_2",4,true),
  ("spec_args_obj_get_own_prop_3",1,false)]
theorem bucket9 : narrowed 9 = rows9 := by decide +kernel

def rows10 : List Row := [
  ("expr_new_1",0,true),
  ("expr_new_2",1,true),
  ("spec_object_define_own_prop_2",4,true),
  ("spec_binding_inst_var_decls_1",5,false),
  ("spec_binding_inst_var_decls_2",4,false),
  ("stat_for_1",1,true),
  ("stat_for_3",3,true),
  ("stat_for_5",3,false),
  ("stat_for_9",4,true),
  ("stat_try_1",0,false),
  ("stat_try_2",0,false),
  ("stat_try_3",0,false),
  ("stat_try_5",1,false)]
theorem bucket10 : narrowed 10 = rows10 := by decide +kernel

def rows11 : List Row := [
  ("expr_call_1",0,false),
  ("expr_call_2",3,true),
  ("expr_call_3",3,true),
  ("expr_call_5",3,false),
  ("spec_create_arguments_object_1",6,false),
  ("spec_create_arguments_object_2",3,false),
  ("spec_create_arguments_object_3",3,false),
  ("spec_create_arguments_object_4",1,false),
  ("spec_call_object_define_prop_2",1,false),
  ("spec_call_object_define_prop_3",2,true),
  ("spec_call_object_define_prop_4",1,false),
  ("stat_expr_1",0,true),
  ("stat_with_1",1,true)]
theorem bucket11 : narrowed 11 = rows11 := by decide +kernel

def rows12 : List Row := [
  ("expr_array_0",0,false),
  ("spec_equal_4",1,false),
  ("spec_object_default_value_sub_2",1,false),
  ("spec_object_default_value_sub_3",0,false),
  ("spec_args_obj_define_own_prop_1",5,true),
  ("spec_args_obj_define_own_prop_2",6,false),
  ("spec_args_obj_define_own_prop_3",5,false),
  ("spec_args_obj_define_own_prop_5",0,false),
  ("spec_error_1",0,false),
  ("spec_creating_function_object_1",2,false),
  ("spec_creating_function_object_2",2,false),
  ("spec_creating_function_object_3",1,false),
  ("spec_creating_function_object_4",1,false),
  ("spec_call_object_define_props_2",0,false),
  ("spec_call_object_define_props_4",0,false),
  ("spec_call_object_define_props_5",5,true),
  ("spec_call_object_define_props_7",0,false),
  ("spec_call_array_proto_to_string",0,false),
  ("spec_returns",0,false),
  ("stat_block_1",0,false),
  ("stat_block_2",1,false),
  ("stat_label_1",1,false),
  ("stat_while_2",4,true),
  ("stat_while_3",4,false),
  ("stat_throw_1",0,true),
  ("javascript_1",0,false)]
theorem bucket12 : narrowed 12 = rows12 := by decide +kernel

def rows13 : List Row := [
  ("expr_object_0",0,false),
  ("expr_object_5",2,false),
  ("expr_access_1",0,true),
  ("expr_access_2",1,true),
  ("expr_access_3",1,false),
  ("expr_access_4",1,false),
  ("expr_delete_1",0,false),
  ("expr_delete_3",1,false),
  ("expr_typeof_1",0,false),
  ("expr_typeof_2",0,true),
  ("expr_assign_1",0,false),
  ("expr_assign_2",1,true),
  ("expr_assign_3",3,true),
  ("expr_assign_4",1,true),
  ("expr_assign_5",1,false),
  ("spec_call_bool_proto_to_string_1",0,false),
  ("stat_return_1",0,true),
  ("stat_switch_1",0,true),
  ("stat_switch_2",0,false)]
theorem bucket13 : narrowed 13 = rows13 := by decide +kernel

def rows14 : List Row := [
  ("expr_array_3_1",1,true),
  ("expr_array_3_2",2,false),
  ("expr_array_3_3",2,true),
  ("expr_array_3_4",2,false),
  ("expr_array_3_5",1,false),
  ("expr_prepost_1",1,false),
  ("expr_prepost_2",2,true),
  ("expr_prepost_3",2,false),
  ("expr_prepost_4",1,false),
  ("expr_lazy_op_1",1,true),
  ("expr_lazy_op_2",2,false),
  ("expr_assign_3'",1,false),
  ("spec_binding_inst_formal_params_1",6,false),
  ("spec_binding_inst_formal_params_2",6,false),
  ("spec_binding_inst_formal_params_4",4,false),
  ("spec_call_array_proto_to_string_1",1,false),
  ("spec_call_error_proto_to_string_2",1,false),
  ("spec_call_error_proto_to_string_3",1,false),
  ("spec_call_error_proto_to_string_4",2,false),
  ("spec_call_error_proto_to_string_5",2,false),
  ("spec_call_error_proto_to_string_6",2,false),
  ("stat_for_var_1",0,false),
  ("spec_function_proto_bind_length_2",1,false),
  ("spec_function_proto_bind_length_3",0,true)]
theorem bucket14 : narrowed 14 = rows14 := by decide +kernel

def rows15 : List Row := [
  ("expr_function_1",5,false),
  ("expr_function_2",2,false),
  ("expr_function_3",1,false),
  ("expr_unary_op_1",1,true),
  ("expr_shift_op_1",1,true),
  ("expr_shift_op_2",2,true),
  ("spec_binding_inst_function_decls_1",5,false),
  ("spec_binding_inst_function_decls_2",6,false),
  ("spec_binding_inst_function_decls_3",5,true),
  ("spec_binding_inst_function_decls_4",6,false),
  ("spec_binding_inst_function_decls_6",4,false),
  ("spec_call_object_proto_to_string_2",0,false),
  ("spec_call_number_proto_to_string_2",1,false),
  ("stat_var_decl_1",0,false),
  ("stat_do_while_2",4,false),
  ("stat_do_while_7",4,true),
  ("spec_to_int32_1",0,false),
  ("spec_call_array_proto_join_vtsfj_1",1,false),
  ("spec_call_array_proto_join_vtsfj_2",1,false),
  ("spec_call_array_proto_join_vtsfj_3",0,false)]
theorem bucket15 : narrowed 15 = rows15 := by decide +kernel

def rows16 : List Row := [
  ("expr_binary_op_1",1,true),
  ("expr_binary_op_2",2,true),
  ("expr_lazy_op_2_1",0,true),
  ("spec_to_number_1",0,false),
  ("spec_to_string_1",0,false),
  ("spec_object_define_own_prop_array_2",4,true),
  ("spec_env_record_get_binding_value_2",3,false),
  ("spec_call_array_proto_pop_3_empty_2",0,false),
  ("spec_to_uint32_1",0,false),
  ("spec_list_expr_2",1,true)]
theorem bucket16 : narrowed 16 = rows16 := by decide +kernel

def rows17 : List Row := [
  ("expr_identifier_1",0,true),
  ("expr_object_3_val",2,true),
  ("expr_object_3_get",2,false),
  ("expr_object_3_set",2,false),
  ("expr_bitwise_op_1",1,true),
  ("expr_bitwise_op_2",2,true),
  ("spec_to_integer_1",0,false),
  ("spec_object_get_2",1,true),
  ("spec_object_put_2",5,false),
  ("spec_object_put_3",5,true),
  ("spec_object_put_4",5,true),
  ("spec_object_put_5",0,false),
  ("spec_object_define_own_prop_array_4b",2,true),
  ("spec_object_define_own_prop_array_4c",6,false),
  ("spec_object_define_own_prop_array_3c",2,true),
  ("spec_new_object_1",0,false),
  ("spec_error_spec_1",0,false),
  ("spec_function_proto_apply_get_args_1",3,false),
  ("spec_function_proto_apply_get_args_2",3,false),
  ("spec_function_proto_apply_get_args_3",1,true)]
theorem bucket17 : narrowed 17 = rows17 := by decide +kernel

def rows18 : List Row := [
  ("expr_conditional_1",0,true),
  ("expr_conditional_2",0,true),
  ("expr_puremath_op_1",1,true),
  ("spec_build_error_2",1,false),
  ("spec_creating_function_object_proto_1",1,false),
  ("spec_creating_function_object_proto_2",2,false),
  ("spec_call_object_proto_has_own_prop_1",0,false),
  ("spec_call_object_proto_has_own_prop_2",0,false),
  ("spec_call_object_proto_has_own_prop_3",0,true),
  ("spec_call_array_proto_join_elements_2",5,true),
  ("spec_lexical_env_get_identifier_ref_2",4,false)]
theorem bucket18 : narrowed 18 = rows18 := by decide +kernel

end JsProof.JSCert.Typed.Reach
