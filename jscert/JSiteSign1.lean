import JSiteDomain
namespace JsProof.JSCert.Typed.SiteModel
open Concrete Total
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem checked8 {k ts s} (h : Sign8 k ts s) : Checked k ts s := by
  cases h with
  | lit8 => exact excluded r8 (by decide)
  | lit9 => exact excluded r9 (by decide)
  | lit10 => exact excluded r10 (by decide)
  | lit11 => exact excluded r11 (by decide)
  | lit12 => exact excluded r12 (by decide)
  | lit13 => exact excluded r13 (by decide)
  | lit14 => exact excluded r14 (by decide)
  | lit15 => exact excluded r15 (by decide)
  | lit16 => exact excluded r16 (by decide)
  | lit17 => exact excluded r17 (by decide)
  | lit18 => exact excluded r18 (by decide)
  | lit19 => exact excluded r19 (by decide)
  | lit20 => exact excluded r20 (by decide)
  | lit21 => exact excluded r21 (by decide)
  | lit22 => exact excluded r22 (by decide)
  | lit23 => exact excluded r23 (by decide)
  | lit24 => exact excluded r24 (by decide)
  | lit25 => exact excluded r25 (by decide)
  | lit26 => exact excluded r26 (by decide)
  | lit27 => exact excluded r27 (by decide)
  | lit28 => exact excluded r28 (by decide)
  | lit29 => exact excluded r29 (by decide)
  | lit30 => exact excluded r30 (by decide)
  | lit31 => exact excluded r31 (by decide)
  | lit32 => exact excluded r32 (by decide)
  | lit33 => exact excluded r33 (by decide)
  | lit34 => exact excluded r34 (by decide)
  | lit35 => exact excluded r35 (by decide)
  | attributes_accessor_of_1 => exact excluded r89 (by decide)
  | attributes_data_of_1 => exact excluded r100 (by decide)
  | binary_op_add_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | binary_op_coma_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
theorem checked9 {k ts s} (h : Sign9 k ts s) : Checked k ts s := by
  cases h with
  | binary_op_disequal_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | binary_op_equal_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | binary_op_in_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | binary_op_instanceof_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | binary_op_strict_disequal_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | binary_op_strict_equal_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | builtin_can_put_default_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | builtin_default_value_default_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | builtin_define_own_prop_args_obj_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | builtin_define_own_prop_array_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | builtin_define_own_prop_default_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | builtin_delete_args_obj_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | builtin_delete_default_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | builtin_get_args_obj_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | builtin_get_default_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | builtin_get_function_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | builtin_get_own_prop_args_obj_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | builtin_get_own_prop_default_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | builtin_get_own_prop_string_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | builtin_get_prop_default_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | builtin_has_instance_after_bind_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | builtin_has_instance_function_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | builtin_has_prop_default_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | builtin_put_default_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | call_after_bind_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | call_default_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | call_prealloc_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | codetype_eval_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | codetype_func_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | codetype_global_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | construct_after_bind_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | construct_default_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
theorem checked10 {k ts s} (h : Sign10 k ts s) : Checked k ts s := by
  cases h with
  | construct_prealloc_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | element_func_decl_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | element_stat_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | env_record_decl_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | env_record_object_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_access_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_access_1_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_access_2_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_access_3_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_access_4_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_array_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_array_0_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_array_1_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_array_2_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_array_3_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_array_3_1_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_array_3_2_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_array_3_3_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_array_3_4_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_array_3_5_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_array_add_length_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_array_add_length_0_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_array_add_length_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_array_add_length_2_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_array_add_length_3_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_array_add_length_4_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_assign_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_assign_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_assign_2_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_assign_3_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_assign_3'_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_assign_4_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
theorem checked11 {k ts s} (h : Sign11 k ts s) : Checked k ts s := by
  cases h with
  | expr_assign_5_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_binary_op_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_binary_op_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_binary_op_2_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_binary_op_3_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_binary_op_add_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_binary_op_add_string_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_binary_op_disequal_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_binary_op_in_1_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_bitwise_op_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_bitwise_op_2_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_call_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_call_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_call_2_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_call_3_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_call_4_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_call_5_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_conditional_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_conditional_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_conditional_2_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_delete_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_delete_2_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_delete_3_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_delete_4_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_function_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_function_1_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_function_2_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_function_3_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_identifier_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_identifier_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_inequality_op_1_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_inequality_op_2_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
theorem checked12 {k ts s} (h : Sign12 k ts s) : Checked k ts s := by
  cases h with
  | expr_lazy_op_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_lazy_op_2_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_lazy_op_2_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_literal_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_member_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_new_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_new_1_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_new_2_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_object_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_object_0_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_object_1_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_object_2_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_object_3_get_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_object_3_set_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_object_3_val_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_object_4_4 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_object_5_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_prepost_1_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_prepost_2_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_prepost_3_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_prepost_4_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_puremath_op_1_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_shift_op_1_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_shift_op_2_3 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_this_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_typeof_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_typeof_2_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_unary_op_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_unary_op_1_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_unary_op_2_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_unary_op_bitwise_not_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | expr_unary_op_neg_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
theorem checked13 {k ts s} (h : Sign13 k ts s) : Checked k ts s := by
  cases h with
  | expr_unary_op_not_1_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | full_descriptor_some_1 => exact excluded r287 (by decide)
  | full_descriptor_undef_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | funcbody_intro_2 => exact fun _ => ⟨rfl,trivial,fun _ h => ⟨rfl,h⟩⟩
  | javascript_1_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | label_string_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | literal_string_1 => exact fun _ => ⟨rfl,trivial,fun _ h => Or.inr h⟩
  | mutability_deletable_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | mutability_immutable_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | mutability_uninitialized_immutable_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | native_error_range_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | native_error_ref_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | native_error_syntax_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | native_error_type_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | out_ter_2 => exact excluded r379 (by decide)
  | prealloc_array_0 => exact excluded r382 (by decide)
  | prealloc_array_is_array_0 => exact excluded r383 (by decide)
  | prealloc_array_proto_0 => exact excluded r384 (by decide)
  | prealloc_array_proto_join_0 => exact excluded r385 (by decide)
  | prealloc_array_proto_pop_0 => exact excluded r386 (by decide)
  | prealloc_array_proto_push_0 => exact excluded r387 (by decide)
  | prealloc_array_proto_to_string_0 => exact excluded r388 (by decide)
  | prealloc_bool_0 => exact excluded r389 (by decide)
  | prealloc_bool_proto_0 => exact excluded r390 (by decide)
  | prealloc_bool_proto_to_string_0 => exact excluded r391 (by decide)
  | prealloc_bool_proto_value_of_0 => exact excluded r392 (by decide)
  | prealloc_error_0 => exact excluded r393 (by decide)
  | prealloc_error_proto_0 => exact excluded r394 (by decide)
  | prealloc_error_proto_to_string_0 => exact excluded r395 (by decide)
  | prealloc_function_proto_0 => exact excluded r396 (by decide)
  | prealloc_function_proto_apply_0 => exact excluded r397 (by decide)
  | prealloc_function_proto_bind_0 => exact excluded r398 (by decide)
theorem checked14 {k ts s} (h : Sign14 k ts s) : Checked k ts s := by
  cases h with
  | prealloc_function_proto_call_0 => exact excluded r399 (by decide)
  | prealloc_function_proto_to_string_0 => exact excluded r400 (by decide)
  | prealloc_global_0 => exact excluded r401 (by decide)
  | prealloc_global_eval_0 => exact excluded r402 (by decide)
  | prealloc_global_is_finite_0 => exact excluded r403 (by decide)
  | prealloc_global_is_nan_0 => exact excluded r404 (by decide)
  | prealloc_native_error_1 => exact excluded r405 (by decide)
  | prealloc_native_error_proto_1 => exact excluded r406 (by decide)
  | prealloc_number_0 => exact excluded r407 (by decide)
  | prealloc_number_proto_0 => exact excluded r408 (by decide)
  | prealloc_number_proto_value_of_0 => exact excluded r409 (by decide)
  | prealloc_object_0 => exact excluded r410 (by decide)
  | prealloc_object_create_0 => exact excluded r411 (by decide)
  | prealloc_object_define_prop_0 => exact excluded r412 (by decide)
  | prealloc_object_define_props_0 => exact excluded r413 (by decide)
  | prealloc_object_freeze_0 => exact excluded r414 (by decide)
  | prealloc_object_get_own_prop_descriptor_0 => exact excluded r415 (by decide)
  | prealloc_object_get_proto_of_0 => exact excluded r416 (by decide)
  | prealloc_object_is_extensible_0 => exact excluded r417 (by decide)
  | prealloc_object_is_frozen_0 => exact excluded r418 (by decide)
  | prealloc_object_is_sealed_0 => exact excluded r419 (by decide)
  | prealloc_object_prevent_extensions_0 => exact excluded r420 (by decide)
  | prealloc_object_proto_0 => exact excluded r421 (by decide)
  | prealloc_object_proto_has_own_prop_0 => exact excluded r422 (by decide)
  | prealloc_object_proto_is_prototype_of_0 => exact excluded r423 (by decide)
  | prealloc_object_proto_prop_is_enumerable_0 => exact excluded r424 (by decide)
  | prealloc_object_proto_to_string_0 => exact excluded r425 (by decide)
  | prealloc_object_proto_value_of_0 => exact excluded r426 (by decide)
  | prealloc_object_seal_0 => exact excluded r427 (by decide)
  | prealloc_string_0 => exact excluded r428 (by decide)
  | prealloc_string_proto_0 => exact excluded r429 (by decide)
  | prealloc_string_proto_to_string_0 => exact excluded r430 (by decide)
theorem checked15 {k ts s} (h : Sign15 k ts s) : Checked k ts s := by
  cases h with
  | prealloc_string_proto_value_of_0 => exact excluded r431 (by decide)
  | prealloc_throw_type_error_0 => exact excluded r432 (by decide)
  | preftype_number_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | preftype_string_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | prim_bool_1 => exact excluded r437 (by decide)
  | prim_null_0 => exact excluded r438 (by decide)
  | prim_number_1 => exact excluded r439 (by decide)
  | prim_string_1 => exact excluded r440 (by decide)
  | prim_undef_0 => exact excluded r441 (by decide)
  | prog_1_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | prog_2_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | prog_intro_2 => exact fun _ => ⟨rfl,trivial,fun _ h => ⟨rfl,h⟩⟩
  | propbody_get_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | propbody_set_2 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | propbody_val_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | ref_base_type_env_loc_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | ref_base_type_value_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | restype_break_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | restype_continue_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | restype_normal_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | restype_throw_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | resvalue_empty_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | resvalue_ref_1 => exact excluded r484 (by decide)
  | resvalue_value_1 => exact excluded r485 (by decide)
  | spec_args_obj_define_own_prop_1_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_args_obj_define_own_prop_2_7 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_args_obj_define_own_prop_3_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_args_obj_define_own_prop_4_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_args_obj_define_own_prop_5_1 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_args_obj_define_own_prop_6_0 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_args_obj_delete_1_5 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
  | spec_args_obj_delete_2_6 => exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩
end JsProof.JSCert.Typed.SiteModel
