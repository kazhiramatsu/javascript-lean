import JSiteBase
import JProofSyntaxOps

namespace JsProof.JSCert.Typed.Total.Site
open Concrete Objects Values
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
theorem closed_0001 : Safe (@F.state_initial_0) :=
  (safe (@F.state_initial_0) (@total_state_initial_0).2)
theorem closed_0002 : Safe (@F.strictness_false_0) :=
  (safe (@F.strictness_false_0) (@total_strictness_false_0).2)
theorem closed_0003 : Safe (@F.codetype_global_0) :=
  (safe (@F.codetype_global_0) (@total_codetype_global_0).2)
theorem closed_0004 : Safe (@F.None_0 .t_object_loc) :=
  (safe (@F.None_0 .t_object_loc) (@total_None_0 .t_object_loc).2)
theorem closed_0005 : Safe (@F.nil_0 .t_value) :=
  (safe (@F.nil_0 .t_value) (@total_nil_0 .t_value).2)
theorem closed_0006 : Safe (@F.nil_0 .t_element) :=
  (safe (@F.nil_0 .t_element) (@total_nil_0 .t_element).2)
theorem closed_0007 : Safe (@F.resvalue_empty_0) :=
  (safe (@F.resvalue_empty_0) (@total_resvalue_empty_0).2)
theorem closed_0008 : Safe (@F.res_normal_1 (@F.resvalue_empty_0)) :=
  (safe (@F.res_normal_1 (@F.resvalue_empty_0)) (@total_res_normal_1 (@F.resvalue_empty_0) (@total_resvalue_empty_0).2).2)
theorem closed_0009 : Safe (@F.stat_block_1 (@F.nil_0 .t_stat)) :=
  (safe (@F.stat_block_1 (@F.nil_0 .t_stat)) (@total_stat_block_1 (@F.nil_0 .t_stat) (@total_nil_0 .t_stat).2).2)
theorem closed_0010 : Safe (@F.nil_0 .t_stat) :=
  (safe (@F.nil_0 .t_stat) (@total_nil_0 .t_stat).2)
theorem closed_0011 : Safe (@F.restype_throw_0) :=
  (safe (@F.restype_throw_0) (@total_restype_throw_0).2)
theorem closed_0012 : Safe (@F.stat_var_decl_1 (@F.nil_0 (.pair .t_string (.opt .t_expr)))) :=
  (safe (@F.stat_var_decl_1 (@F.nil_0 (.pair .t_string (.opt .t_expr)))) (@total_stat_var_decl_1 (@F.nil_0 (.pair .t_string (.opt .t_expr))) (@total_nil_0 (.pair .t_string (.opt .t_expr))).2).2)
theorem closed_0013 : Safe (@F.nil_0 (.pair .t_string (.opt .t_expr))) :=
  (safe (@F.nil_0 (.pair .t_string (.opt .t_expr))) (@total_nil_0 (.pair .t_string (.opt .t_expr))).2)
theorem closed_0014 : Safe (@F.res_empty_0) :=
  (safe (@F.res_empty_0) (@total_res_empty_0).2)
theorem closed_0015 : Safe (@F.None_0 .t_expr) :=
  (safe (@F.None_0 .t_expr) (@total_None_0 .t_expr).2)
theorem closed_0016 : Safe (@F.spec_to_boolean_0) :=
  (safe (@F.spec_to_boolean_0) (@total_spec_to_boolean_0).2)
theorem closed_0017 : Safe (@F.true_0) :=
  (safe (@F.true_0) (@total_true_0).2)
theorem closed_0018 : Safe (@F.prim_bool_1 (@F.true_0)) :=
  (safe (@F.prim_bool_1 (@F.true_0)) (@total_prim_bool_1 (@F.true_0) (@total_true_0).2).2)
theorem closed_0019 : Safe (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) :=
  (safe (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (@total_value_prim_1 (@F.prim_bool_1 (@F.true_0)) (@total_prim_bool_1 (@F.true_0) (@total_true_0).2).2).2)
theorem closed_0020 : Safe (@F.false_0) :=
  (safe (@F.false_0) (@total_false_0).2)
theorem closed_0021 : Safe (@F.prim_bool_1 (@F.false_0)) :=
  (safe (@F.prim_bool_1 (@F.false_0)) (@total_prim_bool_1 (@F.false_0) (@total_false_0).2).2)
theorem closed_0022 : Safe (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) :=
  (safe (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (@total_value_prim_1 (@F.prim_bool_1 (@F.false_0)) (@total_prim_bool_1 (@F.false_0) (@total_false_0).2).2).2)
theorem closed_0023 : Safe (@F.None_0 .t_stat) :=
  (safe (@F.None_0 .t_stat) (@total_None_0 .t_stat).2)
theorem closed_0024 : Safe (@F.restype_continue_0) :=
  (safe (@F.restype_continue_0) (@total_restype_continue_0).2)
theorem closed_0025 : Safe (@F.restype_break_0) :=
  (safe (@F.restype_break_0) (@total_restype_break_0).2)
theorem closed_0026 : Safe (@F.restype_normal_0) :=
  (safe (@F.restype_normal_0) (@total_restype_normal_0).2)
theorem closed_0027 : Safe (@F.stat_return_1 (@F.None_0 .t_expr)) :=
  (safe (@F.stat_return_1 (@F.None_0 .t_expr)) (@total_stat_return_1 (@F.None_0 .t_expr) (@total_None_0 .t_expr).2).2)
theorem closed_0028 : Safe (@F.res_return_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) :=
  (safe (@F.res_return_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) (@total_res_return_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2)
theorem closed_0029 : Safe (@F.undef_0) :=
  (safe (@F.undef_0) (@total_undef_0).2)
theorem closed_0030 : Safe (@F.value_prim_1 (@F.undef_0)) :=
  (safe (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2)
theorem closed_0031 : Safe (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) :=
  (safe (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2)
theorem closed_0032 : Safe (@F.spec_to_object_0) :=
  (safe (@F.spec_to_object_0) (@total_spec_to_object_0).2)
theorem closed_0033 : Safe (@F.provide_this_true_0) :=
  (safe (@F.provide_this_true_0) (@total_provide_this_true_0).2)
theorem closed_0034 : Safe (@F.nil_0 .t_switchclause) :=
  (safe (@F.nil_0 .t_switchclause) (@total_nil_0 .t_switchclause).2)
theorem closed_0035 : Safe (@F.None_0 (.pair .t_string .t_stat)) :=
  (safe (@F.None_0 (.pair .t_string .t_stat)) (@total_None_0 (.pair .t_string .t_stat)).2)
theorem closed_0036 : Safe (@F.None_0 .t_bool) :=
  (safe (@F.None_0 .t_bool) (@total_None_0 .t_bool).2)
theorem closed_0037 : Safe (@F.throw_irrelevant_0) :=
  (safe (@F.throw_irrelevant_0) (@total_throw_irrelevant_0).2)
theorem closed_0038 : Safe (@F.stat_debugger_0) :=
  (safe (@F.stat_debugger_0) (@total_stat_debugger_0).2)
theorem closed_0039 : Safe (@F.expr_this_0) :=
  (safe (@F.expr_this_0) (@total_expr_this_0).2)
theorem closed_0040 : Safe (@F.spec_construct_prealloc_2 (@F.prealloc_array_0) (@F.nil_0 .t_value)) :=
  (safe (@F.spec_construct_prealloc_2 (@F.prealloc_array_0) (@F.nil_0 .t_value)) (@total_spec_construct_prealloc_2 (@F.prealloc_array_0) (@F.nil_0 .t_value) (@total_prealloc_array_0).2 (@total_nil_0 .t_value).2).2)
theorem closed_0041 : Safe (@F.prealloc_array_0) :=
  (safe (@F.prealloc_array_0) (@total_prealloc_array_0).2)
theorem closed_0042 : Safe (@F.nil_0 (.opt .t_expr)) :=
  (safe (@F.nil_0 (.opt .t_expr)) (@total_nil_0 (.opt .t_expr)).2)
theorem closed_0043 : Safe (@F.eqSection_1 (.opt .t_expr) (@F.None_0 .t_expr)) :=
  (safe (@F.eqSection_1 (.opt .t_expr) (@F.None_0 .t_expr)) (@total_eqSection_1 (.opt .t_expr) (@F.None_0 .t_expr) (@total_None_0 .t_expr).2).2)
theorem closed_0044 : Safe (@F.sym44) :=
  (safe (@F.sym44) (@total_sym44).2)
theorem closed_0045 : Safe (@F.lit27) :=
  (safe (@F.lit27) (@total_lit27).2)
theorem closed_0046 : Safe (@F.throw_false_0) :=
  (safe (@F.throw_false_0) (@total_throw_false_0).2)
theorem closed_0047 : Safe (@F.spec_construct_prealloc_2 (@F.prealloc_object_0) (@F.nil_0 .t_value)) :=
  (safe (@F.spec_construct_prealloc_2 (@F.prealloc_object_0) (@F.nil_0 .t_value)) (@total_spec_construct_prealloc_2 (@F.prealloc_object_0) (@F.nil_0 .t_value) (@total_prealloc_object_0).2 (@total_nil_0 .t_value).2).2)
theorem closed_0048 : Safe (@F.prealloc_object_0) :=
  (safe (@F.prealloc_object_0) (@total_prealloc_object_0).2)
theorem closed_0049 : Safe (@F.nil_0 (.pair .t_propname .t_propbody)) :=
  (safe (@F.nil_0 (.pair .t_propname .t_propbody)) (@total_nil_0 (.pair .t_propname .t_propbody)).2)
theorem closed_0050 : Safe (@F.nil_0 .t_string) :=
  (safe (@F.nil_0 .t_string) (@total_nil_0 .t_string).2)
theorem closed_0051 : Safe (@F.None_0 .t_value) :=
  (safe (@F.None_0 .t_value) (@total_None_0 .t_value).2)
theorem closed_0052 : Safe (@F.Some_1 .t_bool (@F.true_0)) :=
  (safe (@F.Some_1 .t_bool (@F.true_0)) (@total_Some_1 .t_bool (@F.true_0) (@total_true_0).2).2)
theorem closed_0053 : Safe (@F.type_object_0) :=
  (safe (@F.type_object_0) (@total_type_object_0).2)
theorem closed_0054 : Safe (@F.spec_error_1 (@F.native_error_type_0)) :=
  (safe (@F.spec_error_1 (@F.native_error_type_0)) (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2)
theorem closed_0055 : Safe (@F.native_error_type_0) :=
  (safe (@F.native_error_type_0) (@total_native_error_type_0).2)
theorem closed_0056 : Safe (@F.object_construct__0) :=
  (safe (@F.object_construct__0) (@total_object_construct__0).2)
theorem closed_0057 : Safe (@F.None_0 .t_construct) :=
  (safe (@F.None_0 .t_construct) (@total_None_0 .t_construct).2)
theorem closed_0058 : Safe (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) :=
  (safe (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2)
theorem closed_0059 : Safe (@F.prealloc_global_eval_0) :=
  (safe (@F.prealloc_global_eval_0) (@total_prealloc_global_eval_0).2)
theorem closed_0060 : Safe (@F.None_0 .t_string) :=
  (safe (@F.None_0 .t_string) (@total_None_0 .t_string).2)
theorem closed_0061 : Safe (@F.unary_op_delete_0) :=
  (safe (@F.unary_op_delete_0) (@total_unary_op_delete_0).2)
theorem closed_0062 : Safe (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) :=
  (safe (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (@total_value_prim_1 (@F.prim_bool_1 (@F.true_0)) (@total_prim_bool_1 (@F.true_0) (@total_true_0).2).2).2).2)
theorem closed_0063 : Safe (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) :=
  (safe (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (@total_value_prim_1 (@F.prim_bool_1 (@F.true_0)) (@total_prim_bool_1 (@F.true_0) (@total_true_0).2).2).2).2).2)
theorem closed_0064 : Safe (@F.spec_error_1 (@F.native_error_syntax_0)) :=
  (safe (@F.spec_error_1 (@F.native_error_syntax_0)) (@total_spec_error_1 (@F.native_error_syntax_0) (@total_native_error_syntax_0).2).2)
theorem closed_0065 : Safe (@F.native_error_syntax_0) :=
  (safe (@F.native_error_syntax_0) (@total_native_error_syntax_0).2)
theorem closed_0066 : Safe (@F.unary_op_void_0) :=
  (safe (@F.unary_op_void_0) (@total_unary_op_void_0).2)
theorem closed_0067 : Safe (@F.unary_op_typeof_0) :=
  (safe (@F.unary_op_typeof_0) (@total_unary_op_typeof_0).2)
theorem closed_0068 : Safe (@F.lit33) :=
  (safe (@F.lit33) (@total_lit33).2)
theorem closed_0069 : Safe (@F.prim_string_1 (@F.lit33)) :=
  (safe (@F.prim_string_1 (@F.lit33)) (@total_prim_string_1 (@F.lit33) (@total_lit33).2).2)
theorem closed_0070 : Safe (@F.value_prim_1 (@F.prim_string_1 (@F.lit33))) :=
  (safe (@F.value_prim_1 (@F.prim_string_1 (@F.lit33))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit33)) (@total_prim_string_1 (@F.lit33) (@total_lit33).2).2).2)
theorem closed_0071 : Safe (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit33)))) :=
  (safe (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit33)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit33))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit33)) (@total_prim_string_1 (@F.lit33) (@total_lit33).2).2).2).2)
theorem closed_0072 : Safe (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit33))))) :=
  (safe (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit33))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit33)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit33))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit33)) (@total_prim_string_1 (@F.lit33) (@total_lit33).2).2).2).2).2)
theorem closed_0073 : Safe (@F.unary_op_add_0) :=
  (safe (@F.unary_op_add_0) (@total_unary_op_add_0).2)
theorem closed_0074 : Safe (@F.unary_op_neg_0) :=
  (safe (@F.unary_op_neg_0) (@total_unary_op_neg_0).2)
theorem closed_0075 : Safe (@F.unary_op_bitwise_not_0) :=
  (safe (@F.unary_op_bitwise_not_0) (@total_unary_op_bitwise_not_0).2)
theorem closed_0076 : Safe (@F.unary_op_not_0) :=
  (safe (@F.unary_op_not_0) (@total_unary_op_not_0).2)
theorem closed_0077 : Safe (@F.binary_op_add_0) :=
  (safe (@F.binary_op_add_0) (@total_binary_op_add_0).2)
theorem closed_0078 : Safe (@F.type_string_0) :=
  (safe (@F.type_string_0) (@total_type_string_0).2)
theorem closed_0079 : Safe (@F.JsNumber_add_0) :=
  (safe (@F.JsNumber_add_0) (@total_JsNumber_add_0).2)
theorem closed_0080 : Safe (@F.spec_to_uint32_0) :=
  (safe (@F.spec_to_uint32_0) (@total_spec_to_uint32_0).2)
theorem closed_0081 : Safe (@F.spec_to_int32_0) :=
  (safe (@F.spec_to_int32_0) (@total_spec_to_int32_0).2)
theorem closed_0082 : Safe (@F.prim_undef_0) :=
  (safe (@F.prim_undef_0) (@total_prim_undef_0).2)
theorem closed_0083 : Safe (@F.binary_op_instanceof_0) :=
  (safe (@F.binary_op_instanceof_0) (@total_binary_op_instanceof_0).2)
theorem closed_0084 : Safe (@F.object_has_instance__0) :=
  (safe (@F.object_has_instance__0) (@total_object_has_instance__0).2)
theorem closed_0085 : Safe (@F.None_0 .t_builtin_has_instance) :=
  (safe (@F.None_0 .t_builtin_has_instance) (@total_None_0 .t_builtin_has_instance).2)
theorem closed_0086 : Safe (@F.binary_op_in_0) :=
  (safe (@F.binary_op_in_0) (@total_binary_op_in_0).2)
theorem closed_0087 : Safe (@F.binary_op_equal_0) :=
  (safe (@F.binary_op_equal_0) (@total_binary_op_equal_0).2)
theorem closed_0088 : Safe (@F.binary_op_disequal_0) :=
  (safe (@F.binary_op_disequal_0) (@total_binary_op_disequal_0).2)
theorem closed_0089 : Safe (@F.type_null_0) :=
  (safe (@F.type_null_0) (@total_type_null_0).2)
theorem closed_0090 : Safe (@F.type_undef_0) :=
  (safe (@F.type_undef_0) (@total_type_undef_0).2)
theorem closed_0091 : Safe (@F.spec_equal_2_1 (@F.true_0)) :=
  (safe (@F.spec_equal_2_1 (@F.true_0)) (@total_spec_equal_2_1 (@F.true_0) (@total_true_0).2).2)
theorem closed_0092 : Safe (@F.type_number_0) :=
  (safe (@F.type_number_0) (@total_type_number_0).2)
theorem closed_0093 : Safe (@F.spec_to_number_0) :=
  (safe (@F.spec_to_number_0) (@total_spec_to_number_0).2)
theorem closed_0094 : Safe (@F.type_bool_0) :=
  (safe (@F.type_bool_0) (@total_type_bool_0).2)
theorem closed_0095 : Safe (@F.spec_to_primitive_auto_0) :=
  (safe (@F.spec_to_primitive_auto_0) (@total_spec_to_primitive_auto_0).2)
theorem closed_0096 : Safe (@F.spec_equal_2_1 (@F.false_0)) :=
  (safe (@F.spec_equal_2_1 (@F.false_0)) (@total_spec_equal_2_1 (@F.false_0) (@total_false_0).2).2)
theorem closed_0097 : Safe (@F.binary_op_strict_equal_0) :=
  (safe (@F.binary_op_strict_equal_0) (@total_binary_op_strict_equal_0).2)
theorem closed_0098 : Safe (@F.binary_op_strict_disequal_0) :=
  (safe (@F.binary_op_strict_disequal_0) (@total_binary_op_strict_disequal_0).2)
theorem closed_0099 : Safe (@F.None_0 .t_binary_op) :=
  (safe (@F.None_0 .t_binary_op) (@total_None_0 .t_binary_op).2)
theorem closed_0100 : Safe (@F.binary_op_coma_0) :=
  (safe (@F.binary_op_coma_0) (@total_binary_op_coma_0).2)
theorem closed_0102 : Safe (@F.prealloc_bool_proto_0) :=
  (safe (@F.prealloc_bool_proto_0) (@total_prealloc_bool_proto_0).2)
theorem closed_0103 : Safe (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) :=
  (safe (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2)
theorem closed_0104 : Safe (@F.lit8) :=
  (safe (@F.lit8) (@total_lit8).2)
theorem closed_0106 : Safe (@F.prealloc_number_proto_0) :=
  (safe (@F.prealloc_number_proto_0) (@total_prealloc_number_proto_0).2)
theorem closed_0107 : Safe (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) :=
  (safe (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2)
theorem closed_0108 : Safe (@F.lit11) :=
  (safe (@F.lit11) (@total_lit11).2)
theorem closed_0111 : Safe (@F.prealloc_string_proto_0) :=
  (safe (@F.prealloc_string_proto_0) (@total_prealloc_string_proto_0).2)
theorem closed_0112 : Safe (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) :=
  (safe (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0)) (@total_prealloc_string_proto_0).2).2)
theorem closed_0113 : Safe (@F.lit13) :=
  (safe (@F.lit13) (@total_lit13).2)
theorem closed_0114 : Safe (@F.builtin_get_own_prop_string_0) :=
  (safe (@F.builtin_get_own_prop_string_0) (@total_builtin_get_own_prop_string_0).2)
theorem closed_0115 : Safe (@F.Some_1 .t_preftype (@F.preftype_number_0)) :=
  (safe (@F.Some_1 .t_preftype (@F.preftype_number_0)) (@total_Some_1 .t_preftype (@F.preftype_number_0) (@total_preftype_number_0).2).2)
theorem closed_0116 : Safe (@F.preftype_number_0) :=
  (safe (@F.preftype_number_0) (@total_preftype_number_0).2)
theorem closed_0117 : Safe (@F.Some_1 .t_preftype (@F.preftype_string_0)) :=
  (safe (@F.Some_1 .t_preftype (@F.preftype_string_0)) (@total_Some_1 .t_preftype (@F.preftype_string_0) (@total_preftype_string_0).2).2)
theorem closed_0118 : Safe (@F.preftype_string_0) :=
  (safe (@F.preftype_string_0) (@total_preftype_string_0).2)
theorem closed_0119 : Safe (@F.value_prim_1 (@F.prim_undef_0)) :=
  (safe (@F.value_prim_1 (@F.prim_undef_0)) (@total_value_prim_1 (@F.prim_undef_0) (@total_prim_undef_0).2).2)
theorem closed_0120 : Safe (@F.prim_null_0) :=
  (safe (@F.prim_null_0) (@total_prim_null_0).2)
theorem closed_0121 : Safe (@F.value_prim_1 (@F.prim_null_0)) :=
  (safe (@F.value_prim_1 (@F.prim_null_0)) (@total_value_prim_1 (@F.prim_null_0) (@total_prim_null_0).2).2)
theorem closed_0122 : Safe (@F.object_get__0) :=
  (safe (@F.object_get__0) (@total_object_get__0).2)
theorem closed_0123 : Safe (@F.object_put__0) :=
  (safe (@F.object_put__0) (@total_object_put__0).2)
theorem closed_0124 : Safe (@F.object_can_put__0) :=
  (safe (@F.object_can_put__0) (@total_object_can_put__0).2)
theorem closed_0125 : Safe (@F.object_has_prop__0) :=
  (safe (@F.object_has_prop__0) (@total_object_has_prop__0).2)
theorem closed_0126 : Safe (@F.object_delete__0) :=
  (safe (@F.object_delete__0) (@total_object_delete__0).2)
theorem closed_0127 : Safe (@F.object_default_value__0) :=
  (safe (@F.object_default_value__0) (@total_object_default_value__0).2)
theorem closed_0128 : Safe (@F.object_define_own_prop__0) :=
  (safe (@F.object_define_own_prop__0) (@total_object_define_own_prop__0).2)
theorem closed_0129 : Safe (@F.object_call__0) :=
  (safe (@F.object_call__0) (@total_object_call__0).2)
theorem closed_0130 : Safe (@F.builtin_get_default_0) :=
  (safe (@F.builtin_get_default_0) (@total_builtin_get_default_0).2)
theorem closed_0131 : Safe (@F.full_descriptor_undef_0) :=
  (safe (@F.full_descriptor_undef_0) (@total_full_descriptor_undef_0).2)
theorem closed_0132 : Safe (@F.builtin_can_put_default_0) :=
  (safe (@F.builtin_can_put_default_0) (@total_builtin_can_put_default_0).2)
theorem closed_0133 : Safe (@F.null_0) :=
  (safe (@F.null_0) (@total_null_0).2)
theorem closed_0134 : Safe (@F.value_prim_1 (@F.null_0)) :=
  (safe (@F.value_prim_1 (@F.null_0)) (@total_value_prim_1 (@F.null_0) (@total_null_0).2).2)
theorem closed_0135 : Safe (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) :=
  (safe (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (@total_value_prim_1 (@F.prim_bool_1 (@F.false_0)) (@total_prim_bool_1 (@F.false_0) (@total_false_0).2).2).2).2)
theorem closed_0136 : Safe (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) :=
  (safe (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (@total_value_prim_1 (@F.prim_bool_1 (@F.false_0)) (@total_prim_bool_1 (@F.false_0) (@total_false_0).2).2).2).2).2)
theorem closed_0137 : Safe (@F.builtin_put_default_0) :=
  (safe (@F.builtin_put_default_0) (@total_builtin_put_default_0).2)
theorem closed_0138 : Safe (@F.builtin_has_prop_default_0) :=
  (safe (@F.builtin_has_prop_default_0) (@total_builtin_has_prop_default_0).2)
theorem closed_0139 : Safe (@F.builtin_delete_default_0) :=
  (safe (@F.builtin_delete_default_0) (@total_builtin_delete_default_0).2)
theorem closed_0140 : Safe (@F.builtin_default_value_default_0) :=
  (safe (@F.builtin_default_value_default_0) (@total_builtin_default_value_default_0).2)
theorem closed_0141 : Safe (@F.spec_object_default_value_4_0) :=
  (safe (@F.spec_object_default_value_4_0) (@total_spec_object_default_value_4_0).2)
theorem closed_0142 : Safe (@F.None_0 .t_call) :=
  (safe (@F.None_0 .t_call) (@total_None_0 .t_call).2)
theorem closed_0143 : Safe (@F.builtin_define_own_prop_default_0) :=
  (safe (@F.builtin_define_own_prop_default_0) (@total_builtin_define_own_prop_default_0).2)
theorem closed_0144 : Safe (@F.builtin_define_own_prop_array_0) :=
  (safe (@F.builtin_define_own_prop_array_0) (@total_builtin_define_own_prop_array_0).2)
theorem closed_0145 : Safe (@F.sym36 (@F.sym46)) :=
  (safe (@F.sym36 (@F.sym46)) (@total_sym36 (@F.sym46) (@total_sym46).2).2)
theorem closed_0146 : Safe (@F.sym46) :=
  (safe (@F.sym46) (@total_sym46).2)
theorem closed_0147 : Safe (@F.sym45) :=
  (safe (@F.sym45) (@total_sym45).2)
theorem closed_0148 : Safe (@F.spec_error_1 (@F.native_error_range_0)) :=
  (safe (@F.spec_error_1 (@F.native_error_range_0)) (@total_spec_error_1 (@F.native_error_range_0) (@total_native_error_range_0).2).2)
theorem closed_0149 : Safe (@F.native_error_range_0) :=
  (safe (@F.native_error_range_0) (@total_native_error_range_0).2)
theorem closed_0150 : Safe (@F.Some_1 .t_bool (@F.false_0)) :=
  (safe (@F.Some_1 .t_bool (@F.false_0)) (@total_Some_1 .t_bool (@F.false_0) (@total_false_0).2).2)
theorem closed_0151 : Safe (@F.descriptor_intro_6 (@F.None_0 .t_value) (@F.Some_1 .t_bool (@F.false_0)) (@F.None_0 .t_value) (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.None_0 .t_bool)) :=
  (safe (@F.descriptor_intro_6 (@F.None_0 .t_value) (@F.Some_1 .t_bool (@F.false_0)) (@F.None_0 .t_value) (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.None_0 .t_bool)) (@total_descriptor_intro_6 (@F.None_0 .t_value) (@F.Some_1 .t_bool (@F.false_0)) (@F.None_0 .t_value) (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.None_0 .t_bool) (@total_None_0 .t_value).2 (@total_Some_1 .t_bool (@F.false_0) (@total_false_0).2).2 (@total_None_0 .t_value).2 (@total_None_0 .t_value).2 (@total_None_0 .t_bool).2 (@total_None_0 .t_bool).2 none (by rw [noneVal]; rfl) (some false) (by rw [someFalse]; rfl) none (by rw [noneVal]; rfl) none (by rw [noneVal]; rfl) none (by rw [noneVal]; rfl) none (by rw [noneVal]; rfl)).2)
theorem closed_0152 : Safe (@F.spec_error_1 (@F.native_error_ref_0)) :=
  (safe (@F.spec_error_1 (@F.native_error_ref_0)) (@total_spec_error_1 (@F.native_error_ref_0) (@total_native_error_ref_0).2).2)
theorem closed_0153 : Safe (@F.native_error_ref_0) :=
  (safe (@F.native_error_ref_0) (@total_native_error_ref_0).2)
theorem closed_0154 : Safe (@F.prealloc_global_0) :=
  (safe (@F.prealloc_global_0) (@total_prealloc_global_0).2)
theorem closed_0155 : Safe (@F.throw_true_0) :=
  (safe (@F.throw_true_0) (@total_throw_true_0).2)
theorem closed_0156 : Safe (@F.mutability_uninitialized_immutable_0) :=
  (safe (@F.mutability_uninitialized_immutable_0) (@total_mutability_uninitialized_immutable_0).2)
theorem closed_0157 : Safe (@F.mutability_deletable_0) :=
  (safe (@F.mutability_deletable_0) (@total_mutability_deletable_0).2)
theorem closed_0158 : Safe (@F.mutability_immutable_0) :=
  (safe (@F.mutability_immutable_0) (@total_mutability_immutable_0).2)
theorem closed_0159 : Safe (@F.codetype_eval_0) :=
  (safe (@F.codetype_eval_0) (@total_codetype_eval_0).2)
theorem closed_0160 : Safe (@F.object_code__0) :=
  (safe (@F.object_code__0) (@total_object_code__0).2)
theorem closed_0161 : Safe (@F.strictness_true_0) :=
  (safe (@F.strictness_true_0) (@total_strictness_true_0).2)
theorem closed_0162 : Safe (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_global_0))) :=
  (safe (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_global_0))) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_global_0)) (@total_prealloc_global_0).2).2)
theorem closed_0163 : Safe (@F.object_scope__0) :=
  (safe (@F.object_scope__0) (@total_object_scope__0).2)
theorem closed_0164 : Safe (@F.codetype_func_0) :=
  (safe (@F.codetype_func_0) (@total_codetype_func_0).2)
theorem closed_0165 : Safe (@F.nil_0 .t_funcdecl) :=
  (safe (@F.nil_0 .t_funcdecl) (@total_nil_0 .t_funcdecl).2)
theorem closed_0167 : Safe (@F.lit19) :=
  (safe (@F.lit19) (@total_lit19).2)
theorem closed_0168 : Safe (@F.object_formal_parameters__0) :=
  (safe (@F.object_formal_parameters__0) (@total_object_formal_parameters__0).2)
theorem closed_0169 : Safe (@F.lit31) :=
  (safe (@F.lit31) (@total_lit31).2)
theorem closed_0170 : Safe (@F.lit5) :=
  (safe (@F.lit5) (@total_lit5).2)
theorem closed_0171 : Safe (@F.lit18) :=
  (safe (@F.lit18) (@total_lit18).2)
theorem closed_0172 : Safe (@F.lit0) :=
  (safe (@F.lit0) (@total_lit0).2)
theorem closed_0173 : Safe (@F.builtin_get_args_obj_0) :=
  (safe (@F.builtin_get_args_obj_0) (@total_builtin_get_args_obj_0).2)
theorem closed_0174 : Safe (@F.object_parameter_map__0) :=
  (safe (@F.object_parameter_map__0) (@total_object_parameter_map__0).2)
theorem closed_0175 : Safe (@F.builtin_get_function_0) :=
  (safe (@F.builtin_get_function_0) (@total_builtin_get_function_0).2)
theorem closed_0176 : Safe (@F.builtin_define_own_prop_args_obj_0) :=
  (safe (@F.builtin_define_own_prop_args_obj_0) (@total_builtin_define_own_prop_args_obj_0).2)
theorem closed_0177 : Safe (@F.spec_args_obj_define_own_prop_6_0) :=
  (safe (@F.spec_args_obj_define_own_prop_6_0) (@total_spec_args_obj_define_own_prop_6_0).2)
theorem closed_0178 : Safe (@F.builtin_delete_args_obj_0) :=
  (safe (@F.builtin_delete_args_obj_0) (@total_builtin_delete_args_obj_0).2)
theorem closed_0179 : Safe (@F.spec_args_obj_delete_4_1 (@F.true_0)) :=
  (safe (@F.spec_args_obj_delete_4_1 (@F.true_0)) (@total_spec_args_obj_delete_4_1 (@F.true_0) (@total_true_0).2).2)
theorem closed_0180 : Safe (@F.builtin_get_own_prop_args_obj_0) :=
  (safe (@F.builtin_get_own_prop_args_obj_0) (@total_builtin_get_own_prop_args_obj_0).2)
theorem closed_0182 : Safe (@F.prealloc_object_proto_0) :=
  (safe (@F.prealloc_object_proto_0) (@total_prealloc_object_proto_0).2)
theorem closed_0183 : Safe (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0))) :=
  (safe (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0))) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0)) (@total_prealloc_object_proto_0).2).2)
theorem closed_0184 : Safe (@F.lit6) :=
  (safe (@F.lit6) (@total_lit6).2)
theorem closed_0185 : Safe (@F.lit20) :=
  (safe (@F.lit20) (@total_lit20).2)
theorem closed_0186 : Safe (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_throw_type_error_0))) :=
  (safe (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_throw_type_error_0))) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_throw_type_error_0)) (@total_prealloc_throw_type_error_0).2).2)
theorem closed_0187 : Safe (@F.prealloc_throw_type_error_0) :=
  (safe (@F.prealloc_throw_type_error_0) (@total_prealloc_throw_type_error_0).2)
theorem closed_0188 : Safe (@F.lit21) :=
  (safe (@F.lit21) (@total_lit21).2)
theorem closed_0189 : Safe (@F.lit23) :=
  (safe (@F.lit23) (@total_lit23).2)
theorem closed_0190 : Safe (@F.lit30) :=
  (safe (@F.lit30) (@total_lit30).2)
theorem closed_0192 : Safe (@F.prealloc_function_proto_0) :=
  (safe (@F.prealloc_function_proto_0) (@total_prealloc_function_proto_0).2)
theorem closed_0193 : Safe (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_function_proto_0))) :=
  (safe (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_function_proto_0))) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_function_proto_0)) (@total_prealloc_function_proto_0).2).2)
theorem closed_0194 : Safe (@F.lit10) :=
  (safe (@F.lit10) (@total_lit10).2)
theorem closed_0195 : Safe (@F.Some_1 .t_construct (@F.construct_default_0)) :=
  (safe (@F.Some_1 .t_construct (@F.construct_default_0)) (@total_Some_1 .t_construct (@F.construct_default_0) (@total_construct_default_0).2).2)
theorem closed_0196 : Safe (@F.construct_default_0) :=
  (safe (@F.construct_default_0) (@total_construct_default_0).2)
theorem closed_0197 : Safe (@F.Some_1 .t_call (@F.call_default_0)) :=
  (safe (@F.Some_1 .t_call (@F.call_default_0)) (@total_Some_1 .t_call (@F.call_default_0) (@total_call_default_0).2).2)
theorem closed_0198 : Safe (@F.call_default_0) :=
  (safe (@F.call_default_0) (@total_call_default_0).2)
theorem closed_0199 : Safe (@F.Some_1 .t_builtin_has_instance (@F.builtin_has_instance_function_0)) :=
  (safe (@F.Some_1 .t_builtin_has_instance (@F.builtin_has_instance_function_0)) (@total_Some_1 .t_builtin_has_instance (@F.builtin_has_instance_function_0) (@total_builtin_has_instance_function_0).2).2)
theorem closed_0200 : Safe (@F.builtin_has_instance_function_0) :=
  (safe (@F.builtin_has_instance_function_0) (@total_builtin_has_instance_function_0).2)
theorem closed_0201 : Safe (@F.None_0 (.seq .t_value)) :=
  (safe (@F.None_0 (.seq .t_value)) (@total_None_0 (.seq .t_value)).2)
theorem closed_0202 : Safe (@F.None_0 .t_funcbody) :=
  (safe (@F.None_0 .t_funcbody) (@total_None_0 .t_funcbody).2)
theorem closed_0203 : Safe (@F.lit12) :=
  (safe (@F.lit12) (@total_lit12).2)
theorem closed_0204 : Safe (@F.lit34) :=
  (safe (@F.lit34) (@total_lit34).2)
theorem closed_0205 : Safe (@F.lit35) :=
  (safe (@F.lit35) (@total_lit35).2)
theorem closed_0206 : Safe (@F.lit25) :=
  (safe (@F.lit25) (@total_lit25).2)
theorem closed_0207 : Safe (@F.lit32) :=
  (safe (@F.lit32) (@total_lit32).2)
theorem closed_0208 : Safe (@F.lit24) :=
  (safe (@F.lit24) (@total_lit24).2)
theorem closed_0209 : Safe (@F.lit22) :=
  (safe (@F.lit22) (@total_lit22).2)
theorem closed_0210 : Safe (@F.prealloc_global_is_nan_0) :=
  (safe (@F.prealloc_global_is_nan_0) (@total_prealloc_global_is_nan_0).2)
theorem closed_0211 : Safe (@F.JsNumber_nan_0) :=
  (safe (@F.JsNumber_nan_0) (@total_JsNumber_nan_0).2)
theorem closed_0212 : Safe (@F.prealloc_global_is_finite_0) :=
  (safe (@F.prealloc_global_is_finite_0) (@total_prealloc_global_is_finite_0).2)
theorem closed_0213 : Safe (@F.JsNumber_infinity_0) :=
  (safe (@F.JsNumber_infinity_0) (@total_JsNumber_infinity_0).2)
theorem closed_0214 : Safe (@F.JsNumber_neg_infinity_0) :=
  (safe (@F.JsNumber_neg_infinity_0) (@total_JsNumber_neg_infinity_0).2)
theorem closed_0216 : Safe (@F.prealloc_object_get_proto_of_0) :=
  (safe (@F.prealloc_object_get_proto_of_0) (@total_prealloc_object_get_proto_of_0).2)
theorem closed_0217 : Safe (@F.prealloc_object_get_own_prop_descriptor_0) :=
  (safe (@F.prealloc_object_get_own_prop_descriptor_0) (@total_prealloc_object_get_own_prop_descriptor_0).2)
theorem closed_0218 : Safe (@F.prealloc_object_create_0) :=
  (safe (@F.prealloc_object_create_0) (@total_prealloc_object_create_0).2)
theorem closed_0219 : Safe (@F.prealloc_object_define_prop_0) :=
  (safe (@F.prealloc_object_define_prop_0) (@total_prealloc_object_define_prop_0).2)
theorem closed_0220 : Safe (@F.prealloc_object_define_props_0) :=
  (safe (@F.prealloc_object_define_props_0) (@total_prealloc_object_define_props_0).2)
theorem closed_0221 : Safe (@F.nil_0 (.pair .t_string .t_descriptor)) :=
  (safe (@F.nil_0 (.pair .t_string .t_descriptor)) (@total_nil_0 (.pair .t_string .t_descriptor)).2)
theorem closed_0222 : Safe (@F.prealloc_object_seal_0) :=
  (safe (@F.prealloc_object_seal_0) (@total_prealloc_object_seal_0).2)
theorem closed_0223 : Safe (@F.prealloc_object_freeze_0) :=
  (safe (@F.prealloc_object_freeze_0) (@total_prealloc_object_freeze_0).2)
theorem closed_0224 : Safe (@F.prealloc_object_prevent_extensions_0) :=
  (safe (@F.prealloc_object_prevent_extensions_0) (@total_prealloc_object_prevent_extensions_0).2)
theorem closed_0225 : Safe (@F.prealloc_object_is_sealed_0) :=
  (safe (@F.prealloc_object_is_sealed_0) (@total_prealloc_object_is_sealed_0).2)
theorem closed_0226 : Safe (@F.prealloc_object_is_frozen_0) :=
  (safe (@F.prealloc_object_is_frozen_0) (@total_prealloc_object_is_frozen_0).2)
theorem closed_0227 : Safe (@F.prealloc_object_is_extensible_0) :=
  (safe (@F.prealloc_object_is_extensible_0) (@total_prealloc_object_is_extensible_0).2)
theorem closed_0228 : Safe (@F.prealloc_object_proto_to_string_0) :=
  (safe (@F.prealloc_object_proto_to_string_0) (@total_prealloc_object_proto_to_string_0).2)
theorem closed_0229 : Safe (@F.spec_call_object_proto_to_string_1_1 (@F.value_prim_1 (@F.undef_0))) :=
  (safe (@F.spec_call_object_proto_to_string_1_1 (@F.value_prim_1 (@F.undef_0))) (@total_spec_call_object_proto_to_string_1_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2)
theorem closed_0230 : Safe (@F.sym37 (@F.lit16)) :=
  (safe (@F.sym37 (@F.lit16)) (@total_sym37 (@F.lit16) (@total_lit16).2).2)
theorem closed_0231 : Safe (@F.prim_string_1 (@F.sym37 (@F.lit16))) :=
  (safe (@F.prim_string_1 (@F.sym37 (@F.lit16))) (@total_prim_string_1 (@F.sym37 (@F.lit16)) (@total_sym37 (@F.lit16) (@total_lit16).2).2).2)
theorem closed_0232 : Safe (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16)))) :=
  (safe (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16)))) (@total_value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16))) (@total_prim_string_1 (@F.sym37 (@F.lit16)) (@total_sym37 (@F.lit16) (@total_lit16).2).2).2).2)
theorem closed_0233 : Safe (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16))))) :=
  (safe (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16))))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16)))) (@total_value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16))) (@total_prim_string_1 (@F.sym37 (@F.lit16)) (@total_sym37 (@F.lit16) (@total_lit16).2).2).2).2).2)
theorem closed_0234 : Safe (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16)))))) :=
  (safe (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16))))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16)))) (@total_value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16))) (@total_prim_string_1 (@F.sym37 (@F.lit16)) (@total_sym37 (@F.lit16) (@total_lit16).2).2).2).2).2).2)
theorem closed_0235 : Safe (@F.lit16) :=
  (safe (@F.lit16) (@total_lit16).2)
theorem closed_0236 : Safe (@F.spec_call_object_proto_to_string_1_1 (@F.value_prim_1 (@F.null_0))) :=
  (safe (@F.spec_call_object_proto_to_string_1_1 (@F.value_prim_1 (@F.null_0))) (@total_spec_call_object_proto_to_string_1_1 (@F.value_prim_1 (@F.null_0)) (@total_value_prim_1 (@F.null_0) (@total_null_0).2).2).2)
theorem closed_0237 : Safe (@F.sym37 (@F.lit15)) :=
  (safe (@F.sym37 (@F.lit15)) (@total_sym37 (@F.lit15) (@total_lit15).2).2)
theorem closed_0238 : Safe (@F.prim_string_1 (@F.sym37 (@F.lit15))) :=
  (safe (@F.prim_string_1 (@F.sym37 (@F.lit15))) (@total_prim_string_1 (@F.sym37 (@F.lit15)) (@total_sym37 (@F.lit15) (@total_lit15).2).2).2)
theorem closed_0239 : Safe (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15)))) :=
  (safe (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15)))) (@total_value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15))) (@total_prim_string_1 (@F.sym37 (@F.lit15)) (@total_sym37 (@F.lit15) (@total_lit15).2).2).2).2)
theorem closed_0240 : Safe (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15))))) :=
  (safe (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15))))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15)))) (@total_value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15))) (@total_prim_string_1 (@F.sym37 (@F.lit15)) (@total_sym37 (@F.lit15) (@total_lit15).2).2).2).2).2)
theorem closed_0241 : Safe (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15)))))) :=
  (safe (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15))))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15)))) (@total_value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15))) (@total_prim_string_1 (@F.sym37 (@F.lit15)) (@total_sym37 (@F.lit15) (@total_lit15).2).2).2).2).2).2)
theorem closed_0242 : Safe (@F.lit15) :=
  (safe (@F.lit15) (@total_lit15).2)
theorem closed_0243 : Safe (@F.lit14) :=
  (safe (@F.lit14) (@total_lit14).2)
theorem closed_0244 : Safe (@F.lit17) :=
  (safe (@F.lit17) (@total_lit17).2)
theorem closed_0245 : Safe (@F.prealloc_object_proto_value_of_0) :=
  (safe (@F.prealloc_object_proto_value_of_0) (@total_prealloc_object_proto_value_of_0).2)
theorem closed_0246 : Safe (@F.prealloc_object_proto_has_own_prop_0) :=
  (safe (@F.prealloc_object_proto_has_own_prop_0) (@total_prealloc_object_proto_has_own_prop_0).2)
theorem closed_0247 : Safe (@F.prealloc_object_proto_is_prototype_of_0) :=
  (safe (@F.prealloc_object_proto_is_prototype_of_0) (@total_prealloc_object_proto_is_prototype_of_0).2)
theorem closed_0248 : Safe (@F.prealloc_object_proto_prop_is_enumerable_0) :=
  (safe (@F.prealloc_object_proto_prop_is_enumerable_0) (@total_prealloc_object_proto_prop_is_enumerable_0).2)
theorem closed_0249 : Safe (@F.prealloc_function_proto_call_0) :=
  (safe (@F.prealloc_function_proto_call_0) (@total_prealloc_function_proto_call_0).2)
theorem closed_0250 : Safe (@F.prealloc_function_proto_to_string_0) :=
  (safe (@F.prealloc_function_proto_to_string_0) (@total_prealloc_function_proto_to_string_0).2)
theorem closed_0251 : Safe (@F.prealloc_function_proto_apply_0) :=
  (safe (@F.prealloc_function_proto_apply_0) (@total_prealloc_function_proto_apply_0).2)
theorem closed_0252 : Safe (@F.prealloc_function_proto_bind_0) :=
  (safe (@F.prealloc_function_proto_bind_0) (@total_prealloc_function_proto_bind_0).2)
theorem closed_0253 : Safe (@F.None_0 (.seq .t_env_loc)) :=
  (safe (@F.None_0 (.seq .t_env_loc)) (@total_None_0 (.seq .t_env_loc)).2)
theorem closed_0254 : Safe (@F.None_0 (.seq .t_string)) :=
  (safe (@F.None_0 (.seq .t_string)) (@total_None_0 (.seq .t_string)).2)
theorem closed_0255 : Safe (@F.Some_1 .t_construct (@F.construct_after_bind_0)) :=
  (safe (@F.Some_1 .t_construct (@F.construct_after_bind_0)) (@total_Some_1 .t_construct (@F.construct_after_bind_0) (@total_construct_after_bind_0).2).2)
theorem closed_0256 : Safe (@F.construct_after_bind_0) :=
  (safe (@F.construct_after_bind_0) (@total_construct_after_bind_0).2)
theorem closed_0257 : Safe (@F.Some_1 .t_call (@F.call_after_bind_0)) :=
  (safe (@F.Some_1 .t_call (@F.call_after_bind_0)) (@total_Some_1 .t_call (@F.call_after_bind_0) (@total_call_after_bind_0).2).2)
theorem closed_0258 : Safe (@F.call_after_bind_0) :=
  (safe (@F.call_after_bind_0) (@total_call_after_bind_0).2)
theorem closed_0259 : Safe (@F.Some_1 .t_builtin_has_instance (@F.builtin_has_instance_after_bind_0)) :=
  (safe (@F.Some_1 .t_builtin_has_instance (@F.builtin_has_instance_after_bind_0)) (@total_Some_1 .t_builtin_has_instance (@F.builtin_has_instance_after_bind_0) (@total_builtin_has_instance_after_bind_0).2).2)
theorem closed_0260 : Safe (@F.builtin_has_instance_after_bind_0) :=
  (safe (@F.builtin_has_instance_after_bind_0) (@total_builtin_has_instance_after_bind_0).2)
theorem closed_0261 : Safe (@F.object_bound_args__0) :=
  (safe (@F.object_bound_args__0) (@total_object_bound_args__0).2)
theorem closed_0262 : Safe (@F.object_bound_this__0) :=
  (safe (@F.object_bound_this__0) (@total_object_bound_this__0).2)
theorem closed_0263 : Safe (@F.object_target_function__0) :=
  (safe (@F.object_target_function__0) (@total_object_target_function__0).2)
theorem closed_0265 : Safe (@F.prealloc_array_proto_0) :=
  (safe (@F.prealloc_array_proto_0) (@total_prealloc_array_proto_0).2)
theorem closed_0266 : Safe (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) :=
  (safe (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0))) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_array_proto_0)) (@total_prealloc_array_proto_0).2).2)
theorem closed_0267 : Safe (@F.lit7) :=
  (safe (@F.lit7) (@total_lit7).2)
theorem closed_0268 : Safe (@F.lit3) :=
  (safe (@F.lit3) (@total_lit3).2)
theorem closed_0269 : Safe (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0)) :=
  (safe (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0)) (@total_attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0) (@total_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45))) (@total_prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)) (@total_JsNumber_of_int_1 (@F.sym45) (@total_sym45).2 1 unitInt).2).2).2 (@total_true_0).2 (@total_false_0).2 (@total_false_0).2 (.primitive (.number (.ofInt 1))) (numberValue (@F.sym45) 1 unitInt)).2)
theorem closed_0270 : Safe (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0))) :=
  (safe (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0))) (@total_attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0)) (@total_attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0) (@total_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45))) (@total_prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)) (@total_JsNumber_of_int_1 (@F.sym45) (@total_sym45).2 1 unitInt).2).2).2 (@total_true_0).2 (@total_false_0).2 (@total_false_0).2 (.primitive (.number (.ofInt 1))) (numberValue (@F.sym45) 1 unitInt)).2).2)
theorem closed_0271 : Safe (@F.JsNumber_of_int_1 (@F.sym45)) :=
  (safe (@F.JsNumber_of_int_1 (@F.sym45)) (@total_JsNumber_of_int_1 (@F.sym45) (@total_sym45).2 1 unitInt).2)
theorem closed_0272 : Safe (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45))) :=
  (safe (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45))) (@total_prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)) (@total_JsNumber_of_int_1 (@F.sym45) (@total_sym45).2 1 unitInt).2).2)
theorem closed_0273 : Safe (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) :=
  (safe (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@total_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45))) (@total_prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)) (@total_JsNumber_of_int_1 (@F.sym45) (@total_sym45).2 1 unitInt).2).2).2)
theorem closed_0274 : Safe (@F.prealloc_array_is_array_0) :=
  (safe (@F.prealloc_array_is_array_0) (@total_prealloc_array_is_array_0).2)
theorem closed_0275 : Safe (@F.object_class__0) :=
  (safe (@F.object_class__0) (@total_object_class__0).2)
theorem closed_0276 : Safe (@F.prealloc_array_proto_to_string_0) :=
  (safe (@F.prealloc_array_proto_to_string_0) (@total_prealloc_array_proto_to_string_0).2)
theorem closed_0277 : Safe (@F.lit26) :=
  (safe (@F.lit26) (@total_lit26).2)
theorem closed_0278 : Safe (@F.prealloc_array_proto_join_0) :=
  (safe (@F.prealloc_array_proto_join_0) (@total_prealloc_array_proto_join_0).2)
theorem closed_0279 : Safe (@F.spec_to_string_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit2)))) :=
  (safe (@F.spec_to_string_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit2)))) (@total_spec_to_string_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit2))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit2)) (@total_prim_string_1 (@F.lit2) (@total_lit2).2).2).2).2)
theorem closed_0280 : Safe (@F.lit2) :=
  (safe (@F.lit2) (@total_lit2).2)
theorem closed_0281 : Safe (@F.prim_string_1 (@F.lit2)) :=
  (safe (@F.prim_string_1 (@F.lit2)) (@total_prim_string_1 (@F.lit2) (@total_lit2).2).2)
theorem closed_0282 : Safe (@F.value_prim_1 (@F.prim_string_1 (@F.lit2))) :=
  (safe (@F.value_prim_1 (@F.prim_string_1 (@F.lit2))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit2)) (@total_prim_string_1 (@F.lit2) (@total_lit2).2).2).2)
theorem closed_0283 : Safe (@F.lit1) :=
  (safe (@F.lit1) (@total_lit1).2)
theorem closed_0284 : Safe (@F.prim_string_1 (@F.lit1)) :=
  (safe (@F.prim_string_1 (@F.lit1)) (@total_prim_string_1 (@F.lit1) (@total_lit1).2).2)
theorem closed_0285 : Safe (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))) :=
  (safe (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit1)) (@total_prim_string_1 (@F.lit1) (@total_lit1).2).2).2)
theorem closed_0286 : Safe (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))) :=
  (safe (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit1)) (@total_prim_string_1 (@F.lit1) (@total_lit1).2).2).2).2)
theorem closed_0287 : Safe (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) :=
  (safe (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit1)) (@total_prim_string_1 (@F.lit1) (@total_lit1).2).2).2).2).2)
theorem closed_0288 : Safe (@F.sym36 (@F.sym44)) :=
  (safe (@F.sym36 (@F.sym44)) (@total_sym36 (@F.sym44) (@total_sym44).2).2)
theorem closed_0289 : Safe (@F.sym36 (@F.sym45)) :=
  (safe (@F.sym36 (@F.sym45)) (@total_sym36 (@F.sym45) (@total_sym45).2).2)
theorem closed_0290 : Safe (@F.prealloc_array_proto_pop_0) :=
  (safe (@F.prealloc_array_proto_pop_0) (@total_prealloc_array_proto_pop_0).2)
theorem closed_0291 : (op {} "asType" [(F.sym44).val,(op {} "int" [])]).ok = true :=
  by apply total_asType; exact total_sym44.2; rw [total_int]; exact goodAtom "int"
theorem closed_0292 : op {} "int" [] = atom "int" :=
  total_int
theorem closed_0293 : Safe (@F.JsNumber_zero_0) :=
  (safe (@F.JsNumber_zero_0) (@total_JsNumber_zero_0).2)
theorem closed_0294 : Safe (@F.prim_number_1 (@F.JsNumber_zero_0)) :=
  (safe (@F.prim_number_1 (@F.JsNumber_zero_0)) (@total_prim_number_1 (@F.JsNumber_zero_0) (@total_JsNumber_zero_0).2).2)
theorem closed_0295 : Safe (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))) :=
  (safe (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))) (@total_value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)) (@total_prim_number_1 (@F.JsNumber_zero_0) (@total_JsNumber_zero_0).2).2).2)
theorem closed_0296 : Safe (@F.prealloc_array_proto_push_0) :=
  (safe (@F.prealloc_array_proto_push_0) (@total_prealloc_array_proto_push_0).2)
theorem closed_0297 : Safe (@F.prealloc_string_0) :=
  (safe (@F.prealloc_string_0) (@total_prealloc_string_0).2)
theorem closed_0298 : Safe (@F.spec_construct_prealloc_2 (@F.prealloc_string_0) (@F.nil_0 .t_value)) :=
  (safe (@F.spec_construct_prealloc_2 (@F.prealloc_string_0) (@F.nil_0 .t_value)) (@total_spec_construct_prealloc_2 (@F.prealloc_string_0) (@F.nil_0 .t_value) (@total_prealloc_string_0).2 (@total_nil_0 .t_value).2).2)
theorem closed_0299 : op {} "value" [] = atom "value" :=
  total_value
theorem closed_0300 : Safe (@F.prealloc_string_proto_to_string_0) :=
  (safe (@F.prealloc_string_proto_to_string_0) (@total_prealloc_string_proto_to_string_0).2)
theorem closed_0301 : Safe (@F.prealloc_string_proto_value_of_0) :=
  (safe (@F.prealloc_string_proto_value_of_0) (@total_prealloc_string_proto_value_of_0).2)
theorem closed_0302 : Safe (@F.prealloc_bool_0) :=
  (safe (@F.prealloc_bool_0) (@total_prealloc_bool_0).2)
theorem closed_0303 : Safe (@F.prealloc_bool_proto_to_string_0) :=
  (safe (@F.prealloc_bool_proto_to_string_0) (@total_prealloc_bool_proto_to_string_0).2)
theorem closed_0304 : Safe (@F.prealloc_bool_proto_value_of_0) :=
  (safe (@F.prealloc_bool_proto_value_of_0) (@total_prealloc_bool_proto_value_of_0).2)
theorem closed_0305 : Safe (@F.prealloc_number_0) :=
  (safe (@F.prealloc_number_0) (@total_prealloc_number_0).2)
theorem closed_0306 : Safe (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)))) :=
  (safe (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))) (@total_value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)) (@total_prim_number_1 (@F.JsNumber_zero_0) (@total_JsNumber_zero_0).2).2).2).2)
theorem closed_0307 : Safe (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))))) :=
  (safe (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))) (@total_value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)) (@total_prim_number_1 (@F.JsNumber_zero_0) (@total_JsNumber_zero_0).2).2).2).2).2)
theorem closed_0308 : Safe (@F.spec_construct_prealloc_2 (@F.prealloc_number_0) (@F.nil_0 .t_value)) :=
  (safe (@F.spec_construct_prealloc_2 (@F.prealloc_number_0) (@F.nil_0 .t_value)) (@total_spec_construct_prealloc_2 (@F.prealloc_number_0) (@F.nil_0 .t_value) (@total_prealloc_number_0).2 (@total_nil_0 .t_value).2).2)
theorem closed_0309 : Safe (@F.prealloc_number_proto_value_of_0) :=
  (safe (@F.prealloc_number_proto_value_of_0) (@total_prealloc_number_proto_value_of_0).2)
theorem closed_0310 : Safe (@F.lit9) :=
  (safe (@F.lit9) (@total_lit9).2)
theorem closed_0311 : Safe (@F.lit28) :=
  (safe (@F.lit28) (@total_lit28).2)
theorem closed_0312 : Safe (@F.prealloc_error_0) :=
  (safe (@F.prealloc_error_0) (@total_prealloc_error_0).2)
theorem closed_0313 : Safe (@F.prealloc_error_proto_0) :=
  (safe (@F.prealloc_error_proto_0) (@total_prealloc_error_proto_0).2)
theorem closed_0314 : Safe (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0))) :=
  (safe (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0))) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0)) (@total_prealloc_error_proto_0).2).2)
theorem closed_0315 : Safe (@F.prealloc_error_proto_to_string_0) :=
  (safe (@F.prealloc_error_proto_to_string_0) (@total_prealloc_error_proto_to_string_0).2)
theorem closed_0316 : Safe (@F.lit29) :=
  (safe (@F.lit29) (@total_lit29).2)
theorem closed_0317 : Safe (@F.prim_string_1 (@F.lit9)) :=
  (safe (@F.prim_string_1 (@F.lit9)) (@total_prim_string_1 (@F.lit9) (@total_lit9).2).2)
theorem closed_0318 : Safe (@F.value_prim_1 (@F.prim_string_1 (@F.lit9))) :=
  (safe (@F.value_prim_1 (@F.prim_string_1 (@F.lit9))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit9)) (@total_prim_string_1 (@F.lit9) (@total_lit9).2).2).2)
theorem closed_0319 : Safe (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9)))) :=
  (safe (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit9)) (@total_prim_string_1 (@F.lit9) (@total_lit9).2).2).2).2)
theorem closed_0320 : Safe (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9))))) :=
  (safe (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9))) (@total_value_prim_1 (@F.prim_string_1 (@F.lit9)) (@total_prim_string_1 (@F.lit9) (@total_lit9).2).2).2).2).2)
theorem closed_0321 : Safe (@F.lit4) :=
  (safe (@F.lit4) (@total_lit4).2)
theorem closed_0322 : Safe (@F.nil_0 .t_expr) :=
  (safe (@F.nil_0 .t_expr) (@total_nil_0 .t_expr).2)
theorem closed_0323 : Safe (@F.spec_error_spec_1 .t_descriptor (@F.native_error_type_0)) :=
  (safe (@F.spec_error_spec_1 .t_descriptor (@F.native_error_type_0)) (@total_spec_error_spec_1 .t_descriptor (@F.native_error_type_0) (@total_native_error_type_0).2).2)
theorem closed_0324 : Safe (@F.descriptor_intro_empty_0) :=
  (safe (@F.descriptor_intro_empty_0) (@total_descriptor_intro_empty_0).2)
theorem closed_0325 : Safe (@F.object_get_own_prop__0) :=
  (safe (@F.object_get_own_prop__0) (@total_object_get_own_prop__0).2)
theorem closed_0326 : Safe (@F.builtin_get_own_prop_default_0) :=
  (safe (@F.builtin_get_own_prop_default_0) (@total_builtin_get_own_prop_default_0).2)
theorem closed_0327 : Safe (@F.None_0 .t_attributes) :=
  (safe (@F.None_0 .t_attributes) (@total_None_0 .t_attributes).2)
theorem closed_0328 : Safe (@F.spec_error_spec_1 .t_value (@F.native_error_ref_0)) :=
  (safe (@F.spec_error_spec_1 .t_value (@F.native_error_ref_0)) (@total_spec_error_spec_1 .t_value (@F.native_error_ref_0) (@total_native_error_ref_0).2).2)
theorem closed_0329 : Safe (@F.nil_0 .t_env_loc) :=
  (safe (@F.nil_0 .t_env_loc) (@total_nil_0 .t_env_loc).2)
theorem closed_0330 : Safe (@F.object_get_prop__0) :=
  (safe (@F.object_get_prop__0) (@total_object_get_prop__0).2)
theorem closed_0331 : Safe (@F.builtin_get_prop_default_0) :=
  (safe (@F.builtin_get_prop_default_0) (@total_builtin_get_prop_default_0).2)
theorem closed_0332 : (op {} "@nil" [(op {} "value" [])]) = nilV ∧ (op {} "@nil" [(op {} "value" [])]).ok = true :=
  by apply total_nil_explicit; rw [total_value]; exact goodAtom "value"
end JsProof.JSCert.Typed.Total.Site
