import JSiteLink

/-! Each nonempty node signature is checked against a candidate table.
Empty domains are disambiguated by arity. The polymorphic signatures for
pairs, Some and equality sections get their input types from the result. -/
namespace JsProof.JSCert.Typed.SiteModel
open Concrete Total
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option backward.match.sparseCases false

private def parameters : Ty → List Ty
  | .opt a | .predicate a => [a]
  | .pair a b => [a,b]
  | _ => []

private def findArgs1 (k : String) (p : List Ty) : Option (List Ty) :=
  if k = "," then some p else
  none

private def findArgs4 (k : String) (p : List Ty) : Option (List Ty) :=
  if k = "Some" then some p else
  none

private def findArgs6 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "prog_1" then some [.t_out, .t_element] else
  if k = "prog_2" then some [.t_resvalue, .t_out] else
  none

private def findArgs7 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "stat_if" then some [.t_expr, .t_stat, (.opt .t_stat)] else
  none

private def findArgs8 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "expr_new" then some [.t_expr, (.seq .t_expr)] else
  if k = "stat_for" then some [(.seq .t_label), (.opt .t_expr), (.opt .t_expr), (.opt .t_expr), .t_stat] else
  if k = "stat_try" then some [.t_stat, (.opt (.pair .t_string .t_stat)), (.opt .t_stat)] else
  none

private def findArgs9 (k : String) (p : List Ty) : Option (List Ty) :=
  if k = "eqSection" then some p else
  if k = "expr_call" then some [.t_expr, (.seq .t_expr)] else
  if k = "spec_call" then some [.t_object_loc, .t_value, (.seq .t_value)] else
  if k = "stat_expr" then some [.t_expr] else
  if k = "stat_if_1" then some [(.reply .t_value), .t_stat, (.opt .t_stat)] else
  if k = "stat_with" then some [.t_expr, .t_stat] else
  none

private def findArgs10 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "expr_array" then some [(.seq (.opt .t_expr))] else
  if k = "expr_new_1" then some [(.reply .t_value), (.seq .t_expr)] else
  if k = "expr_new_2" then some [.t_value, (.reply (.seq .t_value))] else
  if k = "prog_intro" then some [.t_bool, (.seq .t_element)] else
  if k = "spec_equal" then some [.t_value, .t_value] else
  if k = "spec_error" then some [.t_native_error] else
  if k = "stat_block" then some [(.seq .t_stat)] else
  if k = "stat_break" then some [.t_label] else
  if k = "stat_for_1" then some [(.seq .t_label), (.reply .t_value), (.opt .t_expr), (.opt .t_expr), .t_stat] else
  if k = "stat_for_2" then some [(.seq .t_label), .t_resvalue, (.opt .t_expr), (.opt .t_expr), .t_stat] else
  if k = "stat_for_3" then some [(.seq .t_label), .t_resvalue, .t_expr, (.reply .t_value), (.opt .t_expr), .t_stat] else
  if k = "stat_for_4" then some [(.seq .t_label), .t_resvalue, (.opt .t_expr), (.opt .t_expr), .t_stat] else
  if k = "stat_for_5" then some [(.seq .t_label), .t_resvalue, (.opt .t_expr), .t_out, (.opt .t_expr), .t_stat] else
  if k = "stat_for_6" then some [(.seq .t_label), .t_resvalue, (.opt .t_expr), (.opt .t_expr), .t_stat, .t_res] else
  if k = "stat_for_7" then some [(.seq .t_label), .t_resvalue, (.opt .t_expr), (.opt .t_expr), .t_stat, .t_res] else
  if k = "stat_for_8" then some [(.seq .t_label), .t_resvalue, (.opt .t_expr), (.opt .t_expr), .t_stat] else
  if k = "stat_for_9" then some [(.seq .t_label), .t_resvalue, (.opt .t_expr), .t_expr, (.reply .t_value), .t_stat] else
  if k = "stat_label" then some [.t_string, .t_stat] else
  if k = "stat_throw" then some [.t_expr] else
  if k = "stat_try_1" then some [.t_out, (.opt (.pair .t_string .t_stat)), (.opt .t_stat)] else
  if k = "stat_try_2" then some [.t_out, (.seq .t_env_loc), .t_stat, (.opt .t_stat)] else
  if k = "stat_try_3" then some [.t_out, (.opt .t_stat)] else
  if k = "stat_try_4" then some [.t_res, (.opt .t_stat)] else
  if k = "stat_try_5" then some [.t_res, .t_out] else
  if k = "stat_while" then some [(.seq .t_label), .t_expr, .t_stat] else
  none

private def findArgs11 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "expr_access" then some [.t_expr, .t_expr] else
  if k = "expr_assign" then some [.t_expr, (.opt .t_binary_op), .t_expr] else
  if k = "expr_call_1" then some [.t_out, .t_bool, (.seq .t_expr)] else
  if k = "expr_call_2" then some [.t_res, .t_bool, (.seq .t_expr), (.reply .t_value)] else
  if k = "expr_call_3" then some [.t_res, .t_value, .t_bool, (.reply (.seq .t_value))] else
  if k = "expr_call_4" then some [.t_res, .t_object_loc, .t_bool, (.seq .t_value)] else
  if k = "expr_call_5" then some [.t_object_loc, .t_bool, (.seq .t_value), .t_out] else
  if k = "expr_member" then some [.t_expr, .t_string] else
  if k = "expr_object" then some [(.seq (.pair .t_propname .t_propbody))] else
  if k = "spec_call_1" then some [.t_call, .t_object_loc, .t_value, (.seq .t_value)] else
  if k = "stat_expr_1" then some [(.reply .t_value)] else
  if k = "stat_return" then some [(.opt .t_expr)] else
  if k = "stat_switch" then some [(.seq .t_label), .t_expr, .t_switchbody] else
  if k = "stat_with_1" then some [.t_stat, (.reply .t_value)] else
  none

private def findArgs12 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "element_stat" then some [.t_stat] else
  if k = "expr_array_0" then some [.t_out, (.seq (.opt .t_expr))] else
  if k = "expr_array_1" then some [.t_object_loc, (.seq (.opt .t_expr))] else
  if k = "expr_array_2" then some [.t_object_loc, (.seq (.opt .t_expr)), .t_int] else
  if k = "expr_array_3" then some [.t_object_loc, (.seq (.opt .t_expr)), .t_int] else
  if k = "expr_literal" then some [.t_literal] else
  if k = "javascript_1" then some [.t_out, .t_prog] else
  if k = "label_string" then some [.t_string] else
  if k = "propbody_get" then some [.t_funcbody] else
  if k = "propbody_set" then some [(.seq .t_string), .t_funcbody] else
  if k = "propbody_val" then some [.t_expr] else
  if k = "spec_equal_1" then some [.t_type, .t_type, .t_value, .t_value] else
  if k = "spec_equal_2" then some [.t_bool] else
  if k = "spec_equal_3" then some [.t_value, .t_conv, .t_value] else
  if k = "spec_equal_4" then some [.t_value, .t_out] else
  if k = "spec_error_1" then some [.t_out] else
  if k = "spec_returns" then some [.t_out] else
  if k = "stat_block_1" then some [.t_out, .t_stat] else
  if k = "stat_block_2" then some [.t_resvalue, .t_out] else
  if k = "stat_for_var" then some [(.seq .t_label), (.seq (.pair .t_string (.opt .t_expr))), (.opt .t_expr), (.opt .t_expr), .t_stat] else
  if k = "stat_label_1" then some [.t_label, .t_out] else
  if k = "stat_throw_1" then some [(.reply .t_value)] else
  if k = "stat_while_1" then some [(.seq .t_label), .t_expr, .t_stat, .t_resvalue] else
  if k = "stat_while_2" then some [(.seq .t_label), .t_expr, .t_stat, .t_resvalue, (.reply .t_value)] else
  if k = "stat_while_3" then some [(.seq .t_label), .t_expr, .t_stat, .t_resvalue, .t_out] else
  if k = "stat_while_4" then some [(.seq .t_label), .t_expr, .t_stat, .t_resvalue, .t_res] else
  if k = "stat_while_5" then some [(.seq .t_label), .t_expr, .t_stat, .t_resvalue, .t_res] else
  if k = "stat_while_6" then some [(.seq .t_label), .t_expr, .t_stat, .t_resvalue, .t_res] else
  none

private def findArgs13 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "call_prealloc" then some [.t_prealloc] else
  if k = "expr_access_1" then some [(.reply .t_value), .t_expr] else
  if k = "expr_access_2" then some [.t_value, (.reply .t_value)] else
  if k = "expr_access_3" then some [.t_value, .t_out, .t_value] else
  if k = "expr_access_4" then some [.t_value, .t_out] else
  if k = "expr_assign_1" then some [.t_out, (.opt .t_binary_op), .t_expr] else
  if k = "expr_assign_2" then some [.t_res, (.reply .t_value), .t_binary_op, .t_expr] else
  if k = "expr_assign_3" then some [.t_res, .t_value, .t_binary_op, (.reply .t_value)] else
  if k = "expr_assign_4" then some [.t_res, (.reply .t_value)] else
  if k = "expr_assign_5" then some [.t_value, .t_out] else
  if k = "expr_delete_1" then some [.t_out] else
  if k = "expr_delete_2" then some [.t_ref] else
  if k = "expr_delete_3" then some [.t_ref, .t_out] else
  if k = "expr_delete_4" then some [.t_ref, .t_env_loc] else
  if k = "expr_function" then some [(.opt .t_string), (.seq .t_string), .t_funcbody] else
  if k = "expr_object_0" then some [.t_out, (.seq (.pair .t_propname .t_propbody))] else
  if k = "expr_object_1" then some [.t_object_loc, (.seq (.pair .t_propname .t_propbody))] else
  if k = "expr_object_2" then some [.t_object_loc, .t_string, .t_propbody, (.seq (.pair .t_propname .t_propbody))] else
  if k = "expr_object_4" then some [.t_object_loc, .t_string, .t_descriptor, (.seq (.pair .t_propname .t_propbody))] else
  if k = "expr_object_5" then some [.t_object_loc, (.seq (.pair .t_propname .t_propbody)), .t_out] else
  if k = "expr_typeof_1" then some [.t_out] else
  if k = "expr_typeof_2" then some [(.reply .t_value)] else
  if k = "expr_unary_op" then some [.t_unary_op, .t_expr] else
  if k = "spec_to_int32" then some [.t_value] else
  if k = "stat_continue" then some [.t_label] else
  if k = "stat_do_while" then some [(.seq .t_label), .t_stat, .t_expr] else
  if k = "stat_return_1" then some [(.reply .t_value)] else
  if k = "stat_switch_1" then some [(.reply .t_value), (.seq .t_label), .t_switchbody] else
  if k = "stat_switch_2" then some [.t_out, (.seq .t_label)] else
  if k = "stat_var_decl" then some [(.seq (.pair .t_string (.opt .t_expr)))] else
  none

private def findArgs14 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "expr_array_3_1" then some [.t_object_loc, (.reply .t_value), (.seq (.opt .t_expr)), .t_int] else
  if k = "expr_array_3_2" then some [.t_object_loc, .t_value, .t_out, (.seq (.opt .t_expr)), .t_int] else
  if k = "expr_array_3_3" then some [.t_object_loc, .t_value, (.reply .t_int), (.seq (.opt .t_expr)), .t_int] else
  if k = "expr_array_3_4" then some [.t_object_loc, .t_value, .t_out, (.seq (.opt .t_expr))] else
  if k = "expr_array_3_5" then some [.t_object_loc, .t_out, (.seq (.opt .t_expr))] else
  if k = "expr_assign_3'" then some [.t_res, .t_out] else
  if k = "expr_binary_op" then some [.t_expr, .t_binary_op, .t_expr] else
  if k = "expr_lazy_op_1" then some [.t_bool, (.reply .t_value), .t_expr] else
  if k = "expr_lazy_op_2" then some [.t_bool, .t_value, .t_out, .t_expr] else
  if k = "expr_prepost_1" then some [.t_unary_op, .t_out] else
  if k = "expr_prepost_2" then some [.t_unary_op, .t_res, (.reply .t_value)] else
  if k = "expr_prepost_3" then some [.t_unary_op, .t_res, .t_out] else
  if k = "expr_prepost_4" then some [.t_value, .t_out] else
  if k = "funcbody_intro" then some [.t_prog, .t_string] else
  if k = "literal_string" then some [.t_string] else
  if k = "spec_construct" then some [.t_object_loc, (.seq .t_value)] else
  if k = "spec_get_value" then some [.t_resvalue] else
  if k = "spec_list_expr" then some [(.seq .t_expr)] else
  if k = "spec_put_value" then some [.t_resvalue, .t_value] else
  if k = "spec_to_number" then some [.t_value] else
  if k = "spec_to_object" then some [.t_value] else
  if k = "spec_to_string" then some [.t_value] else
  if k = "spec_to_uint32" then some [.t_value] else
  if k = "stat_for_var_1" then some [.t_out, (.seq .t_label), (.opt .t_expr), (.opt .t_expr), .t_stat] else
  none

private def findArgs15 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "env_record_decl" then some [.t_decl_env_record] else
  if k = "expr_function_1" then some [.t_string, (.seq .t_string), .t_funcbody, .t_env_loc, (.seq .t_env_loc), .t_out] else
  if k = "expr_function_2" then some [.t_string, .t_env_loc, .t_out] else
  if k = "expr_function_3" then some [.t_object_loc, .t_out] else
  if k = "expr_identifier" then some [.t_string] else
  if k = "expr_shift_op_1" then some [.t_bits, (.reply .t_int), .t_value] else
  if k = "expr_shift_op_2" then some [.t_bits, .t_int, (.reply .t_int)] else
  if k = "expr_unary_op_1" then some [.t_unary_op, (.reply .t_value)] else
  if k = "expr_unary_op_2" then some [.t_unary_op, .t_value] else
  if k = "spec_error_spec" then some [.t_native_error] else
  if k = "spec_object_get" then some [.t_object_loc, .t_string] else
  if k = "spec_object_put" then some [.t_object_loc, .t_string, .t_value, .t_bool] else
  if k = "spec_to_boolean" then some [.t_value] else
  if k = "spec_to_int32_1" then some [.t_out] else
  if k = "spec_to_integer" then some [.t_value] else
  if k = "stat_do_while_1" then some [(.seq .t_label), .t_stat, .t_expr, .t_resvalue] else
  if k = "stat_do_while_2" then some [(.seq .t_label), .t_stat, .t_expr, .t_resvalue, .t_out] else
  if k = "stat_do_while_3" then some [(.seq .t_label), .t_stat, .t_expr, .t_resvalue, .t_res] else
  if k = "stat_do_while_4" then some [(.seq .t_label), .t_stat, .t_expr, .t_resvalue, .t_res] else
  if k = "stat_do_while_5" then some [(.seq .t_label), .t_stat, .t_expr, .t_resvalue, .t_res] else
  if k = "stat_do_while_6" then some [(.seq .t_label), .t_stat, .t_expr, .t_resvalue] else
  if k = "stat_do_while_7" then some [(.seq .t_label), .t_stat, .t_expr, .t_resvalue, (.reply .t_value)] else
  if k = "stat_var_decl_1" then some [.t_out, (.seq (.pair .t_string (.opt .t_expr)))] else
  none

private def findArgs16 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "expr_binary_op_1" then some [.t_binary_op, (.reply .t_value), .t_expr] else
  if k = "expr_binary_op_2" then some [.t_binary_op, .t_value, (.reply .t_value)] else
  if k = "expr_binary_op_3" then some [.t_binary_op, .t_value, .t_value] else
  if k = "expr_conditional" then some [.t_expr, .t_expr, .t_expr] else
  if k = "expr_lazy_op_2_1" then some [(.reply .t_value)] else
  if k = "spec_build_error" then some [.t_value, .t_value] else
  if k = "spec_construct_1" then some [.t_construct, .t_object_loc, (.seq .t_value)] else
  if k = "spec_list_expr_1" then some [(.seq .t_value), (.seq .t_expr)] else
  if k = "spec_list_expr_2" then some [(.seq .t_value), (.reply .t_value), (.seq .t_expr)] else
  if k = "spec_to_number_1" then some [.t_out] else
  if k = "spec_to_string_1" then some [.t_out] else
  if k = "spec_to_uint32_1" then some [.t_out] else
  none

private def findArgs17 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "element_func_decl" then some [.t_string, (.seq .t_string), .t_funcbody] else
  if k = "env_record_object" then some [.t_object_loc, .t_bool] else
  if k = "expr_bitwise_op_1" then some [.t_bits, (.reply .t_int), .t_value] else
  if k = "expr_bitwise_op_2" then some [.t_bits, .t_int, (.reply .t_int)] else
  if k = "expr_identifier_1" then some [(.reply .t_ref)] else
  if k = "expr_object_3_get" then some [.t_object_loc, .t_string, .t_out, (.seq (.pair .t_propname .t_propbody))] else
  if k = "expr_object_3_set" then some [.t_object_loc, .t_string, .t_out, (.seq (.pair .t_propname .t_propbody))] else
  if k = "expr_object_3_val" then some [.t_object_loc, .t_string, (.reply .t_value), (.seq (.pair .t_propname .t_propbody))] else
  if k = "spec_binding_inst" then some [.t_codetype, (.opt .t_object_loc), .t_prog, (.seq .t_value)] else
  if k = "spec_call_default" then some [.t_object_loc, .t_value, (.seq .t_value)] else
  if k = "spec_error_or_cst" then some [.t_bool, .t_native_error, .t_value] else
  if k = "spec_error_spec_1" then some [.t_out] else
  if k = "spec_object_get_1" then some [.t_builtin_get, .t_value, .t_object_loc, .t_string] else
  if k = "spec_object_get_2" then some [.t_value, (.reply .t_full_descriptor)] else
  if k = "spec_object_get_3" then some [.t_value, .t_value] else
  if k = "spec_object_put_1" then some [.t_builtin_put, .t_value, .t_object_loc, .t_string, .t_value, .t_bool] else
  if k = "spec_object_put_2" then some [.t_value, .t_object_loc, .t_string, .t_value, .t_bool, .t_out] else
  if k = "spec_object_put_3" then some [.t_value, .t_object_loc, .t_string, .t_value, .t_bool, (.reply .t_full_descriptor)] else
  if k = "spec_object_put_4" then some [.t_value, .t_object_loc, .t_string, .t_value, .t_bool, (.reply .t_full_descriptor)] else
  if k = "spec_object_put_5" then some [.t_out] else
  if k = "spec_to_integer_1" then some [.t_out] else
  if k = "spec_to_primitive" then some [.t_value, (.opt .t_preftype)] else
  none

private def findArgs18 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "construct_prealloc" then some [.t_prealloc] else
  if k = "expr_conditional_1" then some [(.reply .t_value), .t_expr, .t_expr] else
  if k = "expr_conditional_2" then some [(.reply .t_value)] else
  if k = "expr_puremath_op_1" then some [.t_math, (.reply (.pair .t_value .t_value))] else
  if k = "spec_build_error_1" then some [.t_object_loc, .t_value] else
  if k = "spec_build_error_2" then some [.t_object_loc, .t_out] else
  if k = "spec_call_prealloc" then some [.t_prealloc, .t_value, (.seq .t_value)] else
  if k = "spec_convert_twice" then some [.t_ext_expr, .t_ext_expr] else
  if k = "spec_error_or_void" then some [.t_bool, .t_native_error] else
  if k = "spec_object_delete" then some [.t_object_loc, .t_string, .t_bool] else
  if k = "spec_to_descriptor" then some [.t_value] else
  if k = "stat_var_decl_item" then some [(.pair .t_string (.opt .t_expr))] else
  if k = "switchclause_intro" then some [.t_expr, (.seq .t_stat)] else
  none

private def findArgs19 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "expr_binary_op_in_1" then some [.t_object_loc, .t_out] else
  if k = "expr_unary_op_neg_1" then some [.t_out] else
  if k = "expr_unary_op_not_1" then some [.t_out] else
  if k = "ref_base_type_value" then some [.t_value] else
  if k = "spec_args_obj_get_1" then some [.t_value, .t_object_loc, .t_string, .t_object_loc, (.reply .t_full_descriptor)] else
  if k = "spec_binding_inst_1" then some [.t_codetype, (.opt .t_object_loc), .t_prog, (.seq .t_value), .t_env_loc] else
  if k = "spec_binding_inst_2" then some [.t_codetype, .t_object_loc, .t_prog, (.seq .t_string), (.seq .t_value), .t_env_loc, .t_out] else
  if k = "spec_binding_inst_3" then some [.t_codetype, (.opt .t_object_loc), .t_prog, (.seq .t_string), (.seq .t_value), .t_env_loc] else
  if k = "spec_binding_inst_4" then some [.t_codetype, (.opt .t_object_loc), .t_prog, (.seq .t_string), (.seq .t_value), .t_bool, .t_env_loc, .t_out] else
  if k = "spec_binding_inst_5" then some [.t_codetype, (.opt .t_object_loc), .t_prog, (.seq .t_string), (.seq .t_value), .t_bool, .t_env_loc] else
  if k = "spec_binding_inst_6" then some [.t_codetype, (.opt .t_object_loc), .t_prog, (.seq .t_string), (.seq .t_value), .t_bool, .t_env_loc, .t_out] else
  if k = "spec_binding_inst_7" then some [.t_prog, .t_bool, .t_env_loc, .t_out] else
  if k = "spec_binding_inst_8" then some [.t_prog, .t_bool, .t_env_loc] else
  if k = "spec_call_default_1" then some [.t_object_loc] else
  if k = "spec_call_default_2" then some [(.opt .t_funcbody)] else
  if k = "spec_call_default_3" then some [.t_out] else
  if k = "spec_expr_get_value" then some [.t_expr] else
  if k = "spec_function_get_1" then some [.t_object_loc, .t_string, .t_out] else
  if k = "spec_object_can_put" then some [.t_object_loc, .t_string] else
  if k = "spec_prim_value_get" then some [.t_value, .t_string] else
  if k = "spec_prim_value_put" then some [.t_value, .t_string, .t_value, .t_bool] else
  none

private def findArgs20 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "expr_binary_op_add_1" then some [(.reply (.pair .t_value .t_value))] else
  if k = "expr_inequality_op_1" then some [.t_bool, .t_bool, .t_value, .t_value] else
  if k = "expr_inequality_op_2" then some [.t_bool, .t_bool, (.reply (.pair .t_value .t_value))] else
  if k = "spec_convert_twice_1" then some [.t_out, .t_ext_expr] else
  if k = "spec_convert_twice_2" then some [.t_value, .t_out] else
  if k = "spec_from_descriptor" then some [(.reply .t_full_descriptor)] else
  if k = "spec_make_arg_getter" then some [.t_string, (.seq .t_env_loc)] else
  if k = "spec_make_arg_setter" then some [.t_string, (.seq .t_env_loc)] else
  if k = "spec_object_delete_1" then some [.t_builtin_delete, .t_object_loc, .t_string, .t_bool] else
  if k = "spec_object_delete_2" then some [.t_object_loc, .t_string, .t_bool, (.reply .t_full_descriptor)] else
  if k = "spec_object_get_prop" then some [.t_object_loc, .t_string] else
  if k = "spec_object_has_prop" then some [.t_object_loc, .t_string] else
  if k = "spec_prim_new_object" then some [.t_prim] else
  if k = "spec_to_descriptor_7" then some [.t_object_loc, .t_descriptor] else
  if k = "stat_var_decl_item_1" then some [.t_string, (.reply .t_ref), .t_expr] else
  if k = "stat_var_decl_item_2" then some [.t_string, .t_ref, (.reply .t_value)] else
  if k = "stat_var_decl_item_3" then some [.t_string, .t_out] else
  if k = "switchbody_nodefault" then some [(.seq .t_switchclause)] else
  none

private def findArgs21 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "expr_array_add_length" then some [.t_object_loc, .t_int, .t_out] else
  if k = "ref_base_type_env_loc" then some [.t_env_loc] else
  if k = "spec_call_array_new_1" then some [(.seq .t_value)] else
  if k = "spec_call_array_new_2" then some [.t_object_loc, (.seq .t_value)] else
  if k = "spec_call_array_new_3" then some [.t_object_loc, (.seq .t_value), .t_int] else
  if k = "spec_call_global_eval" then some [.t_bool, (.seq .t_value)] else
  if k = "spec_construct_bool_1" then some [.t_out] else
  if k = "spec_expr_get_value_1" then some [.t_out] else
  if k = "spec_object_can_put_1" then some [.t_builtin_can_put, .t_object_loc, .t_string] else
  if k = "spec_object_can_put_2" then some [.t_object_loc, .t_string, (.reply .t_full_descriptor)] else
  if k = "spec_object_can_put_4" then some [.t_object_loc, .t_string, .t_value] else
  if k = "spec_object_can_put_5" then some [.t_object_loc, (.reply .t_full_descriptor)] else
  if k = "spec_object_can_put_6" then some [.t_attributes_data, .t_bool] else
  if k = "spec_prim_value_get_1" then some [.t_value, .t_string, .t_out] else
  if k = "spec_prim_value_put_1" then some [.t_prim, .t_string, .t_value, .t_bool, .t_out] else
  if k = "spec_to_descriptor_1a" then some [.t_object_loc, .t_descriptor] else
  if k = "spec_to_descriptor_1b" then some [.t_out, .t_object_loc, .t_descriptor] else
  if k = "spec_to_descriptor_1c" then some [.t_out, .t_object_loc, .t_descriptor] else
  if k = "spec_to_descriptor_2a" then some [.t_object_loc, .t_descriptor] else
  if k = "spec_to_descriptor_2b" then some [.t_out, .t_object_loc, .t_descriptor] else
  if k = "spec_to_descriptor_2c" then some [.t_out, .t_object_loc, .t_descriptor] else
  if k = "spec_to_descriptor_3a" then some [.t_object_loc, .t_descriptor] else
  if k = "spec_to_descriptor_3b" then some [.t_out, .t_object_loc, .t_descriptor] else
  if k = "spec_to_descriptor_3c" then some [.t_out, .t_object_loc, .t_descriptor] else
  if k = "spec_to_descriptor_4a" then some [.t_object_loc, .t_descriptor] else
  if k = "spec_to_descriptor_4b" then some [.t_out, .t_object_loc, .t_descriptor] else
  if k = "spec_to_descriptor_4c" then some [.t_out, .t_object_loc, .t_descriptor] else
  if k = "spec_to_descriptor_5a" then some [.t_object_loc, .t_descriptor] else
  if k = "spec_to_descriptor_5b" then some [.t_out, .t_object_loc, .t_descriptor] else
  if k = "spec_to_descriptor_5c" then some [.t_out, .t_object_loc, .t_descriptor] else
  if k = "spec_to_descriptor_6a" then some [.t_object_loc, .t_descriptor] else
  if k = "spec_to_descriptor_6b" then some [.t_out, .t_object_loc, .t_descriptor] else
  if k = "spec_to_descriptor_6c" then some [.t_out, .t_object_loc, .t_descriptor] else
  if k = "stat_switch_default_5" then some [.t_value, .t_resvalue, (.seq .t_stat), (.seq .t_switchclause)] else
  if k = "stat_switch_default_6" then some [.t_out, (.seq .t_switchclause)] else
  if k = "stat_switch_default_7" then some [.t_resvalue, (.seq .t_switchclause)] else
  if k = "stat_switch_default_8" then some [.t_resvalue, .t_out, (.seq .t_switchclause)] else
  none

private def findArgs22 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_args_obj_delete_1" then some [.t_object_loc, .t_string, .t_bool, .t_object_loc, (.reply .t_full_descriptor)] else
  if k = "spec_args_obj_delete_2" then some [.t_object_loc, .t_string, .t_bool, .t_object_loc, .t_full_descriptor, .t_out] else
  if k = "spec_args_obj_delete_3" then some [.t_out] else
  if k = "spec_args_obj_delete_4" then some [.t_bool] else
  if k = "spec_call_object_new_1" then some [.t_value] else
  if k = "spec_construct_default" then some [.t_object_loc, (.seq .t_value)] else
  if k = "spec_from_descriptor_1" then some [.t_attributes, .t_out] else
  if k = "spec_from_descriptor_2" then some [.t_object_loc, .t_attributes_data, .t_out] else
  if k = "spec_from_descriptor_3" then some [.t_object_loc, .t_attributes_accessor, .t_out] else
  if k = "spec_from_descriptor_4" then some [.t_object_loc, .t_attributes, .t_out] else
  if k = "spec_from_descriptor_5" then some [.t_object_loc, .t_attributes, .t_out] else
  if k = "spec_from_descriptor_6" then some [.t_object_loc, .t_out] else
  if k = "spec_get_value_ref_b_1" then some [.t_out] else
  if k = "spec_get_value_ref_c_1" then some [.t_out] else
  if k = "spec_object_get_prop_1" then some [.t_builtin_get_prop, .t_object_loc, .t_string] else
  if k = "spec_object_get_prop_2" then some [.t_object_loc, .t_string, (.reply .t_full_descriptor)] else
  if k = "spec_object_get_prop_3" then some [.t_object_loc, .t_string, .t_value] else
  if k = "spec_object_has_prop_1" then some [.t_builtin_has_prop, .t_object_loc, .t_string] else
  if k = "spec_object_has_prop_2" then some [(.reply .t_full_descriptor)] else
  if k = "switchbody_withdefault" then some [(.seq .t_switchclause), (.seq .t_stat), (.seq .t_switchclause)] else
  none

private def findArgs23 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "expr_array_add_length_0" then some [.t_object_loc, .t_int] else
  if k = "expr_array_add_length_1" then some [.t_object_loc, .t_int, .t_out] else
  if k = "expr_array_add_length_2" then some [.t_object_loc, (.reply .t_int), .t_int] else
  if k = "expr_array_add_length_3" then some [.t_object_loc, (.reply .t_int)] else
  if k = "expr_array_add_length_4" then some [.t_object_loc, .t_out] else
  if k = "spec_call_global_eval_1" then some [.t_bool, .t_value] else
  if k = "spec_call_global_eval_2" then some [.t_prog] else
  if k = "spec_call_global_eval_3" then some [.t_out] else
  if k = "spec_call_object_call_1" then some [.t_value, (.seq .t_value)] else
  if k = "spec_call_object_seal_1" then some [.t_value] else
  if k = "spec_call_object_seal_2" then some [.t_object_loc, (.seq .t_string)] else
  if k = "spec_call_object_seal_3" then some [.t_object_loc, .t_string, (.seq .t_string), (.reply .t_full_descriptor)] else
  if k = "spec_call_object_seal_4" then some [.t_object_loc, (.seq .t_string), .t_out] else
  if k = "spec_construct_number_1" then some [.t_out] else
  if k = "spec_construct_prealloc" then some [.t_prealloc, (.seq .t_value)] else
  if k = "spec_construct_string_1" then some [.t_value] else
  if k = "spec_construct_string_2" then some [.t_out] else
  if k = "spec_entering_eval_code" then some [.t_bool, .t_funcbody, .t_ext_expr] else
  if k = "spec_entering_func_code" then some [.t_object_loc, .t_value, (.seq .t_value), .t_ext_expr] else
  if k = "stat_switch_default_A_1" then some [.t_bool, .t_value, .t_resvalue, (.seq .t_switchclause), (.seq .t_stat), (.seq .t_switchclause)] else
  if k = "stat_switch_default_A_2" then some [(.reply .t_value), .t_value, .t_resvalue, (.seq .t_stat), (.seq .t_switchclause), (.seq .t_stat), (.seq .t_switchclause)] else
  if k = "stat_switch_default_A_3" then some [.t_bool, .t_value, .t_resvalue, (.seq .t_stat), (.seq .t_switchclause), (.seq .t_stat), (.seq .t_switchclause)] else
  if k = "stat_switch_default_A_4" then some [.t_resvalue, .t_value, (.seq .t_stat), (.seq .t_switchclause), (.seq .t_stat), (.seq .t_switchclause)] else
  if k = "stat_switch_default_A_5" then some [.t_resvalue, .t_out, .t_value, (.seq .t_switchclause), (.seq .t_stat), (.seq .t_switchclause)] else
  if k = "stat_switch_default_B_1" then some [.t_value, .t_resvalue, (.seq .t_stat), (.seq .t_switchclause)] else
  if k = "stat_switch_default_B_2" then some [(.reply .t_value), .t_value, .t_resvalue, (.seq .t_stat), (.seq .t_stat), (.seq .t_switchclause)] else
  if k = "stat_switch_default_B_3" then some [.t_bool, .t_value, .t_resvalue, (.seq .t_stat), (.seq .t_stat), (.seq .t_switchclause)] else
  if k = "stat_switch_default_B_4" then some [.t_out, (.seq .t_stat), (.seq .t_switchclause)] else
  if k = "stat_switch_nodefault_1" then some [.t_value, .t_resvalue, (.seq .t_switchclause)] else
  if k = "stat_switch_nodefault_2" then some [(.reply .t_value), .t_value, .t_resvalue, (.seq .t_stat), (.seq .t_switchclause)] else
  if k = "stat_switch_nodefault_3" then some [.t_bool, .t_value, .t_resvalue, (.seq .t_stat), (.seq .t_switchclause)] else
  if k = "stat_switch_nodefault_4" then some [.t_out, (.seq .t_switchclause)] else
  if k = "stat_switch_nodefault_5" then some [.t_resvalue, (.seq .t_switchclause)] else
  if k = "stat_switch_nodefault_6" then some [.t_resvalue, .t_out, (.seq .t_switchclause)] else
  none

private def findArgs24 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_construct_default_1" then some [.t_object_loc, (.seq .t_value), .t_out] else
  if k = "spec_construct_default_2" then some [.t_object_loc, .t_out] else
  if k = "spec_expr_get_value_conv" then some [.t_conv, .t_expr] else
  if k = "spec_object_get_own_prop" then some [.t_object_loc, .t_string] else
  if k = "spec_object_has_instance" then some [.t_object_loc, .t_value] else
  none

private def findArgs25 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "expr_binary_op_disequal_1" then some [.t_out] else
  if k = "spec_arguments_object_map" then some [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool] else
  if k = "spec_binding_inst_arg_obj" then some [.t_object_loc, (.seq .t_string), (.seq .t_value), .t_env_loc, .t_bool] else
  if k = "spec_call_global_is_nan_1" then some [.t_out] else
  if k = "spec_call_object_create_1" then some [.t_value, .t_value] else
  if k = "spec_call_object_create_2" then some [.t_out, .t_value, .t_value] else
  if k = "spec_call_object_create_3" then some [.t_object_loc, .t_value] else
  if k = "spec_call_object_freeze_1" then some [.t_value] else
  if k = "spec_call_object_freeze_2" then some [.t_object_loc, (.seq .t_string)] else
  if k = "spec_call_object_freeze_3" then some [.t_object_loc, .t_string, (.seq .t_string), (.reply .t_full_descriptor)] else
  if k = "spec_call_object_freeze_4" then some [.t_object_loc, .t_string, (.seq .t_string), .t_full_descriptor] else
  if k = "spec_call_object_freeze_5" then some [.t_object_loc, (.seq .t_string), .t_out] else
  if k = "spec_entering_eval_code_1" then some [.t_funcbody, .t_ext_expr, .t_bool] else
  if k = "spec_entering_eval_code_2" then some [.t_out, .t_ext_expr] else
  if k = "spec_entering_func_code_1" then some [.t_object_loc, (.seq .t_value), .t_funcbody, .t_value, .t_bool, .t_ext_expr] else
  if k = "spec_entering_func_code_2" then some [.t_object_loc, (.seq .t_value), .t_funcbody, .t_out, .t_ext_expr] else
  if k = "spec_entering_func_code_3" then some [.t_object_loc, (.seq .t_value), .t_bool, .t_funcbody, .t_value, .t_ext_expr] else
  if k = "spec_entering_func_code_4" then some [.t_out, .t_ext_expr] else
  if k = "spec_function_proto_apply" then some [.t_object_loc, .t_value, .t_value] else
  if k = "spec_object_default_value" then some [.t_object_loc, (.opt .t_preftype)] else
  none

private def findArgs26 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_call_array_is_array_1" then some [.t_value] else
  if k = "spec_call_array_proto_join" then some [.t_out, (.seq .t_value)] else
  if k = "spec_call_string_non_empty" then some [.t_out] else
  if k = "spec_expr_get_value_conv_1" then some [.t_conv, (.reply .t_value)] else
  if k = "spec_expr_get_value_conv_2" then some [.t_out] else
  if k = "spec_function_proto_bind_1" then some [.t_object_loc, .t_value, (.seq .t_value)] else
  if k = "spec_function_proto_bind_2" then some [.t_object_loc, .t_value, (.seq .t_value)] else
  if k = "spec_function_proto_bind_3" then some [.t_object_loc, (.reply .t_int)] else
  if k = "spec_function_proto_bind_4" then some [.t_object_loc, .t_int] else
  if k = "spec_function_proto_bind_5" then some [.t_object_loc] else
  if k = "spec_function_proto_bind_6" then some [.t_object_loc, .t_out] else
  if k = "spec_function_proto_bind_7" then some [.t_object_loc, .t_out] else
  if k = "spec_object_get_own_prop_1" then some [.t_builtin_get_own_prop, .t_object_loc, .t_string] else
  if k = "spec_object_get_own_prop_2" then some [.t_object_loc, .t_string, (.opt .t_attributes)] else
  if k = "spec_object_has_instance_1" then some [.t_builtin_has_instance, .t_object_loc, .t_value] else
  if k = "spec_string_get_own_prop_1" then some [.t_object_loc, .t_string, (.reply .t_full_descriptor)] else
  if k = "spec_string_get_own_prop_2" then some [.t_object_loc, .t_string, (.reply .t_int)] else
  if k = "spec_string_get_own_prop_3" then some [.t_object_loc, .t_string, .t_out] else
  if k = "spec_string_get_own_prop_4" then some [.t_string, .t_string] else
  if k = "spec_string_get_own_prop_5" then some [.t_string, (.reply .t_int)] else
  if k = "spec_string_get_own_prop_6" then some [.t_string, .t_int, .t_int] else
  none

private def findArgs27 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "expr_binary_op_add_string_1" then some [(.reply (.pair .t_value .t_value))] else
  if k = "expr_unary_op_bitwise_not_1" then some [(.reply .t_int)] else
  if k = "spec_arguments_object_map_1" then some [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool, .t_out] else
  if k = "spec_arguments_object_map_2" then some [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool, .t_object_loc, (.seq .t_string), .t_int] else
  if k = "spec_arguments_object_map_3" then some [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool, .t_object_loc, (.seq .t_string), .t_int, .t_out] else
  if k = "spec_arguments_object_map_4" then some [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool, .t_object_loc, (.seq .t_string), .t_int, .t_string] else
  if k = "spec_arguments_object_map_5" then some [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool, .t_object_loc, (.seq .t_string), .t_int, .t_string, .t_out] else
  if k = "spec_arguments_object_map_6" then some [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool, .t_object_loc, (.seq .t_string), .t_int, .t_object_loc, .t_out] else
  if k = "spec_arguments_object_map_7" then some [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool, .t_object_loc, (.seq .t_string), .t_int, .t_out] else
  if k = "spec_arguments_object_map_8" then some [.t_object_loc, .t_object_loc, (.seq .t_string)] else
  if k = "spec_binding_inst_arg_obj_1" then some [.t_env_loc, .t_bool, .t_out] else
  if k = "spec_binding_inst_arg_obj_2" then some [.t_env_loc, .t_object_loc, .t_out] else
  if k = "spec_binding_inst_var_decls" then some [.t_env_loc, (.seq .t_string), .t_bool, .t_bool] else
  if k = "spec_call_array_proto_pop_1" then some [.t_out] else
  if k = "spec_call_array_proto_pop_2" then some [.t_object_loc, .t_out] else
  if k = "spec_call_array_proto_pop_3" then some [.t_object_loc, (.reply .t_int)] else
  if k = "spec_check_object_coercible" then some [.t_value] else
  if k = "spec_construct_1_after_bind" then some [.t_object_loc, (.seq .t_value), .t_object_loc] else
  if k = "spec_create_new_function_in" then some [.t_execution_ctx, (.seq .t_string), .t_funcbody] else
  if k = "spec_env_record_has_binding" then some [.t_env_loc, .t_string] else
  if k = "spec_function_proto_apply_1" then some [.t_object_loc, .t_value, .t_object_loc, .t_out] else
  if k = "spec_function_proto_apply_2" then some [.t_object_loc, .t_value, .t_object_loc, (.reply .t_int)] else
  if k = "spec_function_proto_apply_3" then some [.t_object_loc, .t_value, (.reply (.seq .t_value))] else
  if k = "spec_object_default_value_1" then some [.t_builtin_default_value, .t_object_loc, (.opt .t_preftype)] else
  if k = "spec_object_default_value_2" then some [.t_object_loc, .t_preftype, .t_preftype] else
  if k = "spec_object_default_value_3" then some [.t_object_loc, .t_preftype] else
  if k = "spec_object_define_own_prop" then some [.t_object_loc, .t_string, .t_descriptor, .t_bool] else
  none

private def findArgs28 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_args_obj_get_own_prop_1" then some [.t_object_loc, .t_string, (.reply .t_full_descriptor)] else
  if k = "spec_args_obj_get_own_prop_2" then some [.t_object_loc, .t_string, .t_object_loc, .t_full_descriptor, (.reply .t_full_descriptor)] else
  if k = "spec_args_obj_get_own_prop_3" then some [.t_full_descriptor, .t_out] else
  if k = "spec_args_obj_get_own_prop_4" then some [.t_full_descriptor] else
  if k = "spec_call_array_is_array_2_3" then some [.t_string] else
  if k = "spec_call_array_new_single_1" then some [.t_value] else
  if k = "spec_call_array_new_single_2" then some [.t_object_loc, .t_value] else
  if k = "spec_call_array_new_single_3" then some [.t_object_loc, .t_number, (.reply .t_int)] else
  if k = "spec_call_array_new_single_4" then some [.t_object_loc, .t_int] else
  if k = "spec_call_array_proto_join_1" then some [.t_object_loc, .t_out, (.seq .t_value)] else
  if k = "spec_call_array_proto_join_2" then some [.t_object_loc, (.reply .t_int), (.seq .t_value)] else
  if k = "spec_call_array_proto_join_3" then some [.t_object_loc, .t_int, .t_value] else
  if k = "spec_call_array_proto_join_4" then some [.t_object_loc, .t_int, .t_out] else
  if k = "spec_call_array_proto_join_5" then some [.t_object_loc, .t_int, .t_string, (.reply .t_string)] else
  if k = "spec_call_array_proto_push_1" then some [.t_out, (.seq .t_value)] else
  if k = "spec_call_array_proto_push_2" then some [.t_object_loc, (.seq .t_value), .t_out] else
  if k = "spec_call_array_proto_push_3" then some [.t_object_loc, (.seq .t_value), (.reply .t_int)] else
  if k = "spec_call_array_proto_push_4" then some [.t_object_loc, (.seq .t_value), .t_int] else
  if k = "spec_call_array_proto_push_5" then some [.t_object_loc, .t_value] else
  if k = "spec_call_array_proto_push_6" then some [.t_value, .t_out] else
  if k = "spec_call_global_is_finite_1" then some [.t_out] else
  if k = "spec_call_object_is_frozen_1" then some [.t_value] else
  if k = "spec_call_object_is_frozen_2" then some [.t_object_loc, (.seq .t_string)] else
  if k = "spec_call_object_is_frozen_3" then some [.t_object_loc, (.seq .t_string), (.reply .t_full_descriptor)] else
  if k = "spec_call_object_is_frozen_4" then some [.t_object_loc, (.seq .t_string), .t_full_descriptor] else
  if k = "spec_call_object_is_frozen_5" then some [.t_object_loc, (.seq .t_string), .t_full_descriptor] else
  if k = "spec_call_object_is_sealed_1" then some [.t_value] else
  if k = "spec_call_object_is_sealed_2" then some [.t_object_loc, (.seq .t_string)] else
  if k = "spec_call_object_is_sealed_3" then some [.t_object_loc, (.seq .t_string), (.reply .t_full_descriptor)] else
  if k = "spec_create_arguments_object" then some [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool] else
  if k = "spec_function_has_instance_1" then some [.t_object_loc, .t_out] else
  if k = "spec_function_has_instance_2" then some [.t_object_loc, .t_object_loc] else
  if k = "spec_function_has_instance_3" then some [.t_object_loc, .t_value] else
  none

private def findArgs29 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_binding_inst_var_decls_1" then some [.t_env_loc, .t_string, (.seq .t_string), .t_bool, .t_bool, .t_out] else
  if k = "spec_binding_inst_var_decls_2" then some [.t_env_loc, (.seq .t_string), .t_bool, .t_bool, .t_out] else
  if k = "spec_creating_function_object" then some [(.seq .t_string), .t_funcbody, (.seq .t_env_loc), .t_bool] else
  if k = "spec_env_record_has_binding_1" then some [.t_env_loc, .t_string, .t_env_record] else
  if k = "spec_object_define_own_prop_1" then some [.t_builtin_define_own_prop, .t_object_loc, .t_string, .t_descriptor, .t_bool] else
  if k = "spec_object_define_own_prop_2" then some [.t_object_loc, .t_string, .t_descriptor, .t_bool, (.reply .t_full_descriptor)] else
  if k = "spec_object_define_own_prop_3" then some [.t_object_loc, .t_string, .t_descriptor, .t_bool, .t_full_descriptor, .t_bool] else
  if k = "spec_object_define_own_prop_4" then some [.t_object_loc, .t_string, .t_attributes, .t_descriptor, .t_bool] else
  if k = "spec_object_define_own_prop_5" then some [.t_object_loc, .t_string, .t_attributes, .t_descriptor, .t_bool] else
  none

private def findArgs30 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_call_object_define_prop_1" then some [.t_value, .t_value, .t_value] else
  if k = "spec_call_object_define_prop_2" then some [.t_object_loc, .t_out, .t_value] else
  if k = "spec_call_object_define_prop_3" then some [.t_object_loc, .t_string, (.reply .t_descriptor)] else
  if k = "spec_call_object_define_prop_4" then some [.t_object_loc, .t_out] else
  if k = "spec_create_arguments_object_1" then some [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool, .t_object_loc, .t_out] else
  if k = "spec_create_arguments_object_2" then some [.t_object_loc, .t_bool, .t_object_loc, .t_out] else
  if k = "spec_create_arguments_object_3" then some [.t_object_loc, .t_value, .t_attributes, .t_out] else
  if k = "spec_create_arguments_object_4" then some [.t_object_loc, .t_out] else
  if k = "spec_env_record_delete_binding" then some [.t_env_loc, .t_string] else
  if k = "spec_object_define_own_prop_6a" then some [.t_object_loc, .t_string, .t_attributes, .t_descriptor, .t_bool] else
  if k = "spec_object_define_own_prop_6b" then some [.t_object_loc, .t_string, .t_attributes, .t_descriptor, .t_bool] else
  if k = "spec_object_define_own_prop_6c" then some [.t_object_loc, .t_string, .t_attributes, .t_descriptor, .t_bool] else
  none

private def findArgs31 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_args_obj_define_own_prop_1" then some [.t_object_loc, .t_string, .t_descriptor, .t_bool, .t_object_loc, (.reply .t_full_descriptor)] else
  if k = "spec_args_obj_define_own_prop_2" then some [.t_object_loc, .t_string, .t_descriptor, .t_bool, .t_object_loc, .t_full_descriptor, .t_out] else
  if k = "spec_args_obj_define_own_prop_3" then some [.t_object_loc, .t_string, .t_descriptor, .t_bool, .t_object_loc, .t_out] else
  if k = "spec_args_obj_define_own_prop_4" then some [.t_object_loc, .t_string, .t_descriptor, .t_bool, .t_object_loc] else
  if k = "spec_args_obj_define_own_prop_5" then some [.t_out] else
  if k = "spec_binding_inst_formal_params" then some [(.seq .t_value), .t_env_loc, (.seq .t_string), .t_bool] else
  if k = "spec_call_array_proto_to_string" then some [.t_out] else
  if k = "spec_call_object_define_props_1" then some [.t_value, .t_value] else
  if k = "spec_call_object_define_props_2" then some [.t_out, .t_object_loc] else
  if k = "spec_call_object_define_props_3" then some [.t_object_loc, .t_object_loc, (.seq .t_string), (.seq (.pair .t_string .t_descriptor))] else
  if k = "spec_call_object_define_props_4" then some [.t_out, .t_object_loc, .t_object_loc, .t_string, (.seq .t_string), (.seq (.pair .t_string .t_descriptor))] else
  if k = "spec_call_object_define_props_5" then some [.t_object_loc, .t_object_loc, .t_string, (.seq .t_string), (.seq (.pair .t_string .t_descriptor)), (.reply .t_descriptor)] else
  if k = "spec_call_object_define_props_6" then some [.t_object_loc, (.seq (.pair .t_string .t_descriptor))] else
  if k = "spec_call_object_define_props_7" then some [.t_out, .t_object_loc, (.seq (.pair .t_string .t_descriptor))] else
  if k = "spec_call_object_get_proto_of_1" then some [.t_value] else
  if k = "spec_creating_function_object_1" then some [.t_bool, .t_object_loc, .t_out] else
  if k = "spec_creating_function_object_2" then some [.t_bool, .t_object_loc, .t_out] else
  if k = "spec_creating_function_object_3" then some [.t_object_loc, .t_out] else
  if k = "spec_creating_function_object_4" then some [.t_object_loc, .t_out] else
  if k = "spec_function_proto_bind_length" then some [.t_object_loc, (.seq .t_value)] else
  if k = "spec_object_default_value_sub_1" then some [.t_object_loc, .t_string, .t_ext_expr] else
  if k = "spec_object_default_value_sub_2" then some [.t_object_loc, .t_out, .t_ext_expr] else
  if k = "spec_object_default_value_sub_3" then some [.t_out, .t_ext_expr] else
  none

private def findArgs32 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_binding_inst_function_decls" then some [.t_env_loc, (.seq .t_funcdecl), .t_bool, .t_bool] else
  if k = "spec_call_array_proto_join_vtsfj" then some [.t_object_loc, .t_int] else
  if k = "spec_call_object_is_extensible_1" then some [.t_value] else
  if k = "spec_env_record_delete_binding_1" then some [.t_env_loc, .t_string, .t_env_record] else
  none

private def findArgs33 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_binding_inst_formal_params_1" then some [(.seq .t_value), .t_env_loc, .t_string, (.seq .t_string), .t_bool, .t_value, .t_out] else
  if k = "spec_binding_inst_formal_params_2" then some [(.seq .t_value), .t_env_loc, .t_string, (.seq .t_string), .t_bool, .t_value, .t_out] else
  if k = "spec_binding_inst_formal_params_3" then some [(.seq .t_value), .t_env_loc, .t_string, (.seq .t_string), .t_bool, .t_value] else
  if k = "spec_binding_inst_formal_params_4" then some [(.seq .t_value), .t_env_loc, (.seq .t_string), .t_bool, .t_out] else
  if k = "spec_call_array_proto_to_string_1" then some [.t_object_loc, .t_out] else
  if k = "spec_call_error_proto_to_string_1" then some [.t_value] else
  if k = "spec_call_error_proto_to_string_2" then some [.t_object_loc, .t_out] else
  if k = "spec_call_error_proto_to_string_3" then some [.t_object_loc, .t_out] else
  if k = "spec_call_error_proto_to_string_4" then some [.t_object_loc, .t_string, .t_out] else
  if k = "spec_call_error_proto_to_string_5" then some [.t_object_loc, .t_string, .t_out] else
  if k = "spec_call_error_proto_to_string_6" then some [.t_object_loc, .t_string, .t_out] else
  if k = "spec_env_record_get_binding_value" then some [.t_env_loc, .t_string, .t_bool] else
  if k = "spec_function_proto_bind_length_1" then some [.t_object_loc, (.seq .t_value)] else
  if k = "spec_function_proto_bind_length_2" then some [(.seq .t_value), .t_out] else
  if k = "spec_function_proto_bind_length_3" then some [(.reply .t_int), (.seq .t_value)] else
  if k = "spec_object_define_own_prop_write" then some [.t_object_loc, .t_string, .t_attributes, .t_descriptor, .t_bool] else
  none

private def findArgs34 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_binding_inst_function_decls_1" then some [.t_env_loc, .t_funcdecl, (.seq .t_funcdecl), .t_bool, .t_bool, .t_out] else
  if k = "spec_binding_inst_function_decls_2" then some [.t_env_loc, .t_funcdecl, (.seq .t_funcdecl), .t_bool, .t_object_loc, .t_bool, .t_out] else
  if k = "spec_binding_inst_function_decls_3" then some [.t_funcdecl, (.seq .t_funcdecl), .t_bool, .t_object_loc, .t_bool, (.reply .t_full_descriptor)] else
  if k = "spec_binding_inst_function_decls_4" then some [.t_env_loc, .t_funcdecl, (.seq .t_funcdecl), .t_bool, .t_object_loc, .t_bool, .t_out] else
  if k = "spec_binding_inst_function_decls_5" then some [.t_env_loc, .t_funcdecl, (.seq .t_funcdecl), .t_bool, .t_object_loc, .t_bool] else
  if k = "spec_binding_inst_function_decls_6" then some [.t_env_loc, (.seq .t_funcdecl), .t_bool, .t_bool, .t_out] else
  if k = "spec_call_array_proto_join_vtsfj_1" then some [.t_object_loc, .t_out] else
  if k = "spec_call_array_proto_join_vtsfj_2" then some [.t_object_loc, .t_out] else
  if k = "spec_call_array_proto_join_vtsfj_3" then some [.t_out] else
  if k = "spec_call_object_proto_to_string_1" then some [.t_value] else
  if k = "spec_call_object_proto_to_string_2" then some [.t_out] else
  if k = "spec_function_proto_apply_get_args" then some [.t_object_loc, .t_int, .t_int] else
  if k = "spec_object_define_own_prop_reject" then some [.t_bool] else
  none

private def findArgs35 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_binding_inst_function_decls_3a" then some [.t_funcdecl, (.seq .t_funcdecl), .t_bool, .t_object_loc, .t_bool, .t_full_descriptor] else
  if k = "spec_call_array_proto_join_elements" then some [.t_object_loc, .t_int, .t_int, .t_string, .t_string] else
  if k = "spec_call_array_proto_pop_3_empty_1" then some [.t_object_loc] else
  if k = "spec_call_array_proto_pop_3_empty_2" then some [.t_out] else
  if k = "spec_creating_function_object_proto" then some [.t_object_loc] else
  if k = "spec_env_record_get_binding_value_1" then some [.t_env_loc, .t_string, .t_bool, .t_env_record] else
  if k = "spec_env_record_get_binding_value_2" then some [.t_string, .t_bool, .t_object_loc, .t_out] else
  if k = "spec_env_record_implicit_this_value" then some [.t_env_loc] else
  if k = "spec_env_record_set_mutable_binding" then some [.t_env_loc, .t_string, .t_value, .t_bool] else
  if k = "spec_lexical_env_get_identifier_ref" then some [(.seq .t_env_loc), .t_string, .t_bool] else
  if k = "spec_object_define_own_prop_array_2" then some [.t_object_loc, .t_string, .t_descriptor, .t_bool, (.reply .t_full_descriptor)] else
  if k = "spec_object_define_own_prop_array_3" then some [.t_object_loc, .t_descriptor, .t_bool, .t_descriptor, .t_int] else
  if k = "spec_object_define_own_prop_array_5" then some [.t_object_loc, .t_string, .t_descriptor, .t_bool] else
  none

private def findArgs36 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_function_proto_apply_get_args_1" then some [.t_object_loc, .t_int, .t_int, .t_out] else
  if k = "spec_function_proto_apply_get_args_2" then some [.t_object_loc, .t_int, .t_int, .t_out] else
  if k = "spec_function_proto_apply_get_args_3" then some [.t_value, (.reply (.seq .t_value))] else
  if k = "spec_object_define_own_prop_array_3c" then some [.t_object_loc, .t_value, (.reply .t_int), .t_descriptor, .t_bool, .t_descriptor, .t_int] else
  if k = "spec_object_define_own_prop_array_3j" then some [.t_object_loc, .t_int, .t_int, .t_descriptor, .t_bool, .t_bool, .t_descriptor] else
  if k = "spec_object_define_own_prop_array_3l" then some [.t_object_loc, .t_int, .t_int, .t_descriptor, .t_bool, .t_bool] else
  if k = "spec_object_define_own_prop_array_4a" then some [.t_object_loc, .t_string, .t_descriptor, .t_bool, .t_descriptor, .t_int] else
  if k = "spec_object_define_own_prop_array_4b" then some [.t_object_loc, .t_string, (.reply .t_int), .t_descriptor, .t_bool, .t_descriptor, .t_int] else
  if k = "spec_object_define_own_prop_array_4c" then some [.t_object_loc, .t_int, .t_descriptor, .t_bool, .t_int, .t_descriptor, .t_out] else
  none

private def findArgs37 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_call_array_proto_join_elements_1" then some [.t_object_loc, .t_int, .t_int, .t_string, .t_string] else
  if k = "spec_call_array_proto_join_elements_2" then some [.t_object_loc, .t_int, .t_int, .t_string, .t_string, (.reply .t_string)] else
  if k = "spec_call_object_prevent_extensions_1" then some [.t_value] else
  if k = "spec_call_object_proto_has_own_prop_1" then some [.t_out, .t_value] else
  if k = "spec_call_object_proto_has_own_prop_2" then some [.t_out, .t_string] else
  if k = "spec_call_object_proto_has_own_prop_3" then some [(.reply .t_full_descriptor)] else
  if k = "spec_creating_function_object_proto_1" then some [.t_object_loc, .t_out] else
  if k = "spec_creating_function_object_proto_2" then some [.t_object_loc, .t_object_loc, .t_out] else
  if k = "spec_env_record_implicit_this_value_1" then some [.t_env_loc, .t_env_record] else
  if k = "spec_env_record_set_mutable_binding_1" then some [.t_env_loc, .t_string, .t_value, .t_bool, .t_env_record] else
  if k = "spec_lexical_env_get_identifier_ref_1" then some [.t_env_loc, (.seq .t_env_loc), .t_string, .t_bool] else
  if k = "spec_lexical_env_get_identifier_ref_2" then some [.t_env_loc, (.seq .t_env_loc), .t_string, .t_bool, .t_out] else
  if k = "spec_object_define_own_prop_array_2_1" then some [.t_object_loc, .t_string, .t_descriptor, .t_bool, .t_descriptor, .t_value] else
  none

private def findArgs38 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_call_array_proto_pop_3_nonempty_1" then some [.t_object_loc, .t_int] else
  if k = "spec_call_array_proto_pop_3_nonempty_2" then some [.t_object_loc, .t_out] else
  if k = "spec_call_array_proto_pop_3_nonempty_3" then some [.t_object_loc, .t_value, .t_out] else
  if k = "spec_call_array_proto_pop_3_nonempty_4" then some [.t_object_loc, .t_value, .t_value, .t_out] else
  if k = "spec_call_array_proto_pop_3_nonempty_5" then some [.t_value, .t_out] else
  if k = "spec_env_record_create_mutable_binding" then some [.t_env_loc, .t_string, (.opt .t_bool)] else
  if k = "spec_object_define_own_prop_array_3d_e" then some [.t_object_loc, .t_out, .t_int, .t_descriptor, .t_bool, .t_descriptor, .t_int] else
  if k = "spec_object_define_own_prop_array_3f_g" then some [.t_object_loc, .t_int, .t_int, .t_descriptor, .t_bool, .t_descriptor] else
  if k = "spec_object_define_own_prop_array_3h_i" then some [.t_object_loc, .t_int, .t_int, .t_descriptor, .t_bool, .t_descriptor] else
  if k = "spec_object_define_own_prop_array_3k_l" then some [.t_object_loc, .t_out, .t_int, .t_int, .t_descriptor, .t_bool, .t_bool, .t_descriptor] else
  if k = "spec_object_define_own_prop_array_3m_n" then some [.t_object_loc, .t_bool] else
  none

private def findArgs39 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_call_array_proto_push_4_nonempty_1" then some [.t_object_loc, (.seq .t_value), .t_int, .t_value] else
  if k = "spec_call_array_proto_push_4_nonempty_2" then some [.t_object_loc, (.seq .t_value), .t_int, .t_value, .t_out] else
  if k = "spec_call_array_proto_push_4_nonempty_3" then some [.t_object_loc, (.seq .t_value), .t_int, .t_value, .t_out] else
  if k = "spec_function_has_instance_after_bind_1" then some [.t_object_loc, .t_value] else
  if k = "spec_function_has_instance_after_bind_2" then some [.t_object_loc, .t_value] else
  if k = "spec_object_define_own_prop_array_3l_ii" then some [.t_object_loc, .t_int, .t_int, .t_descriptor, .t_bool, .t_bool] else
  none

private def findArgs40 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_env_record_create_immutable_binding" then some [.t_env_loc, .t_string] else
  if k = "spec_env_record_create_mutable_binding_1" then some [.t_env_loc, .t_string, .t_bool, .t_env_record] else
  if k = "spec_env_record_create_mutable_binding_2" then some [.t_env_loc, .t_string, .t_bool, .t_object_loc, .t_out] else
  if k = "spec_env_record_create_mutable_binding_3" then some [.t_out] else
  none

private def findArgs41 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_object_define_own_prop_array_3l_ii_1" then some [.t_object_loc, .t_int, .t_int, .t_descriptor, .t_bool, .t_bool, .t_out] else
  if k = "spec_object_define_own_prop_array_3l_ii_2" then some [.t_object_loc, .t_int, .t_int, .t_descriptor, .t_bool, .t_bool, .t_out] else
  none

private def findArgs42 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_call_object_get_own_prop_descriptor_1" then some [.t_value, .t_value] else
  if k = "spec_call_object_get_own_prop_descriptor_2" then some [.t_object_loc, .t_out] else
  if k = "spec_call_object_proto_is_prototype_of_2_1" then some [.t_value, .t_value] else
  if k = "spec_call_object_proto_is_prototype_of_2_2" then some [.t_out, .t_object_loc] else
  if k = "spec_call_object_proto_is_prototype_of_2_3" then some [.t_object_loc, .t_object_loc] else
  if k = "spec_call_object_proto_is_prototype_of_2_4" then some [.t_object_loc, .t_value] else
  if k = "spec_env_record_create_set_mutable_binding" then some [.t_env_loc, .t_string, (.opt .t_bool), .t_value, .t_bool] else
  if k = "spec_object_define_own_prop_array_3l_iii_1" then some [.t_object_loc, .t_int, .t_descriptor, .t_bool, .t_bool] else
  if k = "spec_object_define_own_prop_array_3l_iii_2" then some [.t_object_loc, .t_descriptor, .t_bool, .t_bool] else
  if k = "spec_object_define_own_prop_array_3l_iii_3" then some [.t_object_loc, .t_descriptor, .t_bool] else
  if k = "spec_object_define_own_prop_array_3l_iii_4" then some [.t_object_loc, .t_bool, .t_out] else
  none

private def findArgs43 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_call_object_proto_prop_is_enumerable_1" then some [.t_value, .t_value] else
  if k = "spec_call_object_proto_prop_is_enumerable_2" then some [.t_value, .t_out] else
  if k = "spec_call_object_proto_prop_is_enumerable_3" then some [.t_out, .t_string] else
  if k = "spec_call_object_proto_prop_is_enumerable_4" then some [(.reply .t_full_descriptor)] else
  none

private def findArgs44 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_env_record_create_set_mutable_binding_1" then some [.t_out, .t_env_loc, .t_string, .t_value, .t_bool] else
  if k = "spec_env_record_initialize_immutable_binding" then some [.t_env_loc, .t_string, .t_value] else
  if k = "spec_object_define_own_prop_array_branch_3_4" then some [.t_object_loc, .t_string, .t_descriptor, .t_bool, .t_descriptor, (.reply .t_int)] else
  if k = "spec_object_define_own_prop_array_branch_4_5" then some [.t_object_loc, .t_string, .t_descriptor, .t_bool, .t_descriptor, .t_int] else
  none

private def findArgs46 (k : String) (_p : List Ty) : Option (List Ty) :=
  if k = "spec_object_define_own_prop_array_branch_4_5_a" then some [.t_object_loc, .t_string, (.reply .t_int), .t_descriptor, .t_bool, .t_descriptor, .t_int] else
  if k = "spec_object_define_own_prop_array_branch_4_5_b" then some [.t_object_loc, .t_string, .t_int, .t_out, .t_descriptor, .t_bool, .t_descriptor, .t_int] else
  none

private def findArgs (k : String) (p : List Ty) : Option (List Ty) :=
  if k.utf8ByteSize < 25 then
    if k.utf8ByteSize < 14 then
      if k.utf8ByteSize < 9 then
        if k.utf8ByteSize < 6 then
          if k.utf8ByteSize < 4 then
            findArgs1 k p
          else
            findArgs4 k p
        else
          if k.utf8ByteSize < 7 then
            findArgs6 k p
          else
            if k.utf8ByteSize < 8 then
              findArgs7 k p
            else
              findArgs8 k p
      else
        if k.utf8ByteSize < 11 then
          if k.utf8ByteSize < 10 then
            findArgs9 k p
          else
            findArgs10 k p
        else
          if k.utf8ByteSize < 12 then
            findArgs11 k p
          else
            if k.utf8ByteSize < 13 then
              findArgs12 k p
            else
              findArgs13 k p
    else
      if k.utf8ByteSize < 19 then
        if k.utf8ByteSize < 16 then
          if k.utf8ByteSize < 15 then
            findArgs14 k p
          else
            findArgs15 k p
        else
          if k.utf8ByteSize < 17 then
            findArgs16 k p
          else
            if k.utf8ByteSize < 18 then
              findArgs17 k p
            else
              findArgs18 k p
      else
        if k.utf8ByteSize < 22 then
          if k.utf8ByteSize < 20 then
            findArgs19 k p
          else
            if k.utf8ByteSize < 21 then
              findArgs20 k p
            else
              findArgs21 k p
        else
          if k.utf8ByteSize < 23 then
            findArgs22 k p
          else
            if k.utf8ByteSize < 24 then
              findArgs23 k p
            else
              findArgs24 k p
  else
    if k.utf8ByteSize < 35 then
      if k.utf8ByteSize < 30 then
        if k.utf8ByteSize < 27 then
          if k.utf8ByteSize < 26 then
            findArgs25 k p
          else
            findArgs26 k p
        else
          if k.utf8ByteSize < 28 then
            findArgs27 k p
          else
            if k.utf8ByteSize < 29 then
              findArgs28 k p
            else
              findArgs29 k p
      else
        if k.utf8ByteSize < 32 then
          if k.utf8ByteSize < 31 then
            findArgs30 k p
          else
            findArgs31 k p
        else
          if k.utf8ByteSize < 33 then
            findArgs32 k p
          else
            if k.utf8ByteSize < 34 then
              findArgs33 k p
            else
              findArgs34 k p
    else
      if k.utf8ByteSize < 40 then
        if k.utf8ByteSize < 37 then
          if k.utf8ByteSize < 36 then
            findArgs35 k p
          else
            findArgs36 k p
        else
          if k.utf8ByteSize < 38 then
            findArgs37 k p
          else
            if k.utf8ByteSize < 39 then
              findArgs38 k p
            else
              findArgs39 k p
      else
        if k.utf8ByteSize < 43 then
          if k.utf8ByteSize < 41 then
            findArgs40 k p
          else
            if k.utf8ByteSize < 42 then
              findArgs41 k p
            else
              findArgs42 k p
        else
          if k.utf8ByteSize < 44 then
            findArgs43 k p
          else
            if k.utf8ByteSize < 46 then
              findArgs44 k p
            else
              findArgs46 k p


def expected (k : String) (n : Nat) (s : Ty) : Option (List Ty) :=
  if n = 0 then some [] else findArgs k (parameters s)

/-- For constructors whose representations have a second, intrinsic
projection rule, both schemes must agree on the argument sorts. -/
def Layout (ts : List Ty) : Ty → Prop
  | .seq _ | .reply _ | .t_out => False
  | .opt a => ts = [] ∨ ts = [a]
  | .pair a b => ts = [a,b]
  | _ => True

structure NodeShape (k : String) (ts : List Ty) (s : Ty) : Prop where
  read : expected k ts.length s = some ts
  layout : Layout ts s
  form : ∀ xs : List T, xs.length = ts.length → Form s (.node k xs)

def Checked (k : String) (ts : List Ty) (s : Ty) : Prop :=
  route k ts.length = some (k,ts.length,"node") → NodeShape k ts s

theorem excluded {k ts s routeName}
    (h : route k (List.length ts) = some (k,ts.length,routeName))
    (miss : routeName ≠ "node") : Checked k ts s := by
  intro hit
  rw [h] at hit
  exact False.elim (miss (congrArg (fun p => p.2.2) (Option.some.inj hit)))

theorem NodeShape.view {k ts s u} (h : NodeShape k ts s) (v : View s u) :
    NodeShape k ts u := by
  cases v with
  | same => exact h
  | prog | stat | expr => exact ⟨h.read,trivial,fun _ _ => trivial⟩

end JsProof.JSCert.Typed.SiteModel
