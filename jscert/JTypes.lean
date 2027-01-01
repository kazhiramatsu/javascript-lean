import JConcrete
namespace JsProof.JSCert.Typed
open Concrete
set_option maxHeartbeats 0
set_option maxRecDepth 6000
inductive Ty where
  | t_Type
  | t_attributes
  | t_attributes_accessor
  | t_attributes_data
  | t_binary_op
  | t_bits
  | t_bool
  | t_builtin_can_put
  | t_builtin_default_value
  | t_builtin_define_own_prop
  | t_builtin_delete
  | t_builtin_get
  | t_builtin_get_own_prop
  | t_builtin_get_prop
  | t_builtin_has_instance
  | t_builtin_has_prop
  | t_builtin_put
  | t_call
  | t_codetype
  | t_construct
  | t_conv
  | t_decl_env_record
  | t_descriptor
  | t_element
  | t_env_loc
  | t_env_record
  | t_execution_ctx
  | t_expr
  | t_ext_expr
  | t_ext_prog
  | t_ext_stat
  | t_full_descriptor
  | t_funcbody
  | t_funcdecl
  | t_int
  | t_label
  | t_literal
  | t_math
  | t_mutability
  | t_native_error
  | t_number
  | t_object
  | t_object_loc
  | t_out
  | t_prealloc
  | t_preftype
  | t_prim
  | t_prog
  | t_propbody
  | t_propname
  | t_ref
  | t_ref_base_type
  | t_res
  | t_restype
  | t_resvalue
  | t_specfn
  | t_stat
  | t_state
  | t_string
  | t_switchbody
  | t_switchclause
  | t_type
  | t_unary
  | t_unary_op
  | t_value
  | seq (x : Ty)
  | opt (x : Ty)
  | pair (x y : Ty)
  | slot (x : Ty)
  | predicate (x : Ty)
  | request (x : Ty)
  | reply (x : Ty)

inductive Sign0 : String → List Ty → Ty → Prop where
  | sym36 : Sign0 "%Z" [.t_int] .t_int
  | abs_1 : Sign0 "abs" [.t_int] .t_int
  | JsNumber_modulo_32_1 : Sign0 "JsNumber.modulo_32" [.t_int] .t_int
  | JsNumber_int32_bitwise_not_1 : Sign0 "JsNumber.int32_bitwise_not" [.t_int] .t_int
  | sym37 : Sign0 "%string" [.t_string] .t_string
  | sym38 {a : Ty} : Sign0 "&" [(.seq a), a] (.seq a)
  | sym39 : Sign0 "&&" [.t_bool, .t_bool] .t_bool
  | sym1019 : Sign0 "||" [.t_bool, .t_bool] .t_bool
  | sym40 : Sign0 "+" [.t_int, .t_int] .t_int
  | sym43 : Sign0 "-" [.t_int, .t_int] .t_int
  | sym41 {a : Ty} : Sign0 "++" [(.seq a), (.seq a)] (.seq a)
  | LibList_append_2 {a : Ty} : Sign0 "LibList.append" [(.seq a), (.seq a)] (.seq a)
  | sym42 {a b : Ty} : Sign0 "," [a, b] (.pair a b)
  | sym44 : Sign0 "0" [] .t_int
  | sym45 : Sign0 "1" [] .t_int
  | sym46 : Sign0 "4294967295" [] .t_int
  | sym48 : Sign0 "<" [.t_int, .t_int] .t_bool
  | sym49 : Sign0 "<=" [.t_int, .t_int] .t_bool
  | sym50 : Sign0 ">" [.t_int, .t_int] .t_bool
  | sym51 : Sign0 ">=" [.t_int, .t_int] .t_bool
  | Forall_2 {a : Ty} : Sign0 "Forall" [(.predicate a), (.seq a)] .t_bool
  | JsNumber_add_0 : Sign0 "JsNumber.add" [] .t_math
  | JsNumber_infinity_0 : Sign0 "JsNumber.infinity" [] .t_number
  | JsNumber_nan_0 : Sign0 "JsNumber.nan" [] .t_number
  | JsNumber_neg_infinity_0 : Sign0 "JsNumber.neg_infinity" [] .t_number
  | JsNumber_zero_0 : Sign0 "JsNumber.zero" [] .t_number
  | JsNumber_neg_1 : Sign0 "JsNumber.neg" [.t_number] .t_number
  | convert_number_to_integer_1 : Sign0 "convert_number_to_integer" [.t_number] .t_number
  | JsNumber_of_int_1 : Sign0 "JsNumber.of_int" [.t_int] .t_number
  | JsNumber_to_int32_1 : Sign0 "JsNumber.to_int32" [.t_number] .t_int
  | JsNumber_to_uint32_1 : Sign0 "JsNumber.to_uint32" [.t_number] .t_int
  | JsNumber_to_string_1 : Sign0 "JsNumber.to_string" [.t_number] .t_string
inductive Sign1 : String → List Ty → Ty → Prop where
  | Mem_2 {a : Ty} : Sign1 "Mem" [a, (.seq a)] .t_bool
  | None_0 {a : Ty} : Sign1 "None" [] (.opt a)
  | Some_1 {a : Ty} : Sign1 "Some" [a] (.opt a)
  | String_append_2 : Sign1 "String.append" [.t_string, .t_string] .t_string
  | string_concat_2 : Sign1 "string_concat" [.t_string, .t_string] .t_string
  | String_length_1 : Sign1 "String.length" [.t_string] .t_int
  | ZNth_3 {a : Ty} : Sign1 "ZNth" [.t_int, (.seq a), a] .t_bool
  | abort_1 : Sign1 "abort" [.t_out] .t_bool
  | abrupt_res_1 : Sign1 "abrupt_res" [.t_res] .t_bool
  | add_infos_prog_2 : Sign1 "add_infos_prog" [.t_bool, .t_prog] .t_prog
  | arguments_first_and_rest_2 : Sign1 "arguments_first_and_rest" [(.seq .t_value), (.pair .t_value (.seq .t_value))] .t_bool
  | arguments_from_2 : Sign1 "arguments_from" [(.seq .t_value), (.seq .t_value)] .t_bool
  | attributes_accessor_get_1 : Sign1 "attributes_accessor_get" [.t_attributes_accessor] .t_value
  | attributes_accessor_set_1 : Sign1 "attributes_accessor_set" [.t_attributes_accessor] .t_value
  | attributes_accessor_intro_4 : Sign1 "attributes_accessor_intro" [.t_value, .t_value, .t_bool, .t_bool] .t_attributes_accessor
  | attributes_accessor_of_attributes_data_1 : Sign1 "attributes_accessor_of_attributes_data" [.t_attributes_data] .t_attributes_accessor
  | attributes_accessor_of_descriptor_1 : Sign1 "attributes_accessor_of_descriptor" [.t_descriptor] .t_attributes_accessor
  | attributes_change_accessor_on_non_configurable_2 : Sign1 "attributes_change_accessor_on_non_configurable" [.t_attributes_accessor, .t_descriptor] .t_bool
  | attributes_change_data_on_non_configurable_2 : Sign1 "attributes_change_data_on_non_configurable" [.t_attributes_data, .t_descriptor] .t_bool
  | attributes_change_enumerable_on_non_configurable_2 : Sign1 "attributes_change_enumerable_on_non_configurable" [.t_attributes, .t_descriptor] .t_bool
  | attributes_configurable_1 : Sign1 "attributes_configurable" [.t_attributes] .t_bool
  | attributes_enumerable_1 : Sign1 "attributes_enumerable" [.t_attributes] .t_bool
  | attributes_is_data_1 : Sign1 "attributes_is_data" [.t_attributes] .t_bool
  | attributes_writable_1 : Sign1 "attributes_writable" [.t_attributes] .t_bool
  | attributes_data_intro_4 : Sign1 "attributes_data_intro" [.t_value, .t_bool, .t_bool, .t_bool] .t_attributes_data
  | attributes_data_intro_all_true_1 : Sign1 "attributes_data_intro_all_true" [.t_value] .t_attributes_data
  | attributes_data_intro_constant_1 : Sign1 "attributes_data_intro_constant" [.t_value] .t_attributes_data
  | attributes_data_of_attributes_accessor_1 : Sign1 "attributes_data_of_attributes_accessor" [.t_attributes_accessor] .t_attributes_data
  | attributes_data_of_descriptor_1 : Sign1 "attributes_data_of_descriptor" [.t_descriptor] .t_attributes_data
  | attributes_data_value_1 : Sign1 "attributes_data_value" [.t_attributes_data] .t_value
  | attributes_data_with_value_2 : Sign1 "attributes_data_with_value" [.t_attributes_data, .t_value] .t_attributes_data
  | attributes_data_with_writable_2 : Sign1 "attributes_data_with_writable" [.t_attributes_data, .t_bool] .t_attributes_data
inductive Sign2 : String → List Ty → Ty → Prop where
  | attributes_data_writable_1 : Sign2 "attributes_data_writable" [.t_attributes_data] .t_bool
  | attributes_update_2 : Sign2 "attributes_update" [.t_attributes, .t_descriptor] .t_attributes
  | attributes_with_configurable_2 : Sign2 "attributes_with_configurable" [.t_attributes, .t_bool] .t_attributes
  | bitwise_op_2 : Sign2 "bitwise_op" [.t_binary_op, .t_bits] .t_bool
  | callable_3 : Sign2 "callable" [.t_state, .t_value, (.opt .t_call)] .t_bool
  | convert_bool_to_string_1 : Sign2 "convert_bool_to_string" [.t_bool] .t_string
  | convert_literal_to_prim_1 : Sign2 "convert_literal_to_prim" [.t_literal] .t_prim
  | convert_prim_to_number_1 : Sign2 "convert_prim_to_number" [.t_prim] .t_number
  | convert_prim_to_string_1 : Sign2 "convert_prim_to_string" [.t_prim] .t_string
  | convert_value_to_boolean_1 : Sign2 "convert_value_to_boolean" [.t_value] .t_bool
  | decl_env_record_binds_4 : Sign2 "decl_env_record_binds" [.t_decl_env_record, .t_string, .t_mutability, .t_value] .t_bool
  | decl_env_record_indom_2 : Sign2 "decl_env_record_indom" [.t_decl_env_record, .t_string] .t_bool
  | decl_env_record_rem_2 : Sign2 "decl_env_record_rem" [.t_decl_env_record, .t_string] .t_decl_env_record
  | descriptor_contains_2 : Sign2 "descriptor_contains" [.t_descriptor, .t_descriptor] .t_bool
  | descriptor_inconsistent_1 : Sign2 "descriptor_inconsistent" [.t_descriptor] .t_bool
  | descriptor_is_accessor_1 : Sign2 "descriptor_is_accessor" [.t_descriptor] .t_bool
  | descriptor_is_data_1 : Sign2 "descriptor_is_data" [.t_descriptor] .t_bool
  | descriptor_is_generic_1 : Sign2 "descriptor_is_generic" [.t_descriptor] .t_bool
  | descriptor_intro_6 : Sign2 "descriptor_intro" [(.opt .t_value), (.opt .t_bool), (.opt .t_value), (.opt .t_value), (.opt .t_bool), (.opt .t_bool)] .t_descriptor
  | descriptor_intro_data_4 : Sign2 "descriptor_intro_data" [.t_value, .t_bool, .t_bool, .t_bool] .t_descriptor
  | descriptor_intro_empty_0 : Sign2 "descriptor_intro_empty" [] .t_descriptor
  | descriptor_of_attributes_1 : Sign2 "descriptor_of_attributes" [.t_attributes] .t_descriptor
  | descriptor_value_1 : Sign2 "descriptor_value" [.t_descriptor] (.opt .t_value)
  | descriptor_writable_1 : Sign2 "descriptor_writable" [.t_descriptor] (.opt .t_bool)
  | descriptor_with_configurable_2 : Sign2 "descriptor_with_configurable" [.t_descriptor, (.opt .t_bool)] .t_descriptor
  | descriptor_with_enumerable_2 : Sign2 "descriptor_with_enumerable" [.t_descriptor, (.opt .t_bool)] .t_descriptor
  | descriptor_with_writable_2 : Sign2 "descriptor_with_writable" [.t_descriptor, (.opt .t_bool)] .t_descriptor
  | descriptor_with_get_2 : Sign2 "descriptor_with_get" [.t_descriptor, (.opt .t_value)] .t_descriptor
  | descriptor_with_set_2 : Sign2 "descriptor_with_set" [.t_descriptor, (.opt .t_value)] .t_descriptor
  | descriptor_with_value_2 : Sign2 "descriptor_with_value" [.t_descriptor, (.opt .t_value)] .t_descriptor
  | dret_2 : Sign2 "dret" [.t_state, .t_full_descriptor] (.reply .t_full_descriptor)
  | env_loc_global_env_record_0 : Sign2 "env_loc_global_env_record" [] .t_env_loc
inductive Sign3 : String → List Ty → Ty → Prop where
  | env_record_binds_3 : Sign3 "env_record_binds" [.t_state, .t_env_loc, .t_env_record] .t_bool
  | env_record_write_3 : Sign3 "env_record_write" [.t_state, .t_env_loc, .t_env_record] .t_state
  | env_record_write_decl_env_5 : Sign3 "env_record_write_decl_env" [.t_state, .t_env_loc, .t_string, .t_mutability, .t_value] .t_state
  | eqSection_1 {a : Ty} : Sign3 "eqSection" [a] (.predicate a)
  | equality_test_for_same_type_3 : Sign3 "equality_test_for_same_type" [.t_type, .t_value, .t_value] .t_bool
  | execution_ctx_initial_1 : Sign3 "execution_ctx_initial" [.t_bool] .t_execution_ctx
  | execution_ctx_intro_same_3 : Sign3 "execution_ctx_intro_same" [(.seq .t_env_loc), .t_value, .t_bool] .t_execution_ctx
  | execution_ctx_lexical_env_1 : Sign3 "execution_ctx_lexical_env" [.t_execution_ctx] (.seq .t_env_loc)
  | execution_ctx_variable_env_1 : Sign3 "execution_ctx_variable_env" [.t_execution_ctx] (.seq .t_env_loc)
  | execution_ctx_strict_1 : Sign3 "execution_ctx_strict" [.t_execution_ctx] .t_bool
  | execution_ctx_this_binding_1 : Sign3 "execution_ctx_this_binding" [.t_execution_ctx] .t_value
  | execution_ctx_with_lex_2 : Sign3 "execution_ctx_with_lex" [.t_execution_ctx, (.seq .t_env_loc)] .t_execution_ctx
  | execution_ctx_with_lex_same_2 : Sign3 "execution_ctx_with_lex_same" [.t_execution_ctx, (.seq .t_env_loc)] .t_execution_ctx
  | false_0 : Sign3 "false" [] .t_bool
  | true_0 : Sign3 "true" [] .t_bool
  | strictness_false_0 : Sign3 "strictness_false" [] .t_bool
  | strictness_true_0 : Sign3 "strictness_true" [] .t_bool
  | throw_true_0 : Sign3 "throw_true" [] .t_bool
  | throw_false_0 : Sign3 "throw_false" [] .t_bool
  | throw_irrelevant_0 : Sign3 "throw_irrelevant" [] .t_bool
  | provide_this_true_0 : Sign3 "provide_this_true" [] .t_bool
  | funcbody_empty_1 : Sign3 "funcbody_empty" [.t_funcbody] .t_bool
  | funcbody_is_strict_1 : Sign3 "funcbody_is_strict" [.t_funcbody] .t_bool
  | funcbody_prog_1 : Sign3 "funcbody_prog" [.t_funcbody] .t_prog
  | funcdecl_body_1 : Sign3 "funcdecl_body" [.t_funcdecl] .t_funcbody
  | funcdecl_name_1 : Sign3 "funcdecl_name" [.t_funcdecl] .t_string
  | funcdecl_parameters_1 : Sign3 "funcdecl_parameters" [.t_funcdecl] (.seq .t_string)
  | implementation_prealloc_1 : Sign3 "implementation_prealloc" [.t_prealloc] .t_bool
  | inequality_op_3 : Sign3 "inequality_op" [.t_binary_op, .t_bool, .t_bool] .t_bool
  | inequality_test_primitive_2 : Sign3 "inequality_test_primitive" [.t_prim, .t_prim] .t_prim
  | is_callable_2 : Sign3 "is_callable" [.t_state, .t_value] .t_bool
  | is_syntactic_eval_1 : Sign3 "is_syntactic_eval" [.t_expr] .t_bool
inductive Sign4 : String → List Ty → Ty → Prop where
  | lazy_op_2 : Sign4 "lazy_op" [.t_binary_op, .t_bool] .t_bool
  | length_1 {a : Ty} : Sign4 "length" [(.seq a)] .t_int
  | lexical_env_alloc_decl_2 : Sign4 "lexical_env_alloc_decl" [.t_state, (.seq .t_env_loc)] (.pair (.seq .t_env_loc) .t_state)
  | lexical_env_alloc_object_4 : Sign4 "lexical_env_alloc_object" [.t_state, (.seq .t_env_loc), .t_object_loc, .t_bool] (.pair (.seq .t_env_loc) .t_state)
  | method_of_preftype_1 : Sign4 "method_of_preftype" [.t_preftype] .t_string
  | mutability_is_mutable_1 : Sign4 "mutability_is_mutable" [.t_mutability] .t_bool
  | mutability_of_bool_1 : Sign4 "mutability_of_bool" [.t_bool] .t_mutability
  | neg_1 : Sign4 "neg" [.t_bool] .t_bool
  | negb_1 : Sign4 "negb" [.t_bool] .t_bool
  | nil_0 {a : Ty} : Sign4 "nil" [] (.seq a)
  | null_0 : Sign4 "null" [] .t_prim
  | undef_0 : Sign4 "undef" [] .t_prim
  | object_alloc_2 : Sign4 "object_alloc" [.t_state, .t_object] (.pair .t_object_loc .t_state)
  | object_binds_3 : Sign4 "object_binds" [.t_state, .t_object_loc, .t_object] .t_bool
  | object_class_3 : Sign4 "object_class" [.t_state, .t_object_loc, .t_string] .t_bool
  | object_extensible_3 : Sign4 "object_extensible" [.t_state, .t_object_loc, .t_bool] .t_bool
  | object_for_args_object_6 : Sign4 "object_for_args_object" [.t_object, .t_object_loc, .t_builtin_get, .t_builtin_get_own_prop, .t_builtin_define_own_prop, .t_builtin_delete] .t_object
  | object_for_array_2 : Sign4 "object_for_array" [.t_object, .t_builtin_define_own_prop] .t_object
  | object_heap_set_extensible_4 : Sign4 "object_heap_set_extensible" [.t_bool, .t_state, .t_object_loc, .t_state] .t_bool
  | object_method_4 {a : Ty} : Sign4 "object_method" [(.slot a), .t_state, .t_object_loc, a] .t_bool
  | object_new_2 : Sign4 "object_new" [.t_value, .t_string] .t_object
  | object_prim_value_3 : Sign4 "object_prim_value" [.t_state, .t_object_loc, .t_value] .t_bool
  | object_proto_3 : Sign4 "object_proto" [.t_state, .t_object_loc, .t_value] .t_bool
  | object_properties_enumerable_keys_as_list_3 : Sign4 "object_properties_enumerable_keys_as_list" [.t_state, .t_object_loc, (.seq .t_string)] .t_bool
  | object_properties_keys_as_list_3 : Sign4 "object_properties_keys_as_list" [.t_state, .t_object_loc, (.seq .t_string)] .t_bool
  | object_property_4 : Sign4 "object_property" [.t_state, .t_object_loc, .t_string, (.opt .t_attributes)] .t_bool
  | object_rem_property_4 : Sign4 "object_rem_property" [.t_state, .t_object_loc, .t_string, .t_state] .t_bool
  | object_set_class_2 : Sign4 "object_set_class" [.t_object, .t_string] .t_object
  | object_set_extensible_2 : Sign4 "object_set_extensible" [.t_object, .t_bool] .t_object
  | object_with_extension_2 : Sign4 "object_with_extension" [.t_object, .t_bool] .t_object
  | object_set_property_5 : Sign4 "object_set_property" [.t_state, .t_object_loc, .t_string, .t_attributes, .t_state] .t_bool
  | object_set_proto_2 : Sign4 "object_set_proto" [.t_object, .t_value] .t_object
inductive Sign5 : String → List Ty → Ty → Prop where
  | object_with_primitive_value_2 : Sign5 "object_with_primitive_value" [.t_object, .t_value] .t_object
  | object_with_details_8 : Sign5 "object_with_details" [.t_object, (.opt (.seq .t_env_loc)), (.opt (.seq .t_string)), (.opt .t_funcbody), (.opt .t_object_loc), (.opt .t_value), (.opt (.seq .t_value)), (.opt .t_object_loc)] .t_object
  | object_with_get_2 : Sign5 "object_with_get" [.t_object, .t_builtin_get] .t_object
  | object_with_get_own_property_2 : Sign5 "object_with_get_own_property" [.t_object, .t_builtin_get_own_prop] .t_object
  | object_with_invokation_4 : Sign5 "object_with_invokation" [.t_object, (.opt .t_construct), (.opt .t_call), (.opt .t_builtin_has_instance)] .t_object
  | object_write_3 : Sign5 "object_write" [.t_state, .t_object_loc, .t_object] .t_state
  | other_preftypes_1 : Sign5 "other_preftypes" [.t_preftype] .t_preftype
  | out_void_1 : Sign5 "out_void" [.t_state] .t_out
  | parse_3 : Sign5 "parse" [.t_string, .t_bool, .t_prog] .t_bool
  | prepost_op_3 : Sign5 "prepost_op" [.t_unary_op, .t_unary, .t_bool] .t_bool
  | prepost_unary_op_1 : Sign5 "prepost_unary_op" [.t_unary_op] .t_bool
  | regular_unary_op_1 : Sign5 "regular_unary_op" [.t_unary_op] .t_bool
  | prog_funcdecl_1 : Sign5 "prog_funcdecl" [.t_prog] (.seq .t_funcdecl)
  | prog_intro_strictness_1 : Sign5 "prog_intro_strictness" [.t_prog] .t_bool
  | prog_vardecl_1 : Sign5 "prog_vardecl" [.t_prog] (.seq .t_string)
  | puremath_op_2 : Sign5 "puremath_op" [.t_binary_op, .t_math] .t_bool
  | ref_base_1 : Sign5 "ref_base" [.t_ref] .t_ref_base_type
  | ref_create_env_loc_3 : Sign5 "ref_create_env_loc" [.t_env_loc, .t_string, .t_bool] .t_ref
  | ref_create_value_3 : Sign5 "ref_create_value" [.t_value, .t_string, .t_bool] .t_ref
  | ref_has_primitive_base_1 : Sign5 "ref_has_primitive_base" [.t_ref] .t_bool
  | ref_is_property_1 : Sign5 "ref_is_property" [.t_ref] .t_bool
  | ref_is_unresolvable_1 : Sign5 "ref_is_unresolvable" [.t_ref] .t_bool
  | ref_strict_1 : Sign5 "ref_strict" [.t_ref] .t_bool
  | ref_is_env_record_2 : Sign5 "ref_is_env_record" [.t_ref, .t_env_loc] .t_bool
  | ref_is_value_2 : Sign5 "ref_is_value" [.t_ref, .t_value] .t_bool
  | ref_name_1 : Sign5 "ref_name" [.t_ref] .t_string
  | regular_binary_op_1 : Sign5 "regular_binary_op" [.t_binary_op] .t_bool
  | res_break_1 : Sign5 "res_break" [.t_label] .t_res
  | res_continue_1 : Sign5 "res_continue" [.t_label] .t_res
  | res_empty_0 : Sign5 "res_empty" [] .t_res
  | res_intro_3 : Sign5 "res_intro" [.t_restype, .t_resvalue, .t_label] .t_res
  | res_label_in_2 : Sign5 "res_label_in" [.t_res, (.seq .t_label)] .t_bool
inductive Sign6 : String → List Ty → Ty → Prop where
  | res_normal_1 : Sign6 "res_normal" [.t_resvalue] .t_res
  | res_overwrite_value_if_empty_2 : Sign6 "res_overwrite_value_if_empty" [.t_resvalue, .t_res] .t_res
  | res_return_1 : Sign6 "res_return" [.t_resvalue] .t_res
  | res_throw_1 : Sign6 "res_throw" [.t_resvalue] .t_res
  | res_type_1 : Sign6 "res_type" [.t_res] .t_restype
  | res_value_1 : Sign6 "res_value" [.t_res] .t_resvalue
  | resvalue_is_ref_1 : Sign6 "resvalue_is_ref" [.t_resvalue] .t_bool
  | ret_2 {a : Ty} : Sign6 "ret" [.t_state, a] (.reply a)
  | specret_val_2 {a : Ty} : Sign6 "specret_val" [.t_state, a] (.reply a)
  | shift_op_3 : Sign6 "shift_op" [.t_binary_op, .t_bool, .t_bits] .t_bool
  | spec_function_get_error_case_3 : Sign6 "spec_function_get_error_case" [.t_state, .t_string, .t_value] .t_bool
  | spec_identifier_resolution_2 : Sign6 "spec_identifier_resolution" [.t_execution_ctx, .t_string] (.request .t_ref)
  | spec_to_primitive_auto_1 : Sign6 "spec_to_primitive_auto" [.t_value] .t_ext_expr
  | state_initial_0 : Sign6 "state_initial" [] .t_state
  | strict_equality_test_2 : Sign6 "strict_equality_test" [.t_value, .t_value] .t_bool
  | string_of_propname_1 : Sign6 "string_of_propname" [.t_propname] .t_string
  | string_sub_3 : Sign6 "string_sub" [.t_string, .t_int, .t_int] .t_string
  | type_of_1 : Sign6 "type_of" [.t_value] .t_type
  | typeof_value_2 : Sign6 "typeof_value" [.t_state, .t_value] .t_string
  | unsome_default_2 {a : Ty} : Sign6 "unsome_default" [a, (.opt a)] a
  | value_viewable_as_4 : Sign6 "value_viewable_as" [.t_string, .t_state, .t_value, .t_prim] .t_bool
  | vret_2 : Sign6 "vret" [.t_state, .t_value] (.reply .t_value)
  | sym47 {a : Ty} : Sign6 "::" [a, (.seq a)] (.seq a)
  | abort_intercepted_expr_1 : Sign6 "abort_intercepted_expr" [.t_ext_expr] .t_bool
  | out_of_ext_expr_1 : Sign6 "out_of_ext_expr" [.t_ext_expr] (.opt .t_out)
  | abort_intercepted_stat_1 : Sign6 "abort_intercepted_stat" [.t_ext_stat] .t_bool
  | out_of_ext_stat_1 : Sign6 "out_of_ext_stat" [.t_ext_stat] (.opt .t_out)
  | abort_intercepted_prog_1 : Sign6 "abort_intercepted_prog" [.t_ext_prog] .t_bool
  | out_of_ext_prog_1 : Sign6 "out_of_ext_prog" [.t_ext_prog] (.opt .t_out)
  | abort_intercepted_spec_1 {a : Ty} : Sign6 "abort_intercepted_spec" [(.request a)] .t_bool
  | out_of_ext_spec_1 {a : Ty} : Sign6 "out_of_ext_spec" [(.request a)] (.opt .t_out)
  | object_proto__1 : Sign6 "object_proto_" [.t_object] .t_value
inductive Sign7 : String → List Ty → Ty → Prop where
  | object_class__0 : Sign7 "object_class_" [] (.slot .t_string)
  | object_class__1 : Sign7 "object_class_" [.t_object] .t_string
  | object_extensible__1 : Sign7 "object_extensible_" [.t_object] .t_bool
  | object_prim_value__1 : Sign7 "object_prim_value_" [.t_object] (.opt .t_value)
  | object_get__0 : Sign7 "object_get_" [] (.slot .t_builtin_get)
  | object_get_own_prop__0 : Sign7 "object_get_own_prop_" [] (.slot .t_builtin_get_own_prop)
  | object_get_own_prop__1 : Sign7 "object_get_own_prop_" [.t_object] .t_builtin_get_own_prop
  | object_get_prop__0 : Sign7 "object_get_prop_" [] (.slot .t_builtin_get_prop)
  | object_put__0 : Sign7 "object_put_" [] (.slot .t_builtin_put)
  | object_can_put__0 : Sign7 "object_can_put_" [] (.slot .t_builtin_can_put)
  | object_has_prop__0 : Sign7 "object_has_prop_" [] (.slot .t_builtin_has_prop)
  | object_delete__0 : Sign7 "object_delete_" [] (.slot .t_builtin_delete)
  | object_default_value__0 : Sign7 "object_default_value_" [] (.slot .t_builtin_default_value)
  | object_define_own_prop__0 : Sign7 "object_define_own_prop_" [] (.slot .t_builtin_define_own_prop)
  | object_construct__0 : Sign7 "object_construct_" [] (.slot (.opt .t_construct))
  | object_call__0 : Sign7 "object_call_" [] (.slot (.opt .t_call))
  | object_has_instance__0 : Sign7 "object_has_instance_" [] (.slot (.opt .t_builtin_has_instance))
  | object_scope__0 : Sign7 "object_scope_" [] (.slot (.opt (.seq .t_env_loc)))
  | object_formal_parameters__0 : Sign7 "object_formal_parameters_" [] (.slot (.opt (.seq .t_string)))
  | object_code__0 : Sign7 "object_code_" [] (.slot (.opt .t_funcbody))
  | object_target_function__0 : Sign7 "object_target_function_" [] (.slot (.opt .t_object_loc))
  | object_bound_this__0 : Sign7 "object_bound_this_" [] (.slot (.opt .t_value))
  | object_bound_args__0 : Sign7 "object_bound_args_" [] (.slot (.opt (.seq .t_value)))
  | object_parameter_map__0 : Sign7 "object_parameter_map_" [] (.slot (.opt .t_object_loc))
  | lit0 : Sign7 "\" = \"" [] .t_string
  | lit1 : Sign7 "\"\"" [] .t_string
  | lit2 : Sign7 "\",\"" [] .t_string
  | lit3 : Sign7 "\"0\"" [] .t_string
  | lit4 : Sign7 "\": \"" [] .t_string
  | lit5 : Sign7 "\";\"" [] .t_string
  | lit6 : Sign7 "\"Arguments\"" [] .t_string
  | lit7 : Sign7 "\"Array\"" [] .t_string
inductive Sign8 : String → List Ty → Ty → Prop where
  | lit8 : Sign8 "\"Boolean\"" [] .t_string
  | lit9 : Sign8 "\"Error\"" [] .t_string
  | lit10 : Sign8 "\"Function\"" [] .t_string
  | lit11 : Sign8 "\"Number\"" [] .t_string
  | lit12 : Sign8 "\"Object\"" [] .t_string
  | lit13 : Sign8 "\"String\"" [] .t_string
  | lit14 : Sign8 "\"[object \"" [] .t_string
  | lit15 : Sign8 "\"[object Null]\"" [] .t_string
  | lit16 : Sign8 "\"[object Undefined]\"" [] .t_string
  | lit17 : Sign8 "\"]\"" [] .t_string
  | lit18 : Sign8 "\"_arg\"" [] .t_string
  | lit19 : Sign8 "\"arguments\"" [] .t_string
  | lit20 : Sign8 "\"callee\"" [] .t_string
  | lit21 : Sign8 "\"caller\"" [] .t_string
  | lit22 : Sign8 "\"configurable\"" [] .t_string
  | lit23 : Sign8 "\"constructor\"" [] .t_string
  | lit24 : Sign8 "\"enumerable\"" [] .t_string
  | lit25 : Sign8 "\"get\"" [] .t_string
  | lit26 : Sign8 "\"join\"" [] .t_string
  | lit27 : Sign8 "\"length\"" [] .t_string
  | lit28 : Sign8 "\"message\"" [] .t_string
  | lit29 : Sign8 "\"name\"" [] .t_string
  | lit30 : Sign8 "\"prototype\"" [] .t_string
  | lit31 : Sign8 "\"return \"" [] .t_string
  | lit32 : Sign8 "\"set\"" [] .t_string
  | lit33 : Sign8 "\"undefined\"" [] .t_string
  | lit34 : Sign8 "\"value\"" [] .t_string
  | lit35 : Sign8 "\"writable\"" [] .t_string
  | attributes_accessor_of_1 : Sign8 "attributes_accessor_of" [.t_attributes_accessor] .t_attributes
  | attributes_data_of_1 : Sign8 "attributes_data_of" [.t_attributes_data] .t_attributes
  | binary_op_add_0 : Sign8 "binary_op_add" [] .t_binary_op
  | binary_op_coma_0 : Sign8 "binary_op_coma" [] .t_binary_op
inductive Sign9 : String → List Ty → Ty → Prop where
  | binary_op_disequal_0 : Sign9 "binary_op_disequal" [] .t_binary_op
  | binary_op_equal_0 : Sign9 "binary_op_equal" [] .t_binary_op
  | binary_op_in_0 : Sign9 "binary_op_in" [] .t_binary_op
  | binary_op_instanceof_0 : Sign9 "binary_op_instanceof" [] .t_binary_op
  | binary_op_strict_disequal_0 : Sign9 "binary_op_strict_disequal" [] .t_binary_op
  | binary_op_strict_equal_0 : Sign9 "binary_op_strict_equal" [] .t_binary_op
  | builtin_can_put_default_0 : Sign9 "builtin_can_put_default" [] .t_builtin_can_put
  | builtin_default_value_default_0 : Sign9 "builtin_default_value_default" [] .t_builtin_default_value
  | builtin_define_own_prop_args_obj_0 : Sign9 "builtin_define_own_prop_args_obj" [] .t_builtin_define_own_prop
  | builtin_define_own_prop_array_0 : Sign9 "builtin_define_own_prop_array" [] .t_builtin_define_own_prop
  | builtin_define_own_prop_default_0 : Sign9 "builtin_define_own_prop_default" [] .t_builtin_define_own_prop
  | builtin_delete_args_obj_0 : Sign9 "builtin_delete_args_obj" [] .t_builtin_delete
  | builtin_delete_default_0 : Sign9 "builtin_delete_default" [] .t_builtin_delete
  | builtin_get_args_obj_0 : Sign9 "builtin_get_args_obj" [] .t_builtin_get
  | builtin_get_default_0 : Sign9 "builtin_get_default" [] .t_builtin_get
  | builtin_get_function_0 : Sign9 "builtin_get_function" [] .t_builtin_get
  | builtin_get_own_prop_args_obj_0 : Sign9 "builtin_get_own_prop_args_obj" [] .t_builtin_get_own_prop
  | builtin_get_own_prop_default_0 : Sign9 "builtin_get_own_prop_default" [] .t_builtin_get_own_prop
  | builtin_get_own_prop_string_0 : Sign9 "builtin_get_own_prop_string" [] .t_builtin_get_own_prop
  | builtin_get_prop_default_0 : Sign9 "builtin_get_prop_default" [] .t_builtin_get_prop
  | builtin_has_instance_after_bind_0 : Sign9 "builtin_has_instance_after_bind" [] .t_builtin_has_instance
  | builtin_has_instance_function_0 : Sign9 "builtin_has_instance_function" [] .t_builtin_has_instance
  | builtin_has_prop_default_0 : Sign9 "builtin_has_prop_default" [] .t_builtin_has_prop
  | builtin_put_default_0 : Sign9 "builtin_put_default" [] .t_builtin_put
  | call_after_bind_0 : Sign9 "call_after_bind" [] .t_call
  | call_default_0 : Sign9 "call_default" [] .t_call
  | call_prealloc_1 : Sign9 "call_prealloc" [.t_prealloc] .t_call
  | codetype_eval_0 : Sign9 "codetype_eval" [] .t_codetype
  | codetype_func_0 : Sign9 "codetype_func" [] .t_codetype
  | codetype_global_0 : Sign9 "codetype_global" [] .t_codetype
  | construct_after_bind_0 : Sign9 "construct_after_bind" [] .t_construct
  | construct_default_0 : Sign9 "construct_default" [] .t_construct
inductive Sign10 : String → List Ty → Ty → Prop where
  | construct_prealloc_1 : Sign10 "construct_prealloc" [.t_prealloc] .t_construct
  | element_func_decl_3 : Sign10 "element_func_decl" [.t_string, (.seq .t_string), .t_funcbody] .t_element
  | element_stat_1 : Sign10 "element_stat" [.t_stat] .t_element
  | env_record_decl_1 : Sign10 "env_record_decl" [.t_decl_env_record] .t_env_record
  | env_record_object_2 : Sign10 "env_record_object" [.t_object_loc, .t_bool] .t_env_record
  | expr_access_2 : Sign10 "expr_access" [.t_expr, .t_expr] .t_expr
  | expr_access_1_2 : Sign10 "expr_access_1" [(.reply .t_value), .t_expr] .t_ext_expr
  | expr_access_2_2 : Sign10 "expr_access_2" [.t_value, (.reply .t_value)] .t_ext_expr
  | expr_access_3_3 : Sign10 "expr_access_3" [.t_value, .t_out, .t_value] .t_ext_expr
  | expr_access_4_2 : Sign10 "expr_access_4" [.t_value, .t_out] .t_ext_expr
  | expr_array_1 : Sign10 "expr_array" [(.seq (.opt .t_expr))] .t_expr
  | expr_array_0_2 : Sign10 "expr_array_0" [.t_out, (.seq (.opt .t_expr))] .t_ext_expr
  | expr_array_1_2 : Sign10 "expr_array_1" [.t_object_loc, (.seq (.opt .t_expr))] .t_ext_expr
  | expr_array_2_3 : Sign10 "expr_array_2" [.t_object_loc, (.seq (.opt .t_expr)), .t_int] .t_ext_expr
  | expr_array_3_3 : Sign10 "expr_array_3" [.t_object_loc, (.seq (.opt .t_expr)), .t_int] .t_ext_expr
  | expr_array_3_1_4 : Sign10 "expr_array_3_1" [.t_object_loc, (.reply .t_value), (.seq (.opt .t_expr)), .t_int] .t_ext_expr
  | expr_array_3_2_5 : Sign10 "expr_array_3_2" [.t_object_loc, .t_value, .t_out, (.seq (.opt .t_expr)), .t_int] .t_ext_expr
  | expr_array_3_3_5 : Sign10 "expr_array_3_3" [.t_object_loc, .t_value, (.reply .t_int), (.seq (.opt .t_expr)), .t_int] .t_ext_expr
  | expr_array_3_4_4 : Sign10 "expr_array_3_4" [.t_object_loc, .t_value, .t_out, (.seq (.opt .t_expr))] .t_ext_expr
  | expr_array_3_5_3 : Sign10 "expr_array_3_5" [.t_object_loc, .t_out, (.seq (.opt .t_expr))] .t_ext_expr
  | expr_array_add_length_3 : Sign10 "expr_array_add_length" [.t_object_loc, .t_int, .t_out] .t_ext_expr
  | expr_array_add_length_0_2 : Sign10 "expr_array_add_length_0" [.t_object_loc, .t_int] .t_ext_expr
  | expr_array_add_length_1_3 : Sign10 "expr_array_add_length_1" [.t_object_loc, .t_int, .t_out] .t_ext_expr
  | expr_array_add_length_2_3 : Sign10 "expr_array_add_length_2" [.t_object_loc, (.reply .t_int), .t_int] .t_ext_expr
  | expr_array_add_length_3_2 : Sign10 "expr_array_add_length_3" [.t_object_loc, (.reply .t_int)] .t_ext_expr
  | expr_array_add_length_4_2 : Sign10 "expr_array_add_length_4" [.t_object_loc, .t_out] .t_ext_expr
  | expr_assign_3 : Sign10 "expr_assign" [.t_expr, (.opt .t_binary_op), .t_expr] .t_expr
  | expr_assign_1_3 : Sign10 "expr_assign_1" [.t_out, (.opt .t_binary_op), .t_expr] .t_ext_expr
  | expr_assign_2_4 : Sign10 "expr_assign_2" [.t_res, (.reply .t_value), .t_binary_op, .t_expr] .t_ext_expr
  | expr_assign_3_4 : Sign10 "expr_assign_3" [.t_res, .t_value, .t_binary_op, (.reply .t_value)] .t_ext_expr
  | expr_assign_3'_2 : Sign10 "expr_assign_3'" [.t_res, .t_out] .t_ext_expr
  | expr_assign_4_2 : Sign10 "expr_assign_4" [.t_res, (.reply .t_value)] .t_ext_expr
inductive Sign11 : String → List Ty → Ty → Prop where
  | expr_assign_5_2 : Sign11 "expr_assign_5" [.t_value, .t_out] .t_ext_expr
  | expr_binary_op_3 : Sign11 "expr_binary_op" [.t_expr, .t_binary_op, .t_expr] .t_expr
  | expr_binary_op_1_3 : Sign11 "expr_binary_op_1" [.t_binary_op, (.reply .t_value), .t_expr] .t_ext_expr
  | expr_binary_op_2_3 : Sign11 "expr_binary_op_2" [.t_binary_op, .t_value, (.reply .t_value)] .t_ext_expr
  | expr_binary_op_3_3 : Sign11 "expr_binary_op_3" [.t_binary_op, .t_value, .t_value] .t_ext_expr
  | expr_binary_op_add_1_1 : Sign11 "expr_binary_op_add_1" [(.reply (.pair .t_value .t_value))] .t_ext_expr
  | expr_binary_op_add_string_1_1 : Sign11 "expr_binary_op_add_string_1" [(.reply (.pair .t_value .t_value))] .t_ext_expr
  | expr_binary_op_disequal_1_1 : Sign11 "expr_binary_op_disequal_1" [.t_out] .t_ext_expr
  | expr_binary_op_in_1_2 : Sign11 "expr_binary_op_in_1" [.t_object_loc, .t_out] .t_ext_expr
  | expr_bitwise_op_1_3 : Sign11 "expr_bitwise_op_1" [.t_bits, (.reply .t_int), .t_value] .t_ext_expr
  | expr_bitwise_op_2_3 : Sign11 "expr_bitwise_op_2" [.t_bits, .t_int, (.reply .t_int)] .t_ext_expr
  | expr_call_2 : Sign11 "expr_call" [.t_expr, (.seq .t_expr)] .t_expr
  | expr_call_1_3 : Sign11 "expr_call_1" [.t_out, .t_bool, (.seq .t_expr)] .t_ext_expr
  | expr_call_2_4 : Sign11 "expr_call_2" [.t_res, .t_bool, (.seq .t_expr), (.reply .t_value)] .t_ext_expr
  | expr_call_3_4 : Sign11 "expr_call_3" [.t_res, .t_value, .t_bool, (.reply (.seq .t_value))] .t_ext_expr
  | expr_call_4_4 : Sign11 "expr_call_4" [.t_res, .t_object_loc, .t_bool, (.seq .t_value)] .t_ext_expr
  | expr_call_5_4 : Sign11 "expr_call_5" [.t_object_loc, .t_bool, (.seq .t_value), .t_out] .t_ext_expr
  | expr_conditional_3 : Sign11 "expr_conditional" [.t_expr, .t_expr, .t_expr] .t_expr
  | expr_conditional_1_3 : Sign11 "expr_conditional_1" [(.reply .t_value), .t_expr, .t_expr] .t_ext_expr
  | expr_conditional_2_1 : Sign11 "expr_conditional_2" [(.reply .t_value)] .t_ext_expr
  | expr_delete_1_1 : Sign11 "expr_delete_1" [.t_out] .t_ext_expr
  | expr_delete_2_1 : Sign11 "expr_delete_2" [.t_ref] .t_ext_expr
  | expr_delete_3_2 : Sign11 "expr_delete_3" [.t_ref, .t_out] .t_ext_expr
  | expr_delete_4_2 : Sign11 "expr_delete_4" [.t_ref, .t_env_loc] .t_ext_expr
  | expr_function_3 : Sign11 "expr_function" [(.opt .t_string), (.seq .t_string), .t_funcbody] .t_expr
  | expr_function_1_6 : Sign11 "expr_function_1" [.t_string, (.seq .t_string), .t_funcbody, .t_env_loc, (.seq .t_env_loc), .t_out] .t_ext_expr
  | expr_function_2_3 : Sign11 "expr_function_2" [.t_string, .t_env_loc, .t_out] .t_ext_expr
  | expr_function_3_2 : Sign11 "expr_function_3" [.t_object_loc, .t_out] .t_ext_expr
  | expr_identifier_1 : Sign11 "expr_identifier" [.t_string] .t_expr
  | expr_identifier_1_1 : Sign11 "expr_identifier_1" [(.reply .t_ref)] .t_ext_expr
  | expr_inequality_op_1_4 : Sign11 "expr_inequality_op_1" [.t_bool, .t_bool, .t_value, .t_value] .t_ext_expr
  | expr_inequality_op_2_3 : Sign11 "expr_inequality_op_2" [.t_bool, .t_bool, (.reply (.pair .t_value .t_value))] .t_ext_expr
inductive Sign12 : String → List Ty → Ty → Prop where
  | expr_lazy_op_1_3 : Sign12 "expr_lazy_op_1" [.t_bool, (.reply .t_value), .t_expr] .t_ext_expr
  | expr_lazy_op_2_4 : Sign12 "expr_lazy_op_2" [.t_bool, .t_value, .t_out, .t_expr] .t_ext_expr
  | expr_lazy_op_2_1_1 : Sign12 "expr_lazy_op_2_1" [(.reply .t_value)] .t_ext_expr
  | expr_literal_1 : Sign12 "expr_literal" [.t_literal] .t_expr
  | expr_member_2 : Sign12 "expr_member" [.t_expr, .t_string] .t_expr
  | expr_new_2 : Sign12 "expr_new" [.t_expr, (.seq .t_expr)] .t_expr
  | expr_new_1_2 : Sign12 "expr_new_1" [(.reply .t_value), (.seq .t_expr)] .t_ext_expr
  | expr_new_2_2 : Sign12 "expr_new_2" [.t_value, (.reply (.seq .t_value))] .t_ext_expr
  | expr_object_1 : Sign12 "expr_object" [(.seq (.pair .t_propname .t_propbody))] .t_expr
  | expr_object_0_2 : Sign12 "expr_object_0" [.t_out, (.seq (.pair .t_propname .t_propbody))] .t_ext_expr
  | expr_object_1_2 : Sign12 "expr_object_1" [.t_object_loc, (.seq (.pair .t_propname .t_propbody))] .t_ext_expr
  | expr_object_2_4 : Sign12 "expr_object_2" [.t_object_loc, .t_string, .t_propbody, (.seq (.pair .t_propname .t_propbody))] .t_ext_expr
  | expr_object_3_get_4 : Sign12 "expr_object_3_get" [.t_object_loc, .t_string, .t_out, (.seq (.pair .t_propname .t_propbody))] .t_ext_expr
  | expr_object_3_set_4 : Sign12 "expr_object_3_set" [.t_object_loc, .t_string, .t_out, (.seq (.pair .t_propname .t_propbody))] .t_ext_expr
  | expr_object_3_val_4 : Sign12 "expr_object_3_val" [.t_object_loc, .t_string, (.reply .t_value), (.seq (.pair .t_propname .t_propbody))] .t_ext_expr
  | expr_object_4_4 : Sign12 "expr_object_4" [.t_object_loc, .t_string, .t_descriptor, (.seq (.pair .t_propname .t_propbody))] .t_ext_expr
  | expr_object_5_3 : Sign12 "expr_object_5" [.t_object_loc, (.seq (.pair .t_propname .t_propbody)), .t_out] .t_ext_expr
  | expr_prepost_1_2 : Sign12 "expr_prepost_1" [.t_unary_op, .t_out] .t_ext_expr
  | expr_prepost_2_3 : Sign12 "expr_prepost_2" [.t_unary_op, .t_res, (.reply .t_value)] .t_ext_expr
  | expr_prepost_3_3 : Sign12 "expr_prepost_3" [.t_unary_op, .t_res, .t_out] .t_ext_expr
  | expr_prepost_4_2 : Sign12 "expr_prepost_4" [.t_value, .t_out] .t_ext_expr
  | expr_puremath_op_1_2 : Sign12 "expr_puremath_op_1" [.t_math, (.reply (.pair .t_value .t_value))] .t_ext_expr
  | expr_shift_op_1_3 : Sign12 "expr_shift_op_1" [.t_bits, (.reply .t_int), .t_value] .t_ext_expr
  | expr_shift_op_2_3 : Sign12 "expr_shift_op_2" [.t_bits, .t_int, (.reply .t_int)] .t_ext_expr
  | expr_this_0 : Sign12 "expr_this" [] .t_expr
  | expr_typeof_1_1 : Sign12 "expr_typeof_1" [.t_out] .t_ext_expr
  | expr_typeof_2_1 : Sign12 "expr_typeof_2" [(.reply .t_value)] .t_ext_expr
  | expr_unary_op_2 : Sign12 "expr_unary_op" [.t_unary_op, .t_expr] .t_expr
  | expr_unary_op_1_2 : Sign12 "expr_unary_op_1" [.t_unary_op, (.reply .t_value)] .t_ext_expr
  | expr_unary_op_2_2 : Sign12 "expr_unary_op_2" [.t_unary_op, .t_value] .t_ext_expr
  | expr_unary_op_bitwise_not_1_1 : Sign12 "expr_unary_op_bitwise_not_1" [(.reply .t_int)] .t_ext_expr
  | expr_unary_op_neg_1_1 : Sign12 "expr_unary_op_neg_1" [.t_out] .t_ext_expr
inductive Sign13 : String → List Ty → Ty → Prop where
  | expr_unary_op_not_1_1 : Sign13 "expr_unary_op_not_1" [.t_out] .t_ext_expr
  | full_descriptor_some_1 : Sign13 "full_descriptor_some" [.t_attributes] .t_full_descriptor
  | full_descriptor_undef_0 : Sign13 "full_descriptor_undef" [] .t_full_descriptor
  | funcbody_intro_2 : Sign13 "funcbody_intro" [.t_prog, .t_string] .t_funcbody
  | javascript_1_2 : Sign13 "javascript_1" [.t_out, .t_prog] .t_ext_prog
  | label_string_1 : Sign13 "label_string" [.t_string] .t_label
  | literal_string_1 : Sign13 "literal_string" [.t_string] .t_literal
  | mutability_deletable_0 : Sign13 "mutability_deletable" [] .t_mutability
  | mutability_immutable_0 : Sign13 "mutability_immutable" [] .t_mutability
  | mutability_uninitialized_immutable_0 : Sign13 "mutability_uninitialized_immutable" [] .t_mutability
  | native_error_range_0 : Sign13 "native_error_range" [] .t_native_error
  | native_error_ref_0 : Sign13 "native_error_ref" [] .t_native_error
  | native_error_syntax_0 : Sign13 "native_error_syntax" [] .t_native_error
  | native_error_type_0 : Sign13 "native_error_type" [] .t_native_error
  | out_ter_2 : Sign13 "out_ter" [.t_state, .t_res] .t_out
  | prealloc_array_0 : Sign13 "prealloc_array" [] .t_prealloc
  | prealloc_array_is_array_0 : Sign13 "prealloc_array_is_array" [] .t_prealloc
  | prealloc_array_proto_0 : Sign13 "prealloc_array_proto" [] .t_prealloc
  | prealloc_array_proto_join_0 : Sign13 "prealloc_array_proto_join" [] .t_prealloc
  | prealloc_array_proto_pop_0 : Sign13 "prealloc_array_proto_pop" [] .t_prealloc
  | prealloc_array_proto_push_0 : Sign13 "prealloc_array_proto_push" [] .t_prealloc
  | prealloc_array_proto_to_string_0 : Sign13 "prealloc_array_proto_to_string" [] .t_prealloc
  | prealloc_bool_0 : Sign13 "prealloc_bool" [] .t_prealloc
  | prealloc_bool_proto_0 : Sign13 "prealloc_bool_proto" [] .t_prealloc
  | prealloc_bool_proto_to_string_0 : Sign13 "prealloc_bool_proto_to_string" [] .t_prealloc
  | prealloc_bool_proto_value_of_0 : Sign13 "prealloc_bool_proto_value_of" [] .t_prealloc
  | prealloc_error_0 : Sign13 "prealloc_error" [] .t_prealloc
  | prealloc_error_proto_0 : Sign13 "prealloc_error_proto" [] .t_prealloc
  | prealloc_error_proto_to_string_0 : Sign13 "prealloc_error_proto_to_string" [] .t_prealloc
  | prealloc_function_proto_0 : Sign13 "prealloc_function_proto" [] .t_prealloc
  | prealloc_function_proto_apply_0 : Sign13 "prealloc_function_proto_apply" [] .t_prealloc
  | prealloc_function_proto_bind_0 : Sign13 "prealloc_function_proto_bind" [] .t_prealloc
inductive Sign14 : String → List Ty → Ty → Prop where
  | prealloc_function_proto_call_0 : Sign14 "prealloc_function_proto_call" [] .t_prealloc
  | prealloc_function_proto_to_string_0 : Sign14 "prealloc_function_proto_to_string" [] .t_prealloc
  | prealloc_global_0 : Sign14 "prealloc_global" [] .t_prealloc
  | prealloc_global_eval_0 : Sign14 "prealloc_global_eval" [] .t_prealloc
  | prealloc_global_is_finite_0 : Sign14 "prealloc_global_is_finite" [] .t_prealloc
  | prealloc_global_is_nan_0 : Sign14 "prealloc_global_is_nan" [] .t_prealloc
  | prealloc_native_error_1 : Sign14 "prealloc_native_error" [.t_native_error] .t_prealloc
  | prealloc_native_error_proto_1 : Sign14 "prealloc_native_error_proto" [.t_native_error] .t_prealloc
  | prealloc_number_0 : Sign14 "prealloc_number" [] .t_prealloc
  | prealloc_number_proto_0 : Sign14 "prealloc_number_proto" [] .t_prealloc
  | prealloc_number_proto_value_of_0 : Sign14 "prealloc_number_proto_value_of" [] .t_prealloc
  | prealloc_object_0 : Sign14 "prealloc_object" [] .t_prealloc
  | prealloc_object_create_0 : Sign14 "prealloc_object_create" [] .t_prealloc
  | prealloc_object_define_prop_0 : Sign14 "prealloc_object_define_prop" [] .t_prealloc
  | prealloc_object_define_props_0 : Sign14 "prealloc_object_define_props" [] .t_prealloc
  | prealloc_object_freeze_0 : Sign14 "prealloc_object_freeze" [] .t_prealloc
  | prealloc_object_get_own_prop_descriptor_0 : Sign14 "prealloc_object_get_own_prop_descriptor" [] .t_prealloc
  | prealloc_object_get_proto_of_0 : Sign14 "prealloc_object_get_proto_of" [] .t_prealloc
  | prealloc_object_is_extensible_0 : Sign14 "prealloc_object_is_extensible" [] .t_prealloc
  | prealloc_object_is_frozen_0 : Sign14 "prealloc_object_is_frozen" [] .t_prealloc
  | prealloc_object_is_sealed_0 : Sign14 "prealloc_object_is_sealed" [] .t_prealloc
  | prealloc_object_prevent_extensions_0 : Sign14 "prealloc_object_prevent_extensions" [] .t_prealloc
  | prealloc_object_proto_0 : Sign14 "prealloc_object_proto" [] .t_prealloc
  | prealloc_object_proto_has_own_prop_0 : Sign14 "prealloc_object_proto_has_own_prop" [] .t_prealloc
  | prealloc_object_proto_is_prototype_of_0 : Sign14 "prealloc_object_proto_is_prototype_of" [] .t_prealloc
  | prealloc_object_proto_prop_is_enumerable_0 : Sign14 "prealloc_object_proto_prop_is_enumerable" [] .t_prealloc
  | prealloc_object_proto_to_string_0 : Sign14 "prealloc_object_proto_to_string" [] .t_prealloc
  | prealloc_object_proto_value_of_0 : Sign14 "prealloc_object_proto_value_of" [] .t_prealloc
  | prealloc_object_seal_0 : Sign14 "prealloc_object_seal" [] .t_prealloc
  | prealloc_string_0 : Sign14 "prealloc_string" [] .t_prealloc
  | prealloc_string_proto_0 : Sign14 "prealloc_string_proto" [] .t_prealloc
  | prealloc_string_proto_to_string_0 : Sign14 "prealloc_string_proto_to_string" [] .t_prealloc
inductive Sign15 : String → List Ty → Ty → Prop where
  | prealloc_string_proto_value_of_0 : Sign15 "prealloc_string_proto_value_of" [] .t_prealloc
  | prealloc_throw_type_error_0 : Sign15 "prealloc_throw_type_error" [] .t_prealloc
  | preftype_number_0 : Sign15 "preftype_number" [] .t_preftype
  | preftype_string_0 : Sign15 "preftype_string" [] .t_preftype
  | prim_bool_1 : Sign15 "prim_bool" [.t_bool] .t_prim
  | prim_null_0 : Sign15 "prim_null" [] .t_prim
  | prim_number_1 : Sign15 "prim_number" [.t_number] .t_prim
  | prim_string_1 : Sign15 "prim_string" [.t_string] .t_prim
  | prim_undef_0 : Sign15 "prim_undef" [] .t_prim
  | prog_1_2 : Sign15 "prog_1" [.t_out, .t_element] .t_ext_prog
  | prog_2_2 : Sign15 "prog_2" [.t_resvalue, .t_out] .t_ext_prog
  | prog_intro_2 : Sign15 "prog_intro" [.t_bool, (.seq .t_element)] .t_prog
  | propbody_get_1 : Sign15 "propbody_get" [.t_funcbody] .t_propbody
  | propbody_set_2 : Sign15 "propbody_set" [(.seq .t_string), .t_funcbody] .t_propbody
  | propbody_val_1 : Sign15 "propbody_val" [.t_expr] .t_propbody
  | ref_base_type_env_loc_1 : Sign15 "ref_base_type_env_loc" [.t_env_loc] .t_ref_base_type
  | ref_base_type_value_1 : Sign15 "ref_base_type_value" [.t_value] .t_ref_base_type
  | restype_break_0 : Sign15 "restype_break" [] .t_restype
  | restype_continue_0 : Sign15 "restype_continue" [] .t_restype
  | restype_normal_0 : Sign15 "restype_normal" [] .t_restype
  | restype_throw_0 : Sign15 "restype_throw" [] .t_restype
  | resvalue_empty_0 : Sign15 "resvalue_empty" [] .t_resvalue
  | resvalue_ref_1 : Sign15 "resvalue_ref" [.t_ref] .t_resvalue
  | resvalue_value_1 : Sign15 "resvalue_value" [.t_value] .t_resvalue
  | spec_args_obj_define_own_prop_1_6 : Sign15 "spec_args_obj_define_own_prop_1" [.t_object_loc, .t_string, .t_descriptor, .t_bool, .t_object_loc, (.reply .t_full_descriptor)] .t_ext_expr
  | spec_args_obj_define_own_prop_2_7 : Sign15 "spec_args_obj_define_own_prop_2" [.t_object_loc, .t_string, .t_descriptor, .t_bool, .t_object_loc, .t_full_descriptor, .t_out] .t_ext_expr
  | spec_args_obj_define_own_prop_3_6 : Sign15 "spec_args_obj_define_own_prop_3" [.t_object_loc, .t_string, .t_descriptor, .t_bool, .t_object_loc, .t_out] .t_ext_expr
  | spec_args_obj_define_own_prop_4_5 : Sign15 "spec_args_obj_define_own_prop_4" [.t_object_loc, .t_string, .t_descriptor, .t_bool, .t_object_loc] .t_ext_expr
  | spec_args_obj_define_own_prop_5_1 : Sign15 "spec_args_obj_define_own_prop_5" [.t_out] .t_ext_expr
  | spec_args_obj_define_own_prop_6_0 : Sign15 "spec_args_obj_define_own_prop_6" [] .t_ext_expr
  | spec_args_obj_delete_1_5 : Sign15 "spec_args_obj_delete_1" [.t_object_loc, .t_string, .t_bool, .t_object_loc, (.reply .t_full_descriptor)] .t_ext_expr
  | spec_args_obj_delete_2_6 : Sign15 "spec_args_obj_delete_2" [.t_object_loc, .t_string, .t_bool, .t_object_loc, .t_full_descriptor, .t_out] .t_ext_expr
inductive Sign16 : String → List Ty → Ty → Prop where
  | spec_args_obj_delete_3_1 : Sign16 "spec_args_obj_delete_3" [.t_out] .t_ext_expr
  | spec_args_obj_delete_4_1 : Sign16 "spec_args_obj_delete_4" [.t_bool] .t_ext_expr
  | spec_args_obj_get_1_5 : Sign16 "spec_args_obj_get_1" [.t_value, .t_object_loc, .t_string, .t_object_loc, (.reply .t_full_descriptor)] .t_ext_expr
  | spec_args_obj_get_own_prop_1_3 : Sign16 "spec_args_obj_get_own_prop_1" [.t_object_loc, .t_string, (.reply .t_full_descriptor)] (.request .t_full_descriptor)
  | spec_args_obj_get_own_prop_2_5 : Sign16 "spec_args_obj_get_own_prop_2" [.t_object_loc, .t_string, .t_object_loc, .t_full_descriptor, (.reply .t_full_descriptor)] (.request .t_full_descriptor)
  | spec_args_obj_get_own_prop_3_2 : Sign16 "spec_args_obj_get_own_prop_3" [.t_full_descriptor, .t_out] (.request .t_full_descriptor)
  | spec_args_obj_get_own_prop_4_1 : Sign16 "spec_args_obj_get_own_prop_4" [.t_full_descriptor] (.request .t_full_descriptor)
  | spec_arguments_object_map_5 : Sign16 "spec_arguments_object_map" [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool] .t_ext_expr
  | spec_arguments_object_map_1_6 : Sign16 "spec_arguments_object_map_1" [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool, .t_out] .t_ext_expr
  | spec_arguments_object_map_2_8 : Sign16 "spec_arguments_object_map_2" [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool, .t_object_loc, (.seq .t_string), .t_int] .t_ext_expr
  | spec_arguments_object_map_3_9 : Sign16 "spec_arguments_object_map_3" [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool, .t_object_loc, (.seq .t_string), .t_int, .t_out] .t_ext_expr
  | spec_arguments_object_map_4_9 : Sign16 "spec_arguments_object_map_4" [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool, .t_object_loc, (.seq .t_string), .t_int, .t_string] .t_ext_expr
  | spec_arguments_object_map_5_10 : Sign16 "spec_arguments_object_map_5" [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool, .t_object_loc, (.seq .t_string), .t_int, .t_string, .t_out] .t_ext_expr
  | spec_arguments_object_map_6_10 : Sign16 "spec_arguments_object_map_6" [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool, .t_object_loc, (.seq .t_string), .t_int, .t_object_loc, .t_out] .t_ext_expr
  | spec_arguments_object_map_7_9 : Sign16 "spec_arguments_object_map_7" [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool, .t_object_loc, (.seq .t_string), .t_int, .t_out] .t_ext_expr
  | spec_arguments_object_map_8_3 : Sign16 "spec_arguments_object_map_8" [.t_object_loc, .t_object_loc, (.seq .t_string)] .t_ext_expr
  | spec_binding_inst_4 : Sign16 "spec_binding_inst" [.t_codetype, (.opt .t_object_loc), .t_prog, (.seq .t_value)] .t_ext_expr
  | spec_binding_inst_1_5 : Sign16 "spec_binding_inst_1" [.t_codetype, (.opt .t_object_loc), .t_prog, (.seq .t_value), .t_env_loc] .t_ext_expr
  | spec_binding_inst_2_7 : Sign16 "spec_binding_inst_2" [.t_codetype, .t_object_loc, .t_prog, (.seq .t_string), (.seq .t_value), .t_env_loc, .t_out] .t_ext_expr
  | spec_binding_inst_3_6 : Sign16 "spec_binding_inst_3" [.t_codetype, (.opt .t_object_loc), .t_prog, (.seq .t_string), (.seq .t_value), .t_env_loc] .t_ext_expr
  | spec_binding_inst_4_8 : Sign16 "spec_binding_inst_4" [.t_codetype, (.opt .t_object_loc), .t_prog, (.seq .t_string), (.seq .t_value), .t_bool, .t_env_loc, .t_out] .t_ext_expr
  | spec_binding_inst_5_7 : Sign16 "spec_binding_inst_5" [.t_codetype, (.opt .t_object_loc), .t_prog, (.seq .t_string), (.seq .t_value), .t_bool, .t_env_loc] .t_ext_expr
  | spec_binding_inst_6_8 : Sign16 "spec_binding_inst_6" [.t_codetype, (.opt .t_object_loc), .t_prog, (.seq .t_string), (.seq .t_value), .t_bool, .t_env_loc, .t_out] .t_ext_expr
  | spec_binding_inst_7_4 : Sign16 "spec_binding_inst_7" [.t_prog, .t_bool, .t_env_loc, .t_out] .t_ext_expr
  | spec_binding_inst_8_3 : Sign16 "spec_binding_inst_8" [.t_prog, .t_bool, .t_env_loc] .t_ext_expr
  | spec_binding_inst_arg_obj_5 : Sign16 "spec_binding_inst_arg_obj" [.t_object_loc, (.seq .t_string), (.seq .t_value), .t_env_loc, .t_bool] .t_ext_expr
  | spec_binding_inst_arg_obj_1_3 : Sign16 "spec_binding_inst_arg_obj_1" [.t_env_loc, .t_bool, .t_out] .t_ext_expr
  | spec_binding_inst_arg_obj_2_3 : Sign16 "spec_binding_inst_arg_obj_2" [.t_env_loc, .t_object_loc, .t_out] .t_ext_expr
  | spec_binding_inst_formal_params_4 : Sign16 "spec_binding_inst_formal_params" [(.seq .t_value), .t_env_loc, (.seq .t_string), .t_bool] .t_ext_expr
  | spec_binding_inst_formal_params_1_7 : Sign16 "spec_binding_inst_formal_params_1" [(.seq .t_value), .t_env_loc, .t_string, (.seq .t_string), .t_bool, .t_value, .t_out] .t_ext_expr
  | spec_binding_inst_formal_params_2_7 : Sign16 "spec_binding_inst_formal_params_2" [(.seq .t_value), .t_env_loc, .t_string, (.seq .t_string), .t_bool, .t_value, .t_out] .t_ext_expr
  | spec_binding_inst_formal_params_3_6 : Sign16 "spec_binding_inst_formal_params_3" [(.seq .t_value), .t_env_loc, .t_string, (.seq .t_string), .t_bool, .t_value] .t_ext_expr
inductive Sign17 : String → List Ty → Ty → Prop where
  | spec_binding_inst_formal_params_4_5 : Sign17 "spec_binding_inst_formal_params_4" [(.seq .t_value), .t_env_loc, (.seq .t_string), .t_bool, .t_out] .t_ext_expr
  | spec_binding_inst_function_decls_4 : Sign17 "spec_binding_inst_function_decls" [.t_env_loc, (.seq .t_funcdecl), .t_bool, .t_bool] .t_ext_expr
  | spec_binding_inst_function_decls_1_6 : Sign17 "spec_binding_inst_function_decls_1" [.t_env_loc, .t_funcdecl, (.seq .t_funcdecl), .t_bool, .t_bool, .t_out] .t_ext_expr
  | spec_binding_inst_function_decls_2_7 : Sign17 "spec_binding_inst_function_decls_2" [.t_env_loc, .t_funcdecl, (.seq .t_funcdecl), .t_bool, .t_object_loc, .t_bool, .t_out] .t_ext_expr
  | spec_binding_inst_function_decls_3_6 : Sign17 "spec_binding_inst_function_decls_3" [.t_funcdecl, (.seq .t_funcdecl), .t_bool, .t_object_loc, .t_bool, (.reply .t_full_descriptor)] .t_ext_expr
  | spec_binding_inst_function_decls_3a_6 : Sign17 "spec_binding_inst_function_decls_3a" [.t_funcdecl, (.seq .t_funcdecl), .t_bool, .t_object_loc, .t_bool, .t_full_descriptor] .t_ext_expr
  | spec_binding_inst_function_decls_4_7 : Sign17 "spec_binding_inst_function_decls_4" [.t_env_loc, .t_funcdecl, (.seq .t_funcdecl), .t_bool, .t_object_loc, .t_bool, .t_out] .t_ext_expr
  | spec_binding_inst_function_decls_5_6 : Sign17 "spec_binding_inst_function_decls_5" [.t_env_loc, .t_funcdecl, (.seq .t_funcdecl), .t_bool, .t_object_loc, .t_bool] .t_ext_expr
  | spec_binding_inst_function_decls_6_5 : Sign17 "spec_binding_inst_function_decls_6" [.t_env_loc, (.seq .t_funcdecl), .t_bool, .t_bool, .t_out] .t_ext_expr
  | spec_binding_inst_var_decls_4 : Sign17 "spec_binding_inst_var_decls" [.t_env_loc, (.seq .t_string), .t_bool, .t_bool] .t_ext_expr
  | spec_binding_inst_var_decls_1_6 : Sign17 "spec_binding_inst_var_decls_1" [.t_env_loc, .t_string, (.seq .t_string), .t_bool, .t_bool, .t_out] .t_ext_expr
  | spec_binding_inst_var_decls_2_5 : Sign17 "spec_binding_inst_var_decls_2" [.t_env_loc, (.seq .t_string), .t_bool, .t_bool, .t_out] .t_ext_expr
  | spec_build_error_2 : Sign17 "spec_build_error" [.t_value, .t_value] .t_ext_expr
  | spec_build_error_1_2 : Sign17 "spec_build_error_1" [.t_object_loc, .t_value] .t_ext_expr
  | spec_build_error_2_2 : Sign17 "spec_build_error_2" [.t_object_loc, .t_out] .t_ext_expr
  | spec_call_3 : Sign17 "spec_call" [.t_object_loc, .t_value, (.seq .t_value)] .t_ext_expr
  | spec_call_1_4 : Sign17 "spec_call_1" [.t_call, .t_object_loc, .t_value, (.seq .t_value)] .t_ext_expr
  | spec_call_array_is_array_1_1 : Sign17 "spec_call_array_is_array_1" [.t_value] .t_ext_expr
  | spec_call_array_is_array_2_3_1 : Sign17 "spec_call_array_is_array_2_3" [.t_string] .t_ext_expr
  | spec_call_array_new_1_1 : Sign17 "spec_call_array_new_1" [(.seq .t_value)] .t_ext_expr
  | spec_call_array_new_2_2 : Sign17 "spec_call_array_new_2" [.t_object_loc, (.seq .t_value)] .t_ext_expr
  | spec_call_array_new_3_3 : Sign17 "spec_call_array_new_3" [.t_object_loc, (.seq .t_value), .t_int] .t_ext_expr
  | spec_call_array_new_single_1_1 : Sign17 "spec_call_array_new_single_1" [.t_value] .t_ext_expr
  | spec_call_array_new_single_2_2 : Sign17 "spec_call_array_new_single_2" [.t_object_loc, .t_value] .t_ext_expr
  | spec_call_array_new_single_3_3 : Sign17 "spec_call_array_new_single_3" [.t_object_loc, .t_number, (.reply .t_int)] .t_ext_expr
  | spec_call_array_new_single_4_2 : Sign17 "spec_call_array_new_single_4" [.t_object_loc, .t_int] .t_ext_expr
  | spec_call_array_proto_join_2 : Sign17 "spec_call_array_proto_join" [.t_out, (.seq .t_value)] .t_ext_expr
  | spec_call_array_proto_join_1_3 : Sign17 "spec_call_array_proto_join_1" [.t_object_loc, .t_out, (.seq .t_value)] .t_ext_expr
  | spec_call_array_proto_join_2_3 : Sign17 "spec_call_array_proto_join_2" [.t_object_loc, (.reply .t_int), (.seq .t_value)] .t_ext_expr
  | spec_call_array_proto_join_3_3 : Sign17 "spec_call_array_proto_join_3" [.t_object_loc, .t_int, .t_value] .t_ext_expr
  | spec_call_array_proto_join_4_3 : Sign17 "spec_call_array_proto_join_4" [.t_object_loc, .t_int, .t_out] .t_ext_expr
  | spec_call_array_proto_join_5_4 : Sign17 "spec_call_array_proto_join_5" [.t_object_loc, .t_int, .t_string, (.reply .t_string)] .t_ext_expr
inductive Sign18 : String → List Ty → Ty → Prop where
  | spec_call_array_proto_join_elements_5 : Sign18 "spec_call_array_proto_join_elements" [.t_object_loc, .t_int, .t_int, .t_string, .t_string] .t_ext_expr
  | spec_call_array_proto_join_elements_1_5 : Sign18 "spec_call_array_proto_join_elements_1" [.t_object_loc, .t_int, .t_int, .t_string, .t_string] .t_ext_expr
  | spec_call_array_proto_join_elements_2_6 : Sign18 "spec_call_array_proto_join_elements_2" [.t_object_loc, .t_int, .t_int, .t_string, .t_string, (.reply .t_string)] .t_ext_expr
  | spec_call_array_proto_join_vtsfj_2 : Sign18 "spec_call_array_proto_join_vtsfj" [.t_object_loc, .t_int] (.request .t_string)
  | spec_call_array_proto_join_vtsfj_1_2 : Sign18 "spec_call_array_proto_join_vtsfj_1" [.t_object_loc, .t_out] (.request .t_string)
  | spec_call_array_proto_join_vtsfj_2_2 : Sign18 "spec_call_array_proto_join_vtsfj_2" [.t_object_loc, .t_out] (.request .t_string)
  | spec_call_array_proto_join_vtsfj_3_1 : Sign18 "spec_call_array_proto_join_vtsfj_3" [.t_out] (.request .t_string)
  | spec_call_array_proto_pop_1_1 : Sign18 "spec_call_array_proto_pop_1" [.t_out] .t_ext_expr
  | spec_call_array_proto_pop_2_2 : Sign18 "spec_call_array_proto_pop_2" [.t_object_loc, .t_out] .t_ext_expr
  | spec_call_array_proto_pop_3_2 : Sign18 "spec_call_array_proto_pop_3" [.t_object_loc, (.reply .t_int)] .t_ext_expr
  | spec_call_array_proto_pop_3_empty_1_1 : Sign18 "spec_call_array_proto_pop_3_empty_1" [.t_object_loc] .t_ext_expr
  | spec_call_array_proto_pop_3_empty_2_1 : Sign18 "spec_call_array_proto_pop_3_empty_2" [.t_out] .t_ext_expr
  | spec_call_array_proto_pop_3_nonempty_1_2 : Sign18 "spec_call_array_proto_pop_3_nonempty_1" [.t_object_loc, .t_int] .t_ext_expr
  | spec_call_array_proto_pop_3_nonempty_2_2 : Sign18 "spec_call_array_proto_pop_3_nonempty_2" [.t_object_loc, .t_out] .t_ext_expr
  | spec_call_array_proto_pop_3_nonempty_3_3 : Sign18 "spec_call_array_proto_pop_3_nonempty_3" [.t_object_loc, .t_value, .t_out] .t_ext_expr
  | spec_call_array_proto_pop_3_nonempty_4_4 : Sign18 "spec_call_array_proto_pop_3_nonempty_4" [.t_object_loc, .t_value, .t_value, .t_out] .t_ext_expr
  | spec_call_array_proto_pop_3_nonempty_5_2 : Sign18 "spec_call_array_proto_pop_3_nonempty_5" [.t_value, .t_out] .t_ext_expr
  | spec_call_array_proto_push_1_2 : Sign18 "spec_call_array_proto_push_1" [.t_out, (.seq .t_value)] .t_ext_expr
  | spec_call_array_proto_push_2_3 : Sign18 "spec_call_array_proto_push_2" [.t_object_loc, (.seq .t_value), .t_out] .t_ext_expr
  | spec_call_array_proto_push_3_3 : Sign18 "spec_call_array_proto_push_3" [.t_object_loc, (.seq .t_value), (.reply .t_int)] .t_ext_expr
  | spec_call_array_proto_push_4_3 : Sign18 "spec_call_array_proto_push_4" [.t_object_loc, (.seq .t_value), .t_int] .t_ext_expr
  | spec_call_array_proto_push_4_nonempty_1_4 : Sign18 "spec_call_array_proto_push_4_nonempty_1" [.t_object_loc, (.seq .t_value), .t_int, .t_value] .t_ext_expr
  | spec_call_array_proto_push_4_nonempty_2_5 : Sign18 "spec_call_array_proto_push_4_nonempty_2" [.t_object_loc, (.seq .t_value), .t_int, .t_value, .t_out] .t_ext_expr
  | spec_call_array_proto_push_4_nonempty_3_5 : Sign18 "spec_call_array_proto_push_4_nonempty_3" [.t_object_loc, (.seq .t_value), .t_int, .t_value, .t_out] .t_ext_expr
  | spec_call_array_proto_push_5_2 : Sign18 "spec_call_array_proto_push_5" [.t_object_loc, .t_value] .t_ext_expr
  | spec_call_array_proto_push_6_2 : Sign18 "spec_call_array_proto_push_6" [.t_value, .t_out] .t_ext_expr
  | spec_call_array_proto_to_string_1 : Sign18 "spec_call_array_proto_to_string" [.t_out] .t_ext_expr
  | spec_call_array_proto_to_string_1_2 : Sign18 "spec_call_array_proto_to_string_1" [.t_object_loc, .t_out] .t_ext_expr
  | spec_call_default_3 : Sign18 "spec_call_default" [.t_object_loc, .t_value, (.seq .t_value)] .t_ext_expr
  | spec_call_default_1_1 : Sign18 "spec_call_default_1" [.t_object_loc] .t_ext_expr
  | spec_call_default_2_1 : Sign18 "spec_call_default_2" [(.opt .t_funcbody)] .t_ext_expr
  | spec_call_default_3_1 : Sign18 "spec_call_default_3" [.t_out] .t_ext_expr
inductive Sign19 : String → List Ty → Ty → Prop where
  | spec_call_error_proto_to_string_1_1 : Sign19 "spec_call_error_proto_to_string_1" [.t_value] .t_ext_expr
  | spec_call_error_proto_to_string_2_2 : Sign19 "spec_call_error_proto_to_string_2" [.t_object_loc, .t_out] .t_ext_expr
  | spec_call_error_proto_to_string_3_2 : Sign19 "spec_call_error_proto_to_string_3" [.t_object_loc, .t_out] .t_ext_expr
  | spec_call_error_proto_to_string_4_3 : Sign19 "spec_call_error_proto_to_string_4" [.t_object_loc, .t_string, .t_out] .t_ext_expr
  | spec_call_error_proto_to_string_5_3 : Sign19 "spec_call_error_proto_to_string_5" [.t_object_loc, .t_string, .t_out] .t_ext_expr
  | spec_call_error_proto_to_string_6_3 : Sign19 "spec_call_error_proto_to_string_6" [.t_object_loc, .t_string, .t_out] .t_ext_expr
  | spec_call_global_eval_2 : Sign19 "spec_call_global_eval" [.t_bool, (.seq .t_value)] .t_ext_expr
  | spec_call_global_eval_1_2 : Sign19 "spec_call_global_eval_1" [.t_bool, .t_value] .t_ext_expr
  | spec_call_global_eval_2_1 : Sign19 "spec_call_global_eval_2" [.t_prog] .t_ext_expr
  | spec_call_global_eval_3_1 : Sign19 "spec_call_global_eval_3" [.t_out] .t_ext_expr
  | spec_call_global_is_finite_1_1 : Sign19 "spec_call_global_is_finite_1" [.t_out] .t_ext_expr
  | spec_call_global_is_nan_1_1 : Sign19 "spec_call_global_is_nan_1" [.t_out] .t_ext_expr
  | spec_call_object_call_1_2 : Sign19 "spec_call_object_call_1" [.t_value, (.seq .t_value)] .t_ext_expr
  | spec_call_object_create_1_2 : Sign19 "spec_call_object_create_1" [.t_value, .t_value] .t_ext_expr
  | spec_call_object_create_2_3 : Sign19 "spec_call_object_create_2" [.t_out, .t_value, .t_value] .t_ext_expr
  | spec_call_object_create_3_2 : Sign19 "spec_call_object_create_3" [.t_object_loc, .t_value] .t_ext_expr
  | spec_call_object_define_prop_1_3 : Sign19 "spec_call_object_define_prop_1" [.t_value, .t_value, .t_value] .t_ext_expr
  | spec_call_object_define_prop_2_3 : Sign19 "spec_call_object_define_prop_2" [.t_object_loc, .t_out, .t_value] .t_ext_expr
  | spec_call_object_define_prop_3_3 : Sign19 "spec_call_object_define_prop_3" [.t_object_loc, .t_string, (.reply .t_descriptor)] .t_ext_expr
  | spec_call_object_define_prop_4_2 : Sign19 "spec_call_object_define_prop_4" [.t_object_loc, .t_out] .t_ext_expr
  | spec_call_object_define_props_1_2 : Sign19 "spec_call_object_define_props_1" [.t_value, .t_value] .t_ext_expr
  | spec_call_object_define_props_2_2 : Sign19 "spec_call_object_define_props_2" [.t_out, .t_object_loc] .t_ext_expr
  | spec_call_object_define_props_3_4 : Sign19 "spec_call_object_define_props_3" [.t_object_loc, .t_object_loc, (.seq .t_string), (.seq (.pair .t_string .t_descriptor))] .t_ext_expr
  | spec_call_object_define_props_4_6 : Sign19 "spec_call_object_define_props_4" [.t_out, .t_object_loc, .t_object_loc, .t_string, (.seq .t_string), (.seq (.pair .t_string .t_descriptor))] .t_ext_expr
  | spec_call_object_define_props_5_6 : Sign19 "spec_call_object_define_props_5" [.t_object_loc, .t_object_loc, .t_string, (.seq .t_string), (.seq (.pair .t_string .t_descriptor)), (.reply .t_descriptor)] .t_ext_expr
  | spec_call_object_define_props_6_2 : Sign19 "spec_call_object_define_props_6" [.t_object_loc, (.seq (.pair .t_string .t_descriptor))] .t_ext_expr
  | spec_call_object_define_props_7_3 : Sign19 "spec_call_object_define_props_7" [.t_out, .t_object_loc, (.seq (.pair .t_string .t_descriptor))] .t_ext_expr
  | spec_call_object_freeze_1_1 : Sign19 "spec_call_object_freeze_1" [.t_value] .t_ext_expr
  | spec_call_object_freeze_2_2 : Sign19 "spec_call_object_freeze_2" [.t_object_loc, (.seq .t_string)] .t_ext_expr
  | spec_call_object_freeze_3_4 : Sign19 "spec_call_object_freeze_3" [.t_object_loc, .t_string, (.seq .t_string), (.reply .t_full_descriptor)] .t_ext_expr
  | spec_call_object_freeze_4_4 : Sign19 "spec_call_object_freeze_4" [.t_object_loc, .t_string, (.seq .t_string), .t_full_descriptor] .t_ext_expr
  | spec_call_object_freeze_5_3 : Sign19 "spec_call_object_freeze_5" [.t_object_loc, (.seq .t_string), .t_out] .t_ext_expr
inductive Sign20 : String → List Ty → Ty → Prop where
  | spec_call_object_get_own_prop_descriptor_1_2 : Sign20 "spec_call_object_get_own_prop_descriptor_1" [.t_value, .t_value] .t_ext_expr
  | spec_call_object_get_own_prop_descriptor_2_2 : Sign20 "spec_call_object_get_own_prop_descriptor_2" [.t_object_loc, .t_out] .t_ext_expr
  | spec_call_object_get_proto_of_1_1 : Sign20 "spec_call_object_get_proto_of_1" [.t_value] .t_ext_expr
  | spec_call_object_is_extensible_1_1 : Sign20 "spec_call_object_is_extensible_1" [.t_value] .t_ext_expr
  | spec_call_object_is_frozen_1_1 : Sign20 "spec_call_object_is_frozen_1" [.t_value] .t_ext_expr
  | spec_call_object_is_frozen_2_2 : Sign20 "spec_call_object_is_frozen_2" [.t_object_loc, (.seq .t_string)] .t_ext_expr
  | spec_call_object_is_frozen_3_3 : Sign20 "spec_call_object_is_frozen_3" [.t_object_loc, (.seq .t_string), (.reply .t_full_descriptor)] .t_ext_expr
  | spec_call_object_is_frozen_4_3 : Sign20 "spec_call_object_is_frozen_4" [.t_object_loc, (.seq .t_string), .t_full_descriptor] .t_ext_expr
  | spec_call_object_is_frozen_5_3 : Sign20 "spec_call_object_is_frozen_5" [.t_object_loc, (.seq .t_string), .t_full_descriptor] .t_ext_expr
  | spec_call_object_is_sealed_1_1 : Sign20 "spec_call_object_is_sealed_1" [.t_value] .t_ext_expr
  | spec_call_object_is_sealed_2_2 : Sign20 "spec_call_object_is_sealed_2" [.t_object_loc, (.seq .t_string)] .t_ext_expr
  | spec_call_object_is_sealed_3_3 : Sign20 "spec_call_object_is_sealed_3" [.t_object_loc, (.seq .t_string), (.reply .t_full_descriptor)] .t_ext_expr
  | spec_call_object_new_1_1 : Sign20 "spec_call_object_new_1" [.t_value] .t_ext_expr
  | spec_call_object_prevent_extensions_1_1 : Sign20 "spec_call_object_prevent_extensions_1" [.t_value] .t_ext_expr
  | spec_call_object_proto_has_own_prop_1_2 : Sign20 "spec_call_object_proto_has_own_prop_1" [.t_out, .t_value] .t_ext_expr
  | spec_call_object_proto_has_own_prop_2_2 : Sign20 "spec_call_object_proto_has_own_prop_2" [.t_out, .t_string] .t_ext_expr
  | spec_call_object_proto_has_own_prop_3_1 : Sign20 "spec_call_object_proto_has_own_prop_3" [(.reply .t_full_descriptor)] .t_ext_expr
  | spec_call_object_proto_is_prototype_of_2_1_2 : Sign20 "spec_call_object_proto_is_prototype_of_2_1" [.t_value, .t_value] .t_ext_expr
  | spec_call_object_proto_is_prototype_of_2_2_2 : Sign20 "spec_call_object_proto_is_prototype_of_2_2" [.t_out, .t_object_loc] .t_ext_expr
  | spec_call_object_proto_is_prototype_of_2_3_2 : Sign20 "spec_call_object_proto_is_prototype_of_2_3" [.t_object_loc, .t_object_loc] .t_ext_expr
  | spec_call_object_proto_is_prototype_of_2_4_2 : Sign20 "spec_call_object_proto_is_prototype_of_2_4" [.t_object_loc, .t_value] .t_ext_expr
  | spec_call_object_proto_prop_is_enumerable_1_2 : Sign20 "spec_call_object_proto_prop_is_enumerable_1" [.t_value, .t_value] .t_ext_expr
  | spec_call_object_proto_prop_is_enumerable_2_2 : Sign20 "spec_call_object_proto_prop_is_enumerable_2" [.t_value, .t_out] .t_ext_expr
  | spec_call_object_proto_prop_is_enumerable_3_2 : Sign20 "spec_call_object_proto_prop_is_enumerable_3" [.t_out, .t_string] .t_ext_expr
  | spec_call_object_proto_prop_is_enumerable_4_1 : Sign20 "spec_call_object_proto_prop_is_enumerable_4" [(.reply .t_full_descriptor)] .t_ext_expr
  | spec_call_object_proto_to_string_1_1 : Sign20 "spec_call_object_proto_to_string_1" [.t_value] .t_ext_expr
  | spec_call_object_proto_to_string_2_1 : Sign20 "spec_call_object_proto_to_string_2" [.t_out] .t_ext_expr
  | spec_call_object_seal_1_1 : Sign20 "spec_call_object_seal_1" [.t_value] .t_ext_expr
  | spec_call_object_seal_2_2 : Sign20 "spec_call_object_seal_2" [.t_object_loc, (.seq .t_string)] .t_ext_expr
  | spec_call_object_seal_3_4 : Sign20 "spec_call_object_seal_3" [.t_object_loc, .t_string, (.seq .t_string), (.reply .t_full_descriptor)] .t_ext_expr
  | spec_call_object_seal_4_3 : Sign20 "spec_call_object_seal_4" [.t_object_loc, (.seq .t_string), .t_out] .t_ext_expr
  | spec_call_prealloc_3 : Sign20 "spec_call_prealloc" [.t_prealloc, .t_value, (.seq .t_value)] .t_ext_expr
inductive Sign21 : String → List Ty → Ty → Prop where
  | spec_call_string_non_empty_1 : Sign21 "spec_call_string_non_empty" [.t_out] .t_ext_expr
  | spec_check_object_coercible_1 : Sign21 "spec_check_object_coercible" [.t_value] .t_ext_expr
  | spec_construct_2 : Sign21 "spec_construct" [.t_object_loc, (.seq .t_value)] .t_ext_expr
  | spec_construct_1_3 : Sign21 "spec_construct_1" [.t_construct, .t_object_loc, (.seq .t_value)] .t_ext_expr
  | spec_construct_1_after_bind_3 : Sign21 "spec_construct_1_after_bind" [.t_object_loc, (.seq .t_value), .t_object_loc] .t_ext_expr
  | spec_construct_bool_1_1 : Sign21 "spec_construct_bool_1" [.t_out] .t_ext_expr
  | spec_construct_default_2 : Sign21 "spec_construct_default" [.t_object_loc, (.seq .t_value)] .t_ext_expr
  | spec_construct_default_1_3 : Sign21 "spec_construct_default_1" [.t_object_loc, (.seq .t_value), .t_out] .t_ext_expr
  | spec_construct_default_2_2 : Sign21 "spec_construct_default_2" [.t_object_loc, .t_out] .t_ext_expr
  | spec_construct_number_1_1 : Sign21 "spec_construct_number_1" [.t_out] .t_ext_expr
  | spec_construct_prealloc_2 : Sign21 "spec_construct_prealloc" [.t_prealloc, (.seq .t_value)] .t_ext_expr
  | spec_construct_string_1_1 : Sign21 "spec_construct_string_1" [.t_value] .t_ext_expr
  | spec_construct_string_2_1 : Sign21 "spec_construct_string_2" [.t_out] .t_ext_expr
  | spec_convert_twice_2 : Sign21 "spec_convert_twice" [.t_ext_expr, .t_ext_expr] (.request (.pair .t_value .t_value))
  | spec_convert_twice_1_2 : Sign21 "spec_convert_twice_1" [.t_out, .t_ext_expr] (.request (.pair .t_value .t_value))
  | spec_convert_twice_2_2 : Sign21 "spec_convert_twice_2" [.t_value, .t_out] (.request (.pair .t_value .t_value))
  | spec_create_arguments_object_5 : Sign21 "spec_create_arguments_object" [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool] .t_ext_expr
  | spec_create_arguments_object_1_7 : Sign21 "spec_create_arguments_object_1" [.t_object_loc, (.seq .t_string), (.seq .t_value), (.seq .t_env_loc), .t_bool, .t_object_loc, .t_out] .t_ext_expr
  | spec_create_arguments_object_2_4 : Sign21 "spec_create_arguments_object_2" [.t_object_loc, .t_bool, .t_object_loc, .t_out] .t_ext_expr
  | spec_create_arguments_object_3_4 : Sign21 "spec_create_arguments_object_3" [.t_object_loc, .t_value, .t_attributes, .t_out] .t_ext_expr
  | spec_create_arguments_object_4_2 : Sign21 "spec_create_arguments_object_4" [.t_object_loc, .t_out] .t_ext_expr
  | spec_create_new_function_in_3 : Sign21 "spec_create_new_function_in" [.t_execution_ctx, (.seq .t_string), .t_funcbody] .t_ext_expr
  | spec_creating_function_object_4 : Sign21 "spec_creating_function_object" [(.seq .t_string), .t_funcbody, (.seq .t_env_loc), .t_bool] .t_ext_expr
  | spec_creating_function_object_1_3 : Sign21 "spec_creating_function_object_1" [.t_bool, .t_object_loc, .t_out] .t_ext_expr
  | spec_creating_function_object_2_3 : Sign21 "spec_creating_function_object_2" [.t_bool, .t_object_loc, .t_out] .t_ext_expr
  | spec_creating_function_object_3_2 : Sign21 "spec_creating_function_object_3" [.t_object_loc, .t_out] .t_ext_expr
  | spec_creating_function_object_4_2 : Sign21 "spec_creating_function_object_4" [.t_object_loc, .t_out] .t_ext_expr
  | spec_creating_function_object_proto_1 : Sign21 "spec_creating_function_object_proto" [.t_object_loc] .t_ext_expr
  | spec_creating_function_object_proto_1_2 : Sign21 "spec_creating_function_object_proto_1" [.t_object_loc, .t_out] .t_ext_expr
  | spec_creating_function_object_proto_2_3 : Sign21 "spec_creating_function_object_proto_2" [.t_object_loc, .t_object_loc, .t_out] .t_ext_expr
  | spec_entering_eval_code_3 : Sign21 "spec_entering_eval_code" [.t_bool, .t_funcbody, .t_ext_expr] .t_ext_expr
  | spec_entering_eval_code_1_3 : Sign21 "spec_entering_eval_code_1" [.t_funcbody, .t_ext_expr, .t_bool] .t_ext_expr
inductive Sign22 : String → List Ty → Ty → Prop where
  | spec_entering_eval_code_2_2 : Sign22 "spec_entering_eval_code_2" [.t_out, .t_ext_expr] .t_ext_expr
  | spec_entering_func_code_4 : Sign22 "spec_entering_func_code" [.t_object_loc, .t_value, (.seq .t_value), .t_ext_expr] .t_ext_expr
  | spec_entering_func_code_1_6 : Sign22 "spec_entering_func_code_1" [.t_object_loc, (.seq .t_value), .t_funcbody, .t_value, .t_bool, .t_ext_expr] .t_ext_expr
  | spec_entering_func_code_2_5 : Sign22 "spec_entering_func_code_2" [.t_object_loc, (.seq .t_value), .t_funcbody, .t_out, .t_ext_expr] .t_ext_expr
  | spec_entering_func_code_3_6 : Sign22 "spec_entering_func_code_3" [.t_object_loc, (.seq .t_value), .t_bool, .t_funcbody, .t_value, .t_ext_expr] .t_ext_expr
  | spec_entering_func_code_4_2 : Sign22 "spec_entering_func_code_4" [.t_out, .t_ext_expr] .t_ext_expr
  | spec_env_record_create_immutable_binding_2 : Sign22 "spec_env_record_create_immutable_binding" [.t_env_loc, .t_string] .t_ext_expr
  | spec_env_record_create_mutable_binding_3 : Sign22 "spec_env_record_create_mutable_binding" [.t_env_loc, .t_string, (.opt .t_bool)] .t_ext_expr
  | spec_env_record_create_mutable_binding_1_4 : Sign22 "spec_env_record_create_mutable_binding_1" [.t_env_loc, .t_string, .t_bool, .t_env_record] .t_ext_expr
  | spec_env_record_create_mutable_binding_2_5 : Sign22 "spec_env_record_create_mutable_binding_2" [.t_env_loc, .t_string, .t_bool, .t_object_loc, .t_out] .t_ext_expr
  | spec_env_record_create_mutable_binding_3_1 : Sign22 "spec_env_record_create_mutable_binding_3" [.t_out] .t_ext_expr
  | spec_env_record_create_set_mutable_binding_5 : Sign22 "spec_env_record_create_set_mutable_binding" [.t_env_loc, .t_string, (.opt .t_bool), .t_value, .t_bool] .t_ext_expr
  | spec_env_record_create_set_mutable_binding_1_5 : Sign22 "spec_env_record_create_set_mutable_binding_1" [.t_out, .t_env_loc, .t_string, .t_value, .t_bool] .t_ext_expr
  | spec_env_record_delete_binding_2 : Sign22 "spec_env_record_delete_binding" [.t_env_loc, .t_string] .t_ext_expr
  | spec_env_record_delete_binding_1_3 : Sign22 "spec_env_record_delete_binding_1" [.t_env_loc, .t_string, .t_env_record] .t_ext_expr
  | spec_env_record_get_binding_value_3 : Sign22 "spec_env_record_get_binding_value" [.t_env_loc, .t_string, .t_bool] .t_ext_expr
  | spec_env_record_get_binding_value_1_4 : Sign22 "spec_env_record_get_binding_value_1" [.t_env_loc, .t_string, .t_bool, .t_env_record] .t_ext_expr
  | spec_env_record_get_binding_value_2_4 : Sign22 "spec_env_record_get_binding_value_2" [.t_string, .t_bool, .t_object_loc, .t_out] .t_ext_expr
  | spec_env_record_has_binding_2 : Sign22 "spec_env_record_has_binding" [.t_env_loc, .t_string] .t_ext_expr
  | spec_env_record_has_binding_1_3 : Sign22 "spec_env_record_has_binding_1" [.t_env_loc, .t_string, .t_env_record] .t_ext_expr
  | spec_env_record_implicit_this_value_1 : Sign22 "spec_env_record_implicit_this_value" [.t_env_loc] .t_ext_expr
  | spec_env_record_implicit_this_value_1_2 : Sign22 "spec_env_record_implicit_this_value_1" [.t_env_loc, .t_env_record] .t_ext_expr
  | spec_env_record_initialize_immutable_binding_3 : Sign22 "spec_env_record_initialize_immutable_binding" [.t_env_loc, .t_string, .t_value] .t_ext_expr
  | spec_env_record_set_mutable_binding_4 : Sign22 "spec_env_record_set_mutable_binding" [.t_env_loc, .t_string, .t_value, .t_bool] .t_ext_expr
  | spec_env_record_set_mutable_binding_1_5 : Sign22 "spec_env_record_set_mutable_binding_1" [.t_env_loc, .t_string, .t_value, .t_bool, .t_env_record] .t_ext_expr
  | spec_equal_2 : Sign22 "spec_equal" [.t_value, .t_value] .t_ext_expr
  | spec_equal_1_4 : Sign22 "spec_equal_1" [.t_type, .t_type, .t_value, .t_value] .t_ext_expr
  | spec_equal_2_1 : Sign22 "spec_equal_2" [.t_bool] .t_ext_expr
  | spec_equal_3_3 : Sign22 "spec_equal_3" [.t_value, .t_conv, .t_value] .t_ext_expr
  | spec_equal_4_2 : Sign22 "spec_equal_4" [.t_value, .t_out] .t_ext_expr
  | spec_error_1 : Sign22 "spec_error" [.t_native_error] .t_ext_expr
  | spec_error_1_1 : Sign22 "spec_error_1" [.t_out] .t_ext_expr
inductive Sign23 : String → List Ty → Ty → Prop where
  | spec_error_or_cst_3 : Sign23 "spec_error_or_cst" [.t_bool, .t_native_error, .t_value] .t_ext_expr
  | spec_error_or_void_2 : Sign23 "spec_error_or_void" [.t_bool, .t_native_error] .t_ext_expr
  | spec_error_spec_1 {a : Ty} : Sign23 "spec_error_spec" [.t_native_error] (.request a)
  | spec_error_spec_1_1 {a : Ty} : Sign23 "spec_error_spec_1" [.t_out] (.request a)
  | spec_expr_get_value_1 : Sign23 "spec_expr_get_value" [.t_expr] (.request .t_value)
  | spec_expr_get_value_1_1 : Sign23 "spec_expr_get_value_1" [.t_out] (.request .t_value)
  | spec_expr_get_value_conv_2 : Sign23 "spec_expr_get_value_conv" [.t_conv, .t_expr] (.request .t_value)
  | spec_expr_get_value_conv_1_2 : Sign23 "spec_expr_get_value_conv_1" [.t_conv, (.reply .t_value)] (.request .t_value)
  | spec_expr_get_value_conv_2_1 : Sign23 "spec_expr_get_value_conv_2" [.t_out] (.request .t_value)
  | spec_from_descriptor_1 : Sign23 "spec_from_descriptor" [(.reply .t_full_descriptor)] .t_ext_expr
  | spec_from_descriptor_1_2 : Sign23 "spec_from_descriptor_1" [.t_attributes, .t_out] .t_ext_expr
  | spec_from_descriptor_2_3 : Sign23 "spec_from_descriptor_2" [.t_object_loc, .t_attributes_data, .t_out] .t_ext_expr
  | spec_from_descriptor_3_3 : Sign23 "spec_from_descriptor_3" [.t_object_loc, .t_attributes_accessor, .t_out] .t_ext_expr
  | spec_from_descriptor_4_3 : Sign23 "spec_from_descriptor_4" [.t_object_loc, .t_attributes, .t_out] .t_ext_expr
  | spec_from_descriptor_5_3 : Sign23 "spec_from_descriptor_5" [.t_object_loc, .t_attributes, .t_out] .t_ext_expr
  | spec_from_descriptor_6_2 : Sign23 "spec_from_descriptor_6" [.t_object_loc, .t_out] .t_ext_expr
  | spec_function_get_1_3 : Sign23 "spec_function_get_1" [.t_object_loc, .t_string, .t_out] .t_ext_expr
  | spec_function_has_instance_1_2 : Sign23 "spec_function_has_instance_1" [.t_object_loc, .t_out] .t_ext_expr
  | spec_function_has_instance_2_2 : Sign23 "spec_function_has_instance_2" [.t_object_loc, .t_object_loc] .t_ext_expr
  | spec_function_has_instance_3_2 : Sign23 "spec_function_has_instance_3" [.t_object_loc, .t_value] .t_ext_expr
  | spec_function_has_instance_after_bind_1_2 : Sign23 "spec_function_has_instance_after_bind_1" [.t_object_loc, .t_value] .t_ext_expr
  | spec_function_has_instance_after_bind_2_2 : Sign23 "spec_function_has_instance_after_bind_2" [.t_object_loc, .t_value] .t_ext_expr
  | spec_function_proto_apply_3 : Sign23 "spec_function_proto_apply" [.t_object_loc, .t_value, .t_value] .t_ext_expr
  | spec_function_proto_apply_1_4 : Sign23 "spec_function_proto_apply_1" [.t_object_loc, .t_value, .t_object_loc, .t_out] .t_ext_expr
  | spec_function_proto_apply_2_4 : Sign23 "spec_function_proto_apply_2" [.t_object_loc, .t_value, .t_object_loc, (.reply .t_int)] .t_ext_expr
  | spec_function_proto_apply_3_3 : Sign23 "spec_function_proto_apply_3" [.t_object_loc, .t_value, (.reply (.seq .t_value))] .t_ext_expr
  | spec_function_proto_apply_get_args_3 : Sign23 "spec_function_proto_apply_get_args" [.t_object_loc, .t_int, .t_int] (.request (.seq .t_value))
  | spec_function_proto_apply_get_args_1_4 : Sign23 "spec_function_proto_apply_get_args_1" [.t_object_loc, .t_int, .t_int, .t_out] (.request (.seq .t_value))
  | spec_function_proto_apply_get_args_2_4 : Sign23 "spec_function_proto_apply_get_args_2" [.t_object_loc, .t_int, .t_int, .t_out] (.request (.seq .t_value))
  | spec_function_proto_apply_get_args_3_2 : Sign23 "spec_function_proto_apply_get_args_3" [.t_value, (.reply (.seq .t_value))] (.request (.seq .t_value))
  | spec_function_proto_bind_1_3 : Sign23 "spec_function_proto_bind_1" [.t_object_loc, .t_value, (.seq .t_value)] .t_ext_expr
  | spec_function_proto_bind_2_3 : Sign23 "spec_function_proto_bind_2" [.t_object_loc, .t_value, (.seq .t_value)] .t_ext_expr
inductive Sign24 : String → List Ty → Ty → Prop where
  | spec_function_proto_bind_3_2 : Sign24 "spec_function_proto_bind_3" [.t_object_loc, (.reply .t_int)] .t_ext_expr
  | spec_function_proto_bind_4_2 : Sign24 "spec_function_proto_bind_4" [.t_object_loc, .t_int] .t_ext_expr
  | spec_function_proto_bind_5_1 : Sign24 "spec_function_proto_bind_5" [.t_object_loc] .t_ext_expr
  | spec_function_proto_bind_6_2 : Sign24 "spec_function_proto_bind_6" [.t_object_loc, .t_out] .t_ext_expr
  | spec_function_proto_bind_7_2 : Sign24 "spec_function_proto_bind_7" [.t_object_loc, .t_out] .t_ext_expr
  | spec_function_proto_bind_length_2 : Sign24 "spec_function_proto_bind_length" [.t_object_loc, (.seq .t_value)] (.request .t_int)
  | spec_function_proto_bind_length_1_2 : Sign24 "spec_function_proto_bind_length_1" [.t_object_loc, (.seq .t_value)] (.request .t_int)
  | spec_function_proto_bind_length_2_2 : Sign24 "spec_function_proto_bind_length_2" [(.seq .t_value), .t_out] (.request .t_int)
  | spec_function_proto_bind_length_3_2 : Sign24 "spec_function_proto_bind_length_3" [(.reply .t_int), (.seq .t_value)] (.request .t_int)
  | spec_get_value_1 : Sign24 "spec_get_value" [.t_resvalue] (.request .t_value)
  | spec_get_value_ref_b_1_1 : Sign24 "spec_get_value_ref_b_1" [.t_out] (.request .t_value)
  | spec_get_value_ref_c_1_1 : Sign24 "spec_get_value_ref_c_1" [.t_out] (.request .t_value)
  | spec_lexical_env_get_identifier_ref_3 : Sign24 "spec_lexical_env_get_identifier_ref" [(.seq .t_env_loc), .t_string, .t_bool] (.request .t_ref)
  | spec_lexical_env_get_identifier_ref_1_4 : Sign24 "spec_lexical_env_get_identifier_ref_1" [.t_env_loc, (.seq .t_env_loc), .t_string, .t_bool] (.request .t_ref)
  | spec_lexical_env_get_identifier_ref_2_5 : Sign24 "spec_lexical_env_get_identifier_ref_2" [.t_env_loc, (.seq .t_env_loc), .t_string, .t_bool, .t_out] (.request .t_ref)
  | spec_list_expr_1 : Sign24 "spec_list_expr" [(.seq .t_expr)] (.request (.seq .t_value))
  | spec_list_expr_1_2 : Sign24 "spec_list_expr_1" [(.seq .t_value), (.seq .t_expr)] (.request (.seq .t_value))
  | spec_list_expr_2_3 : Sign24 "spec_list_expr_2" [(.seq .t_value), (.reply .t_value), (.seq .t_expr)] (.request (.seq .t_value))
  | spec_make_arg_getter_2 : Sign24 "spec_make_arg_getter" [.t_string, (.seq .t_env_loc)] .t_ext_expr
  | spec_make_arg_setter_2 : Sign24 "spec_make_arg_setter" [.t_string, (.seq .t_env_loc)] .t_ext_expr
  | spec_object_can_put_2 : Sign24 "spec_object_can_put" [.t_object_loc, .t_string] .t_ext_expr
  | spec_object_can_put_1_3 : Sign24 "spec_object_can_put_1" [.t_builtin_can_put, .t_object_loc, .t_string] .t_ext_expr
  | spec_object_can_put_2_3 : Sign24 "spec_object_can_put_2" [.t_object_loc, .t_string, (.reply .t_full_descriptor)] .t_ext_expr
  | spec_object_can_put_4_3 : Sign24 "spec_object_can_put_4" [.t_object_loc, .t_string, .t_value] .t_ext_expr
  | spec_object_can_put_5_2 : Sign24 "spec_object_can_put_5" [.t_object_loc, (.reply .t_full_descriptor)] .t_ext_expr
  | spec_object_can_put_6_2 : Sign24 "spec_object_can_put_6" [.t_attributes_data, .t_bool] .t_ext_expr
  | spec_object_default_value_2 : Sign24 "spec_object_default_value" [.t_object_loc, (.opt .t_preftype)] .t_ext_expr
  | spec_object_default_value_1_3 : Sign24 "spec_object_default_value_1" [.t_builtin_default_value, .t_object_loc, (.opt .t_preftype)] .t_ext_expr
  | spec_object_default_value_2_3 : Sign24 "spec_object_default_value_2" [.t_object_loc, .t_preftype, .t_preftype] .t_ext_expr
  | spec_object_default_value_3_2 : Sign24 "spec_object_default_value_3" [.t_object_loc, .t_preftype] .t_ext_expr
  | spec_object_default_value_4_0 : Sign24 "spec_object_default_value_4" [] .t_ext_expr
  | spec_object_default_value_sub_1_3 : Sign24 "spec_object_default_value_sub_1" [.t_object_loc, .t_string, .t_ext_expr] .t_ext_expr
inductive Sign25 : String → List Ty → Ty → Prop where
  | spec_object_default_value_sub_2_3 : Sign25 "spec_object_default_value_sub_2" [.t_object_loc, .t_out, .t_ext_expr] .t_ext_expr
  | spec_object_default_value_sub_3_2 : Sign25 "spec_object_default_value_sub_3" [.t_out, .t_ext_expr] .t_ext_expr
  | spec_object_define_own_prop_4 : Sign25 "spec_object_define_own_prop" [.t_object_loc, .t_string, .t_descriptor, .t_bool] .t_ext_expr
  | spec_object_define_own_prop_1_5 : Sign25 "spec_object_define_own_prop_1" [.t_builtin_define_own_prop, .t_object_loc, .t_string, .t_descriptor, .t_bool] .t_ext_expr
  | spec_object_define_own_prop_2_5 : Sign25 "spec_object_define_own_prop_2" [.t_object_loc, .t_string, .t_descriptor, .t_bool, (.reply .t_full_descriptor)] .t_ext_expr
  | spec_object_define_own_prop_3_6 : Sign25 "spec_object_define_own_prop_3" [.t_object_loc, .t_string, .t_descriptor, .t_bool, .t_full_descriptor, .t_bool] .t_ext_expr
  | spec_object_define_own_prop_4_5 : Sign25 "spec_object_define_own_prop_4" [.t_object_loc, .t_string, .t_attributes, .t_descriptor, .t_bool] .t_ext_expr
  | spec_object_define_own_prop_5_5 : Sign25 "spec_object_define_own_prop_5" [.t_object_loc, .t_string, .t_attributes, .t_descriptor, .t_bool] .t_ext_expr
  | spec_object_define_own_prop_6a_5 : Sign25 "spec_object_define_own_prop_6a" [.t_object_loc, .t_string, .t_attributes, .t_descriptor, .t_bool] .t_ext_expr
  | spec_object_define_own_prop_6b_5 : Sign25 "spec_object_define_own_prop_6b" [.t_object_loc, .t_string, .t_attributes, .t_descriptor, .t_bool] .t_ext_expr
  | spec_object_define_own_prop_6c_5 : Sign25 "spec_object_define_own_prop_6c" [.t_object_loc, .t_string, .t_attributes, .t_descriptor, .t_bool] .t_ext_expr
  | spec_object_define_own_prop_array_2_5 : Sign25 "spec_object_define_own_prop_array_2" [.t_object_loc, .t_string, .t_descriptor, .t_bool, (.reply .t_full_descriptor)] .t_ext_expr
  | spec_object_define_own_prop_array_2_1_6 : Sign25 "spec_object_define_own_prop_array_2_1" [.t_object_loc, .t_string, .t_descriptor, .t_bool, .t_descriptor, .t_value] .t_ext_expr
  | spec_object_define_own_prop_array_3_5 : Sign25 "spec_object_define_own_prop_array_3" [.t_object_loc, .t_descriptor, .t_bool, .t_descriptor, .t_int] .t_ext_expr
  | spec_object_define_own_prop_array_3c_7 : Sign25 "spec_object_define_own_prop_array_3c" [.t_object_loc, .t_value, (.reply .t_int), .t_descriptor, .t_bool, .t_descriptor, .t_int] .t_ext_expr
  | spec_object_define_own_prop_array_3d_e_7 : Sign25 "spec_object_define_own_prop_array_3d_e" [.t_object_loc, .t_out, .t_int, .t_descriptor, .t_bool, .t_descriptor, .t_int] .t_ext_expr
  | spec_object_define_own_prop_array_3f_g_6 : Sign25 "spec_object_define_own_prop_array_3f_g" [.t_object_loc, .t_int, .t_int, .t_descriptor, .t_bool, .t_descriptor] .t_ext_expr
  | spec_object_define_own_prop_array_3h_i_6 : Sign25 "spec_object_define_own_prop_array_3h_i" [.t_object_loc, .t_int, .t_int, .t_descriptor, .t_bool, .t_descriptor] .t_ext_expr
  | spec_object_define_own_prop_array_3j_7 : Sign25 "spec_object_define_own_prop_array_3j" [.t_object_loc, .t_int, .t_int, .t_descriptor, .t_bool, .t_bool, .t_descriptor] .t_ext_expr
  | spec_object_define_own_prop_array_3k_l_8 : Sign25 "spec_object_define_own_prop_array_3k_l" [.t_object_loc, .t_out, .t_int, .t_int, .t_descriptor, .t_bool, .t_bool, .t_descriptor] .t_ext_expr
  | spec_object_define_own_prop_array_3l_6 : Sign25 "spec_object_define_own_prop_array_3l" [.t_object_loc, .t_int, .t_int, .t_descriptor, .t_bool, .t_bool] .t_ext_expr
  | spec_object_define_own_prop_array_3l_ii_6 : Sign25 "spec_object_define_own_prop_array_3l_ii" [.t_object_loc, .t_int, .t_int, .t_descriptor, .t_bool, .t_bool] .t_ext_expr
  | spec_object_define_own_prop_array_3l_ii_1_7 : Sign25 "spec_object_define_own_prop_array_3l_ii_1" [.t_object_loc, .t_int, .t_int, .t_descriptor, .t_bool, .t_bool, .t_out] .t_ext_expr
  | spec_object_define_own_prop_array_3l_ii_2_7 : Sign25 "spec_object_define_own_prop_array_3l_ii_2" [.t_object_loc, .t_int, .t_int, .t_descriptor, .t_bool, .t_bool, .t_out] .t_ext_expr
  | spec_object_define_own_prop_array_3l_iii_1_5 : Sign25 "spec_object_define_own_prop_array_3l_iii_1" [.t_object_loc, .t_int, .t_descriptor, .t_bool, .t_bool] .t_ext_expr
  | spec_object_define_own_prop_array_3l_iii_2_4 : Sign25 "spec_object_define_own_prop_array_3l_iii_2" [.t_object_loc, .t_descriptor, .t_bool, .t_bool] .t_ext_expr
  | spec_object_define_own_prop_array_3l_iii_3_3 : Sign25 "spec_object_define_own_prop_array_3l_iii_3" [.t_object_loc, .t_descriptor, .t_bool] .t_ext_expr
  | spec_object_define_own_prop_array_3l_iii_4_3 : Sign25 "spec_object_define_own_prop_array_3l_iii_4" [.t_object_loc, .t_bool, .t_out] .t_ext_expr
  | spec_object_define_own_prop_array_3m_n_2 : Sign25 "spec_object_define_own_prop_array_3m_n" [.t_object_loc, .t_bool] .t_ext_expr
  | spec_object_define_own_prop_array_4a_6 : Sign25 "spec_object_define_own_prop_array_4a" [.t_object_loc, .t_string, .t_descriptor, .t_bool, .t_descriptor, .t_int] .t_ext_expr
  | spec_object_define_own_prop_array_4b_7 : Sign25 "spec_object_define_own_prop_array_4b" [.t_object_loc, .t_string, (.reply .t_int), .t_descriptor, .t_bool, .t_descriptor, .t_int] .t_ext_expr
  | spec_object_define_own_prop_array_4c_7 : Sign25 "spec_object_define_own_prop_array_4c" [.t_object_loc, .t_int, .t_descriptor, .t_bool, .t_int, .t_descriptor, .t_out] .t_ext_expr
inductive Sign26 : String → List Ty → Ty → Prop where
  | spec_object_define_own_prop_array_5_4 : Sign26 "spec_object_define_own_prop_array_5" [.t_object_loc, .t_string, .t_descriptor, .t_bool] .t_ext_expr
  | spec_object_define_own_prop_array_branch_3_4_6 : Sign26 "spec_object_define_own_prop_array_branch_3_4" [.t_object_loc, .t_string, .t_descriptor, .t_bool, .t_descriptor, (.reply .t_int)] .t_ext_expr
  | spec_object_define_own_prop_array_branch_4_5_6 : Sign26 "spec_object_define_own_prop_array_branch_4_5" [.t_object_loc, .t_string, .t_descriptor, .t_bool, .t_descriptor, .t_int] .t_ext_expr
  | spec_object_define_own_prop_array_branch_4_5_a_7 : Sign26 "spec_object_define_own_prop_array_branch_4_5_a" [.t_object_loc, .t_string, (.reply .t_int), .t_descriptor, .t_bool, .t_descriptor, .t_int] .t_ext_expr
  | spec_object_define_own_prop_array_branch_4_5_b_8 : Sign26 "spec_object_define_own_prop_array_branch_4_5_b" [.t_object_loc, .t_string, .t_int, .t_out, .t_descriptor, .t_bool, .t_descriptor, .t_int] .t_ext_expr
  | spec_object_define_own_prop_reject_1 : Sign26 "spec_object_define_own_prop_reject" [.t_bool] .t_ext_expr
  | spec_object_define_own_prop_write_5 : Sign26 "spec_object_define_own_prop_write" [.t_object_loc, .t_string, .t_attributes, .t_descriptor, .t_bool] .t_ext_expr
  | spec_object_delete_3 : Sign26 "spec_object_delete" [.t_object_loc, .t_string, .t_bool] .t_ext_expr
  | spec_object_delete_1_4 : Sign26 "spec_object_delete_1" [.t_builtin_delete, .t_object_loc, .t_string, .t_bool] .t_ext_expr
  | spec_object_delete_2_4 : Sign26 "spec_object_delete_2" [.t_object_loc, .t_string, .t_bool, (.reply .t_full_descriptor)] .t_ext_expr
  | spec_object_get_2 : Sign26 "spec_object_get" [.t_object_loc, .t_string] .t_ext_expr
  | spec_object_get_1_4 : Sign26 "spec_object_get_1" [.t_builtin_get, .t_value, .t_object_loc, .t_string] .t_ext_expr
  | spec_object_get_2_2 : Sign26 "spec_object_get_2" [.t_value, (.reply .t_full_descriptor)] .t_ext_expr
  | spec_object_get_3_2 : Sign26 "spec_object_get_3" [.t_value, .t_value] .t_ext_expr
  | spec_object_get_own_prop_2 : Sign26 "spec_object_get_own_prop" [.t_object_loc, .t_string] (.request .t_full_descriptor)
  | spec_object_get_own_prop_1_3 : Sign26 "spec_object_get_own_prop_1" [.t_builtin_get_own_prop, .t_object_loc, .t_string] (.request .t_full_descriptor)
  | spec_object_get_own_prop_2_3 : Sign26 "spec_object_get_own_prop_2" [.t_object_loc, .t_string, (.opt .t_attributes)] (.request .t_full_descriptor)
  | spec_object_get_prop_2 : Sign26 "spec_object_get_prop" [.t_object_loc, .t_string] (.request .t_full_descriptor)
  | spec_object_get_prop_1_3 : Sign26 "spec_object_get_prop_1" [.t_builtin_get_prop, .t_object_loc, .t_string] (.request .t_full_descriptor)
  | spec_object_get_prop_2_3 : Sign26 "spec_object_get_prop_2" [.t_object_loc, .t_string, (.reply .t_full_descriptor)] (.request .t_full_descriptor)
  | spec_object_get_prop_3_3 : Sign26 "spec_object_get_prop_3" [.t_object_loc, .t_string, .t_value] (.request .t_full_descriptor)
  | spec_object_has_instance_2 : Sign26 "spec_object_has_instance" [.t_object_loc, .t_value] .t_ext_expr
  | spec_object_has_instance_1_3 : Sign26 "spec_object_has_instance_1" [.t_builtin_has_instance, .t_object_loc, .t_value] .t_ext_expr
  | spec_object_has_prop_2 : Sign26 "spec_object_has_prop" [.t_object_loc, .t_string] .t_ext_expr
  | spec_object_has_prop_1_3 : Sign26 "spec_object_has_prop_1" [.t_builtin_has_prop, .t_object_loc, .t_string] .t_ext_expr
  | spec_object_has_prop_2_1 : Sign26 "spec_object_has_prop_2" [(.reply .t_full_descriptor)] .t_ext_expr
  | spec_object_put_4 : Sign26 "spec_object_put" [.t_object_loc, .t_string, .t_value, .t_bool] .t_ext_expr
  | spec_object_put_1_6 : Sign26 "spec_object_put_1" [.t_builtin_put, .t_value, .t_object_loc, .t_string, .t_value, .t_bool] .t_ext_expr
  | spec_object_put_2_6 : Sign26 "spec_object_put_2" [.t_value, .t_object_loc, .t_string, .t_value, .t_bool, .t_out] .t_ext_expr
  | spec_object_put_3_6 : Sign26 "spec_object_put_3" [.t_value, .t_object_loc, .t_string, .t_value, .t_bool, (.reply .t_full_descriptor)] .t_ext_expr
  | spec_object_put_4_6 : Sign26 "spec_object_put_4" [.t_value, .t_object_loc, .t_string, .t_value, .t_bool, (.reply .t_full_descriptor)] .t_ext_expr
  | spec_object_put_5_1 : Sign26 "spec_object_put_5" [.t_out] .t_ext_expr
inductive Sign27 : String → List Ty → Ty → Prop where
  | spec_prim_new_object_1 : Sign27 "spec_prim_new_object" [.t_prim] .t_ext_expr
  | spec_prim_value_get_2 : Sign27 "spec_prim_value_get" [.t_value, .t_string] .t_ext_expr
  | spec_prim_value_get_1_3 : Sign27 "spec_prim_value_get_1" [.t_value, .t_string, .t_out] .t_ext_expr
  | spec_prim_value_put_4 : Sign27 "spec_prim_value_put" [.t_value, .t_string, .t_value, .t_bool] .t_ext_expr
  | spec_prim_value_put_1_5 : Sign27 "spec_prim_value_put_1" [.t_prim, .t_string, .t_value, .t_bool, .t_out] .t_ext_expr
  | spec_put_value_2 : Sign27 "spec_put_value" [.t_resvalue, .t_value] .t_ext_expr
  | spec_returns_1 : Sign27 "spec_returns" [.t_out] .t_ext_expr
  | spec_string_get_own_prop_1_3 : Sign27 "spec_string_get_own_prop_1" [.t_object_loc, .t_string, (.reply .t_full_descriptor)] (.request .t_full_descriptor)
  | spec_string_get_own_prop_2_3 : Sign27 "spec_string_get_own_prop_2" [.t_object_loc, .t_string, (.reply .t_int)] (.request .t_full_descriptor)
  | spec_string_get_own_prop_3_3 : Sign27 "spec_string_get_own_prop_3" [.t_object_loc, .t_string, .t_out] (.request .t_full_descriptor)
  | spec_string_get_own_prop_4_2 : Sign27 "spec_string_get_own_prop_4" [.t_string, .t_string] (.request .t_full_descriptor)
  | spec_string_get_own_prop_5_2 : Sign27 "spec_string_get_own_prop_5" [.t_string, (.reply .t_int)] (.request .t_full_descriptor)
  | spec_string_get_own_prop_6_3 : Sign27 "spec_string_get_own_prop_6" [.t_string, .t_int, .t_int] (.request .t_full_descriptor)
  | spec_to_boolean_0 : Sign27 "spec_to_boolean" [] .t_conv
  | spec_to_boolean_1 : Sign27 "spec_to_boolean" [.t_value] .t_ext_expr
  | spec_to_descriptor_1 : Sign27 "spec_to_descriptor" [.t_value] (.request .t_descriptor)
  | spec_to_descriptor_1a_2 : Sign27 "spec_to_descriptor_1a" [.t_object_loc, .t_descriptor] (.request .t_descriptor)
  | spec_to_descriptor_1b_3 : Sign27 "spec_to_descriptor_1b" [.t_out, .t_object_loc, .t_descriptor] (.request .t_descriptor)
  | spec_to_descriptor_1c_3 : Sign27 "spec_to_descriptor_1c" [.t_out, .t_object_loc, .t_descriptor] (.request .t_descriptor)
  | spec_to_descriptor_2a_2 : Sign27 "spec_to_descriptor_2a" [.t_object_loc, .t_descriptor] (.request .t_descriptor)
  | spec_to_descriptor_2b_3 : Sign27 "spec_to_descriptor_2b" [.t_out, .t_object_loc, .t_descriptor] (.request .t_descriptor)
  | spec_to_descriptor_2c_3 : Sign27 "spec_to_descriptor_2c" [.t_out, .t_object_loc, .t_descriptor] (.request .t_descriptor)
  | spec_to_descriptor_3a_2 : Sign27 "spec_to_descriptor_3a" [.t_object_loc, .t_descriptor] (.request .t_descriptor)
  | spec_to_descriptor_3b_3 : Sign27 "spec_to_descriptor_3b" [.t_out, .t_object_loc, .t_descriptor] (.request .t_descriptor)
  | spec_to_descriptor_3c_3 : Sign27 "spec_to_descriptor_3c" [.t_out, .t_object_loc, .t_descriptor] (.request .t_descriptor)
  | spec_to_descriptor_4a_2 : Sign27 "spec_to_descriptor_4a" [.t_object_loc, .t_descriptor] (.request .t_descriptor)
  | spec_to_descriptor_4b_3 : Sign27 "spec_to_descriptor_4b" [.t_out, .t_object_loc, .t_descriptor] (.request .t_descriptor)
  | spec_to_descriptor_4c_3 : Sign27 "spec_to_descriptor_4c" [.t_out, .t_object_loc, .t_descriptor] (.request .t_descriptor)
  | spec_to_descriptor_5a_2 : Sign27 "spec_to_descriptor_5a" [.t_object_loc, .t_descriptor] (.request .t_descriptor)
  | spec_to_descriptor_5b_3 : Sign27 "spec_to_descriptor_5b" [.t_out, .t_object_loc, .t_descriptor] (.request .t_descriptor)
  | spec_to_descriptor_5c_3 : Sign27 "spec_to_descriptor_5c" [.t_out, .t_object_loc, .t_descriptor] (.request .t_descriptor)
  | spec_to_descriptor_6a_2 : Sign27 "spec_to_descriptor_6a" [.t_object_loc, .t_descriptor] (.request .t_descriptor)
inductive Sign28 : String → List Ty → Ty → Prop where
  | spec_to_descriptor_6b_3 : Sign28 "spec_to_descriptor_6b" [.t_out, .t_object_loc, .t_descriptor] (.request .t_descriptor)
  | spec_to_descriptor_6c_3 : Sign28 "spec_to_descriptor_6c" [.t_out, .t_object_loc, .t_descriptor] (.request .t_descriptor)
  | spec_to_descriptor_7_2 : Sign28 "spec_to_descriptor_7" [.t_object_loc, .t_descriptor] (.request .t_descriptor)
  | spec_to_int32_0 : Sign28 "spec_to_int32" [] .t_specfn
  | spec_to_int32_1 : Sign28 "spec_to_int32" [.t_value] (.request .t_int)
  | spec_to_int32_1_1 : Sign28 "spec_to_int32_1" [.t_out] (.request .t_int)
  | spec_to_integer_1 : Sign28 "spec_to_integer" [.t_value] .t_ext_expr
  | spec_to_integer_1_1 : Sign28 "spec_to_integer_1" [.t_out] .t_ext_expr
  | spec_to_number_0 : Sign28 "spec_to_number" [] .t_conv
  | spec_to_number_1 : Sign28 "spec_to_number" [.t_value] .t_ext_expr
  | spec_to_number_1_1 : Sign28 "spec_to_number_1" [.t_out] .t_ext_expr
  | spec_to_object_0 : Sign28 "spec_to_object" [] .t_conv
  | spec_to_object_1 : Sign28 "spec_to_object" [.t_value] .t_ext_expr
  | spec_to_primitive_2 : Sign28 "spec_to_primitive" [.t_value, (.opt .t_preftype)] .t_ext_expr
  | spec_to_primitive_auto_0 : Sign28 "spec_to_primitive_auto" [] .t_conv
  | spec_to_string_1 : Sign28 "spec_to_string" [.t_value] .t_ext_expr
  | spec_to_string_1_1 : Sign28 "spec_to_string_1" [.t_out] .t_ext_expr
  | spec_to_uint32_0 : Sign28 "spec_to_uint32" [] .t_specfn
  | spec_to_uint32_1 : Sign28 "spec_to_uint32" [.t_value] (.request .t_int)
  | spec_to_uint32_1_1 : Sign28 "spec_to_uint32_1" [.t_out] (.request .t_int)
  | stat_block_1 : Sign28 "stat_block" [(.seq .t_stat)] .t_stat
  | stat_block_1_2 : Sign28 "stat_block_1" [.t_out, .t_stat] .t_ext_stat
  | stat_block_2_2 : Sign28 "stat_block_2" [.t_resvalue, .t_out] .t_ext_stat
  | stat_break_1 : Sign28 "stat_break" [.t_label] .t_stat
  | stat_continue_1 : Sign28 "stat_continue" [.t_label] .t_stat
  | stat_debugger_0 : Sign28 "stat_debugger" [] .t_stat
  | stat_do_while_3 : Sign28 "stat_do_while" [(.seq .t_label), .t_stat, .t_expr] .t_stat
  | stat_do_while_1_4 : Sign28 "stat_do_while_1" [(.seq .t_label), .t_stat, .t_expr, .t_resvalue] .t_ext_stat
  | stat_do_while_2_5 : Sign28 "stat_do_while_2" [(.seq .t_label), .t_stat, .t_expr, .t_resvalue, .t_out] .t_ext_stat
  | stat_do_while_3_5 : Sign28 "stat_do_while_3" [(.seq .t_label), .t_stat, .t_expr, .t_resvalue, .t_res] .t_ext_stat
  | stat_do_while_4_5 : Sign28 "stat_do_while_4" [(.seq .t_label), .t_stat, .t_expr, .t_resvalue, .t_res] .t_ext_stat
  | stat_do_while_5_5 : Sign28 "stat_do_while_5" [(.seq .t_label), .t_stat, .t_expr, .t_resvalue, .t_res] .t_ext_stat
inductive Sign29 : String → List Ty → Ty → Prop where
  | stat_do_while_6_4 : Sign29 "stat_do_while_6" [(.seq .t_label), .t_stat, .t_expr, .t_resvalue] .t_ext_stat
  | stat_do_while_7_5 : Sign29 "stat_do_while_7" [(.seq .t_label), .t_stat, .t_expr, .t_resvalue, (.reply .t_value)] .t_ext_stat
  | stat_expr_1 : Sign29 "stat_expr" [.t_expr] .t_stat
  | stat_expr_1_1 : Sign29 "stat_expr_1" [(.reply .t_value)] .t_ext_stat
  | stat_for_5 : Sign29 "stat_for" [(.seq .t_label), (.opt .t_expr), (.opt .t_expr), (.opt .t_expr), .t_stat] .t_stat
  | stat_for_1_5 : Sign29 "stat_for_1" [(.seq .t_label), (.reply .t_value), (.opt .t_expr), (.opt .t_expr), .t_stat] .t_ext_stat
  | stat_for_2_5 : Sign29 "stat_for_2" [(.seq .t_label), .t_resvalue, (.opt .t_expr), (.opt .t_expr), .t_stat] .t_ext_stat
  | stat_for_3_6 : Sign29 "stat_for_3" [(.seq .t_label), .t_resvalue, .t_expr, (.reply .t_value), (.opt .t_expr), .t_stat] .t_ext_stat
  | stat_for_4_5 : Sign29 "stat_for_4" [(.seq .t_label), .t_resvalue, (.opt .t_expr), (.opt .t_expr), .t_stat] .t_ext_stat
  | stat_for_5_6 : Sign29 "stat_for_5" [(.seq .t_label), .t_resvalue, (.opt .t_expr), .t_out, (.opt .t_expr), .t_stat] .t_ext_stat
  | stat_for_6_6 : Sign29 "stat_for_6" [(.seq .t_label), .t_resvalue, (.opt .t_expr), (.opt .t_expr), .t_stat, .t_res] .t_ext_stat
  | stat_for_7_6 : Sign29 "stat_for_7" [(.seq .t_label), .t_resvalue, (.opt .t_expr), (.opt .t_expr), .t_stat, .t_res] .t_ext_stat
  | stat_for_8_5 : Sign29 "stat_for_8" [(.seq .t_label), .t_resvalue, (.opt .t_expr), (.opt .t_expr), .t_stat] .t_ext_stat
  | stat_for_9_6 : Sign29 "stat_for_9" [(.seq .t_label), .t_resvalue, (.opt .t_expr), .t_expr, (.reply .t_value), .t_stat] .t_ext_stat
  | stat_for_var_5 : Sign29 "stat_for_var" [(.seq .t_label), (.seq (.pair .t_string (.opt .t_expr))), (.opt .t_expr), (.opt .t_expr), .t_stat] .t_stat
  | stat_for_var_1_5 : Sign29 "stat_for_var_1" [.t_out, (.seq .t_label), (.opt .t_expr), (.opt .t_expr), .t_stat] .t_ext_stat
  | stat_if_3 : Sign29 "stat_if" [.t_expr, .t_stat, (.opt .t_stat)] .t_stat
  | stat_if_1_3 : Sign29 "stat_if_1" [(.reply .t_value), .t_stat, (.opt .t_stat)] .t_ext_stat
  | stat_label_2 : Sign29 "stat_label" [.t_string, .t_stat] .t_stat
  | stat_label_1_2 : Sign29 "stat_label_1" [.t_label, .t_out] .t_ext_stat
  | stat_return_1 : Sign29 "stat_return" [(.opt .t_expr)] .t_stat
  | stat_return_1_1 : Sign29 "stat_return_1" [(.reply .t_value)] .t_ext_stat
  | stat_switch_3 : Sign29 "stat_switch" [(.seq .t_label), .t_expr, .t_switchbody] .t_stat
  | stat_switch_1_3 : Sign29 "stat_switch_1" [(.reply .t_value), (.seq .t_label), .t_switchbody] .t_ext_stat
  | stat_switch_2_2 : Sign29 "stat_switch_2" [.t_out, (.seq .t_label)] .t_ext_stat
  | stat_switch_default_5_4 : Sign29 "stat_switch_default_5" [.t_value, .t_resvalue, (.seq .t_stat), (.seq .t_switchclause)] .t_ext_stat
  | stat_switch_default_6_2 : Sign29 "stat_switch_default_6" [.t_out, (.seq .t_switchclause)] .t_ext_stat
  | stat_switch_default_7_2 : Sign29 "stat_switch_default_7" [.t_resvalue, (.seq .t_switchclause)] .t_ext_stat
  | stat_switch_default_8_3 : Sign29 "stat_switch_default_8" [.t_resvalue, .t_out, (.seq .t_switchclause)] .t_ext_stat
  | stat_switch_default_A_1_6 : Sign29 "stat_switch_default_A_1" [.t_bool, .t_value, .t_resvalue, (.seq .t_switchclause), (.seq .t_stat), (.seq .t_switchclause)] .t_ext_stat
  | stat_switch_default_A_2_7 : Sign29 "stat_switch_default_A_2" [(.reply .t_value), .t_value, .t_resvalue, (.seq .t_stat), (.seq .t_switchclause), (.seq .t_stat), (.seq .t_switchclause)] .t_ext_stat
  | stat_switch_default_A_3_7 : Sign29 "stat_switch_default_A_3" [.t_bool, .t_value, .t_resvalue, (.seq .t_stat), (.seq .t_switchclause), (.seq .t_stat), (.seq .t_switchclause)] .t_ext_stat
inductive Sign30 : String → List Ty → Ty → Prop where
  | stat_switch_default_A_4_6 : Sign30 "stat_switch_default_A_4" [.t_resvalue, .t_value, (.seq .t_stat), (.seq .t_switchclause), (.seq .t_stat), (.seq .t_switchclause)] .t_ext_stat
  | stat_switch_default_A_5_6 : Sign30 "stat_switch_default_A_5" [.t_resvalue, .t_out, .t_value, (.seq .t_switchclause), (.seq .t_stat), (.seq .t_switchclause)] .t_ext_stat
  | stat_switch_default_B_1_4 : Sign30 "stat_switch_default_B_1" [.t_value, .t_resvalue, (.seq .t_stat), (.seq .t_switchclause)] .t_ext_stat
  | stat_switch_default_B_2_6 : Sign30 "stat_switch_default_B_2" [(.reply .t_value), .t_value, .t_resvalue, (.seq .t_stat), (.seq .t_stat), (.seq .t_switchclause)] .t_ext_stat
  | stat_switch_default_B_3_6 : Sign30 "stat_switch_default_B_3" [.t_bool, .t_value, .t_resvalue, (.seq .t_stat), (.seq .t_stat), (.seq .t_switchclause)] .t_ext_stat
  | stat_switch_default_B_4_3 : Sign30 "stat_switch_default_B_4" [.t_out, (.seq .t_stat), (.seq .t_switchclause)] .t_ext_stat
  | stat_switch_nodefault_1_3 : Sign30 "stat_switch_nodefault_1" [.t_value, .t_resvalue, (.seq .t_switchclause)] .t_ext_stat
  | stat_switch_nodefault_2_5 : Sign30 "stat_switch_nodefault_2" [(.reply .t_value), .t_value, .t_resvalue, (.seq .t_stat), (.seq .t_switchclause)] .t_ext_stat
  | stat_switch_nodefault_3_5 : Sign30 "stat_switch_nodefault_3" [.t_bool, .t_value, .t_resvalue, (.seq .t_stat), (.seq .t_switchclause)] .t_ext_stat
  | stat_switch_nodefault_4_2 : Sign30 "stat_switch_nodefault_4" [.t_out, (.seq .t_switchclause)] .t_ext_stat
  | stat_switch_nodefault_5_2 : Sign30 "stat_switch_nodefault_5" [.t_resvalue, (.seq .t_switchclause)] .t_ext_stat
  | stat_switch_nodefault_6_3 : Sign30 "stat_switch_nodefault_6" [.t_resvalue, .t_out, (.seq .t_switchclause)] .t_ext_stat
  | stat_throw_1 : Sign30 "stat_throw" [.t_expr] .t_stat
  | stat_throw_1_1 : Sign30 "stat_throw_1" [(.reply .t_value)] .t_ext_stat
  | stat_try_3 : Sign30 "stat_try" [.t_stat, (.opt (.pair .t_string .t_stat)), (.opt .t_stat)] .t_stat
  | stat_try_1_3 : Sign30 "stat_try_1" [.t_out, (.opt (.pair .t_string .t_stat)), (.opt .t_stat)] .t_ext_stat
  | stat_try_2_4 : Sign30 "stat_try_2" [.t_out, (.seq .t_env_loc), .t_stat, (.opt .t_stat)] .t_ext_stat
  | stat_try_3_2 : Sign30 "stat_try_3" [.t_out, (.opt .t_stat)] .t_ext_stat
  | stat_try_4_2 : Sign30 "stat_try_4" [.t_res, (.opt .t_stat)] .t_ext_stat
  | stat_try_5_2 : Sign30 "stat_try_5" [.t_res, .t_out] .t_ext_stat
  | stat_var_decl_1 : Sign30 "stat_var_decl" [(.seq (.pair .t_string (.opt .t_expr)))] .t_stat
  | stat_var_decl_1_2 : Sign30 "stat_var_decl_1" [.t_out, (.seq (.pair .t_string (.opt .t_expr)))] .t_ext_stat
  | stat_var_decl_item_1 : Sign30 "stat_var_decl_item" [(.pair .t_string (.opt .t_expr))] .t_ext_stat
  | stat_var_decl_item_1_3 : Sign30 "stat_var_decl_item_1" [.t_string, (.reply .t_ref), .t_expr] .t_ext_stat
  | stat_var_decl_item_2_3 : Sign30 "stat_var_decl_item_2" [.t_string, .t_ref, (.reply .t_value)] .t_ext_stat
  | stat_var_decl_item_3_2 : Sign30 "stat_var_decl_item_3" [.t_string, .t_out] .t_ext_stat
  | stat_while_3 : Sign30 "stat_while" [(.seq .t_label), .t_expr, .t_stat] .t_stat
  | stat_while_1_4 : Sign30 "stat_while_1" [(.seq .t_label), .t_expr, .t_stat, .t_resvalue] .t_ext_stat
  | stat_while_2_5 : Sign30 "stat_while_2" [(.seq .t_label), .t_expr, .t_stat, .t_resvalue, (.reply .t_value)] .t_ext_stat
  | stat_while_3_5 : Sign30 "stat_while_3" [(.seq .t_label), .t_expr, .t_stat, .t_resvalue, .t_out] .t_ext_stat
  | stat_while_4_5 : Sign30 "stat_while_4" [(.seq .t_label), .t_expr, .t_stat, .t_resvalue, .t_res] .t_ext_stat
  | stat_while_5_5 : Sign30 "stat_while_5" [(.seq .t_label), .t_expr, .t_stat, .t_resvalue, .t_res] .t_ext_stat
inductive Sign31 : String → List Ty → Ty → Prop where
  | stat_while_6_5 : Sign31 "stat_while_6" [(.seq .t_label), .t_expr, .t_stat, .t_resvalue, .t_res] .t_ext_stat
  | stat_with_2 : Sign31 "stat_with" [.t_expr, .t_stat] .t_stat
  | stat_with_1_2 : Sign31 "stat_with_1" [.t_stat, (.reply .t_value)] .t_ext_stat
  | switchbody_nodefault_1 : Sign31 "switchbody_nodefault" [(.seq .t_switchclause)] .t_switchbody
  | switchbody_withdefault_3 : Sign31 "switchbody_withdefault" [(.seq .t_switchclause), (.seq .t_stat), (.seq .t_switchclause)] .t_switchbody
  | switchclause_intro_2 : Sign31 "switchclause_intro" [.t_expr, (.seq .t_stat)] .t_switchclause
  | type_bool_0 : Sign31 "type_bool" [] .t_type
  | type_null_0 : Sign31 "type_null" [] .t_type
  | type_number_0 : Sign31 "type_number" [] .t_type
  | type_object_0 : Sign31 "type_object" [] .t_type
  | type_string_0 : Sign31 "type_string" [] .t_type
  | type_undef_0 : Sign31 "type_undef" [] .t_type
  | unary_op_add_0 : Sign31 "unary_op_add" [] .t_unary_op
  | unary_op_bitwise_not_0 : Sign31 "unary_op_bitwise_not" [] .t_unary_op
  | unary_op_delete_0 : Sign31 "unary_op_delete" [] .t_unary_op
  | unary_op_neg_0 : Sign31 "unary_op_neg" [] .t_unary_op
  | unary_op_not_0 : Sign31 "unary_op_not" [] .t_unary_op
  | unary_op_typeof_0 : Sign31 "unary_op_typeof" [] .t_unary_op
  | unary_op_void_0 : Sign31 "unary_op_void" [] .t_unary_op
  | value_object_1 : Sign31 "value_object" [.t_object_loc] .t_value
  | value_prim_1 : Sign31 "value_prim" [.t_prim] .t_value
  | apply_2 : Sign31 "apply" [.t_unary, .t_number] .t_number
  | apply_3 : Sign31 "apply" [.t_math, .t_number, .t_number] .t_number
  | alt0 : Sign31 "apply" [.t_conv, .t_value] .t_ext_expr
  | alt1 : Sign31 "apply" [.t_specfn, .t_value] (.request .t_int)
  | alt2 : Sign31 "apply" [.t_bits, .t_int, .t_int] .t_int
  | alt3 : Sign31 "++" [.t_string, .t_string] .t_string
inductive Signature : String → List Ty → Ty → Prop where
  | group0 : Sign0 k ts t → Signature k ts t
  | group1 : Sign1 k ts t → Signature k ts t
  | group2 : Sign2 k ts t → Signature k ts t
  | group3 : Sign3 k ts t → Signature k ts t
  | group4 : Sign4 k ts t → Signature k ts t
  | group5 : Sign5 k ts t → Signature k ts t
  | group6 : Sign6 k ts t → Signature k ts t
  | group7 : Sign7 k ts t → Signature k ts t
  | group8 : Sign8 k ts t → Signature k ts t
  | group9 : Sign9 k ts t → Signature k ts t
  | group10 : Sign10 k ts t → Signature k ts t
  | group11 : Sign11 k ts t → Signature k ts t
  | group12 : Sign12 k ts t → Signature k ts t
  | group13 : Sign13 k ts t → Signature k ts t
  | group14 : Sign14 k ts t → Signature k ts t
  | group15 : Sign15 k ts t → Signature k ts t
  | group16 : Sign16 k ts t → Signature k ts t
  | group17 : Sign17 k ts t → Signature k ts t
  | group18 : Sign18 k ts t → Signature k ts t
  | group19 : Sign19 k ts t → Signature k ts t
  | group20 : Sign20 k ts t → Signature k ts t
  | group21 : Sign21 k ts t → Signature k ts t
  | group22 : Sign22 k ts t → Signature k ts t
  | group23 : Sign23 k ts t → Signature k ts t
  | group24 : Sign24 k ts t → Signature k ts t
  | group25 : Sign25 k ts t → Signature k ts t
  | group26 : Sign26 k ts t → Signature k ts t
  | group27 : Sign27 k ts t → Signature k ts t
  | group28 : Sign28 k ts t → Signature k ts t
  | group29 : Sign29 k ts t → Signature k ts t
  | group30 : Sign30 k ts t → Signature k ts t
  | group31 : Sign31 k ts t → Signature k ts t
mutual
  inductive Has : Ty → T → Prop where
    | apply {ts t k xs} : Signature k ts t → Args ts xs → Has t (op {} k xs)
    | abnormal (r : Ty) : Has .t_out o → Has (.reply r) (.node "specret_out" [o])
    | emptyEnv : Has .t_decl_env_record nilV
    | first : Has (.pair a b) (.node "," [x,y]) → Has a x
    | second : Has (.pair a b) (.node "," [x,y]) → Has b y
    | unbox : Has (.opt a) (.node "Some" [x]) → Has a x
    | member : Has (.seq a) (.node "list" xs) → x ∈ xs → Has a x
    | readObj : Has .t_state s → Has .t_object_loc l → (getObj s l).ok = true → Has .t_object (getObj s l)
    | readEnv : Has .t_state s → Has .t_env_loc l → getKey (s.atN 1) l ≠ absent → Has .t_env_record (getKey (s.atN 1) l)
    | declPart : Has .t_env_record (.node "env_record_decl" [d]) → Has .t_decl_env_record d
    | objPart : Has .t_env_record (.node "env_record_object" [l,b]) → Has .t_object_loc l
    | objectUpdate : Has .t_object (.node "object" [.obj o,c,m]) → Has .t_string (units k) →
        Has .t_attributes (.attr d) → Has .t_object (.node "object" [.obj (o.put (.string k) d),c,m])
    | objectRemove : Has .t_object (.node "object" [.obj o,c,m]) → Has .t_string (units k) →
        Has .t_object (.node "object" [.obj (o.erase (.string k)),c,m])
    | own : Has .t_object (.node "object" [.obj o,c,m]) → o.own (.string k) = some d → Has .t_attributes (.attr d)
    | statForIn : Has (.seq .t_label) l → Has .t_expr a → Has .t_expr b → Has .t_stat t →
        Has .t_stat (.node "stat_for_in" [l,a,b,t])
    | statForInVar : Has (.seq .t_label) l → Has .t_string a → Has (.opt .t_expr) b → Has .t_expr e → Has .t_stat t →
        Has .t_stat (.node "stat_for_in_var" [l,a,b,e,t])
    | nondeletable : Has .t_mutability (atom "mutability_nondeletable")
    | name : Has .t_string x → Has .t_propname (.node "propname_identifier" [x])
    | stringName : Has .t_string x → Has .t_propname (.node "propname_string" [x])
    | numberName : Has .t_number x → Has .t_propname (.node "propname_number" [x])
    | returnType : Has .t_restype (atom "restype_return")
    | diverge : Has .t_out (atom "out_div")
    | native (s : String) : s ∈ ["uri","eval"] → Has .t_native_error (atom ("native_error_" ++ s))
    | allocated (i : Nat) : i < preNames.length → Has .t_prealloc (loc i)
    | integer (i : Int) : Has .t_int (.z i)
    | number (n : Values.Number) : Has .t_number (num n)
    | utf16 (u : List Nat) : (∀ n ∈ u, n < 65536) → Has .t_string (units u)
    | objectId (i : Nat) : Has .t_object_loc (loc i)
    | envId (i : Nat) : Has .t_env_loc (.z i)
    | fields (d : Objects.Properties.Fields) : Has .t_descriptor (.fields d)
    | data (v : Objects.Value) (w e c : Bool) : Has .t_attributes_data (.attr (.data v w e c))
    | accessor (g s : Option Nat) (e c : Bool) : Has .t_attributes_accessor (.attr (.accessor g s e c))
    | basicExpr : Has .t_expr x → Has .t_ext_expr x
    | basicStat : Has .t_stat x → Has .t_ext_stat x
    | basicProg : Has .t_prog x → Has .t_ext_prog x
    | builtin : Has .t_prealloc x → Has .t_object_loc x
    | astBool (b : Bool) : Has .t_literal (.node "literal_bool" [flag b])
    | astNumber : Has .t_number x → Has .t_literal (.node "literal_number" [x])
    | astNull : Has .t_literal (atom "literal_null")
    | nullary : Has .t_label (atom "label_empty")
    | decl : Has .t_string n → Has (.seq .t_string) ps → Has .t_funcbody b → Has .t_funcdecl (.node "funcdecl_intro" [n,ps,b])
    | unop (s : String) : s ∈ prepost → Has .t_unary_op (atom s)
    | binop (s : String) : s ∈ maths ++ bitFns ++ shifts ++ ["lt","gt","le","ge","and","or"] → Has .t_binary_op (atom ("binary_op_" ++ s))
    | unary (b : Bool) : Has .t_unary (atom (if b then "add_one" else "sub_one"))
    | math (s : String) : s ∈ maths → Has .t_math (atom s)
    | bits (s : String) : s ∈ bitFns ++ shifts → Has .t_bits (atom s)
  inductive Args : List Ty → List T → Prop where
    | nil : Args [] []
    | cons : Has t x → Args ts xs → Args (t :: ts) (x :: xs)
end
abbrev E (t : Ty) := {x : T // Has t x}

end JsProof.JSCert.Typed

