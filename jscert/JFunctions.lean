import JTypes
namespace JsProof.JSCert.Typed
open Concrete
set_option maxHeartbeats 0
set_option maxRecDepth 6000
namespace F
def sym36 (x0 : E .t_int) : E .t_int :=
  ⟨op {} "%Z" [x0.val], .apply (.group0 .sym36) (.cons x0.property .nil)⟩
def abs_1 (x0 : E .t_int) : E .t_int :=
  ⟨op {} "abs" [x0.val], .apply (.group0 .abs_1) (.cons x0.property .nil)⟩
def JsNumber_modulo_32_1 (x0 : E .t_int) : E .t_int :=
  ⟨op {} "JsNumber.modulo_32" [x0.val], .apply (.group0 .JsNumber_modulo_32_1) (.cons x0.property .nil)⟩
def JsNumber_int32_bitwise_not_1 (x0 : E .t_int) : E .t_int :=
  ⟨op {} "JsNumber.int32_bitwise_not" [x0.val], .apply (.group0 .JsNumber_int32_bitwise_not_1) (.cons x0.property .nil)⟩
def sym37 (x0 : E .t_string) : E .t_string :=
  ⟨op {} "%string" [x0.val], .apply (.group0 .sym37) (.cons x0.property .nil)⟩
def sym38 {a : Ty} (x0 : E (.seq a)) (x1 : E a) : E (.seq a) :=
  ⟨op {} "&" [x0.val, x1.val], .apply (.group0 .sym38) (.cons x0.property (.cons x1.property .nil))⟩
def sym39 (x0 : E .t_bool) (x1 : E .t_bool) : E .t_bool :=
  ⟨op {} "&&" [x0.val, x1.val], .apply (.group0 .sym39) (.cons x0.property (.cons x1.property .nil))⟩
def sym1019 (x0 : E .t_bool) (x1 : E .t_bool) : E .t_bool :=
  ⟨op {} "||" [x0.val, x1.val], .apply (.group0 .sym1019) (.cons x0.property (.cons x1.property .nil))⟩
def sym40 (x0 : E .t_int) (x1 : E .t_int) : E .t_int :=
  ⟨op {} "+" [x0.val, x1.val], .apply (.group0 .sym40) (.cons x0.property (.cons x1.property .nil))⟩
def sym43 (x0 : E .t_int) (x1 : E .t_int) : E .t_int :=
  ⟨op {} "-" [x0.val, x1.val], .apply (.group0 .sym43) (.cons x0.property (.cons x1.property .nil))⟩
def sym41 {a : Ty} (x0 : E (.seq a)) (x1 : E (.seq a)) : E (.seq a) :=
  ⟨op {} "++" [x0.val, x1.val], .apply (.group0 .sym41) (.cons x0.property (.cons x1.property .nil))⟩
def LibList_append_2 {a : Ty} (x0 : E (.seq a)) (x1 : E (.seq a)) : E (.seq a) :=
  ⟨op {} "LibList.append" [x0.val, x1.val], .apply (.group0 .LibList_append_2) (.cons x0.property (.cons x1.property .nil))⟩
def sym42 {a b : Ty} (x0 : E a) (x1 : E b) : E (.pair a b) :=
  ⟨op {} "," [x0.val, x1.val], .apply (.group0 .sym42) (.cons x0.property (.cons x1.property .nil))⟩
def sym44 : E .t_int :=
  ⟨op {} "0" [], .apply (.group0 .sym44) .nil⟩
def sym45 : E .t_int :=
  ⟨op {} "1" [], .apply (.group0 .sym45) .nil⟩
def sym46 : E .t_int :=
  ⟨op {} "4294967295" [], .apply (.group0 .sym46) .nil⟩
def sym48 (x0 : E .t_int) (x1 : E .t_int) : E .t_bool :=
  ⟨op {} "<" [x0.val, x1.val], .apply (.group0 .sym48) (.cons x0.property (.cons x1.property .nil))⟩
def sym49 (x0 : E .t_int) (x1 : E .t_int) : E .t_bool :=
  ⟨op {} "<=" [x0.val, x1.val], .apply (.group0 .sym49) (.cons x0.property (.cons x1.property .nil))⟩
def sym50 (x0 : E .t_int) (x1 : E .t_int) : E .t_bool :=
  ⟨op {} ">" [x0.val, x1.val], .apply (.group0 .sym50) (.cons x0.property (.cons x1.property .nil))⟩
def sym51 (x0 : E .t_int) (x1 : E .t_int) : E .t_bool :=
  ⟨op {} ">=" [x0.val, x1.val], .apply (.group0 .sym51) (.cons x0.property (.cons x1.property .nil))⟩
def Forall_2 {a : Ty} (x0 : E (.predicate a)) (x1 : E (.seq a)) : E .t_bool :=
  ⟨op {} "Forall" [x0.val, x1.val], .apply (.group0 .Forall_2) (.cons x0.property (.cons x1.property .nil))⟩
def JsNumber_add_0 : E .t_math :=
  ⟨op {} "JsNumber.add" [], .apply (.group0 .JsNumber_add_0) .nil⟩
def JsNumber_infinity_0 : E .t_number :=
  ⟨op {} "JsNumber.infinity" [], .apply (.group0 .JsNumber_infinity_0) .nil⟩
def JsNumber_nan_0 : E .t_number :=
  ⟨op {} "JsNumber.nan" [], .apply (.group0 .JsNumber_nan_0) .nil⟩
def JsNumber_neg_infinity_0 : E .t_number :=
  ⟨op {} "JsNumber.neg_infinity" [], .apply (.group0 .JsNumber_neg_infinity_0) .nil⟩
def JsNumber_zero_0 : E .t_number :=
  ⟨op {} "JsNumber.zero" [], .apply (.group0 .JsNumber_zero_0) .nil⟩
def JsNumber_neg_1 (x0 : E .t_number) : E .t_number :=
  ⟨op {} "JsNumber.neg" [x0.val], .apply (.group0 .JsNumber_neg_1) (.cons x0.property .nil)⟩
def convert_number_to_integer_1 (x0 : E .t_number) : E .t_number :=
  ⟨op {} "convert_number_to_integer" [x0.val], .apply (.group0 .convert_number_to_integer_1) (.cons x0.property .nil)⟩
def JsNumber_of_int_1 (x0 : E .t_int) : E .t_number :=
  ⟨op {} "JsNumber.of_int" [x0.val], .apply (.group0 .JsNumber_of_int_1) (.cons x0.property .nil)⟩
def JsNumber_to_int32_1 (x0 : E .t_number) : E .t_int :=
  ⟨op {} "JsNumber.to_int32" [x0.val], .apply (.group0 .JsNumber_to_int32_1) (.cons x0.property .nil)⟩
def JsNumber_to_uint32_1 (x0 : E .t_number) : E .t_int :=
  ⟨op {} "JsNumber.to_uint32" [x0.val], .apply (.group0 .JsNumber_to_uint32_1) (.cons x0.property .nil)⟩
def JsNumber_to_string_1 (x0 : E .t_number) : E .t_string :=
  ⟨op {} "JsNumber.to_string" [x0.val], .apply (.group0 .JsNumber_to_string_1) (.cons x0.property .nil)⟩
def Mem_2 {a : Ty} (x0 : E a) (x1 : E (.seq a)) : E .t_bool :=
  ⟨op {} "Mem" [x0.val, x1.val], .apply (.group1 .Mem_2) (.cons x0.property (.cons x1.property .nil))⟩
def None_0 {a : Ty} : E (.opt a) :=
  ⟨op {} "None" [], .apply (.group1 .None_0) .nil⟩
def Some_1 {a : Ty} (x0 : E a) : E (.opt a) :=
  ⟨op {} "Some" [x0.val], .apply (.group1 .Some_1) (.cons x0.property .nil)⟩
def String_append_2 (x0 : E .t_string) (x1 : E .t_string) : E .t_string :=
  ⟨op {} "String.append" [x0.val, x1.val], .apply (.group1 .String_append_2) (.cons x0.property (.cons x1.property .nil))⟩
def string_concat_2 (x0 : E .t_string) (x1 : E .t_string) : E .t_string :=
  ⟨op {} "string_concat" [x0.val, x1.val], .apply (.group1 .string_concat_2) (.cons x0.property (.cons x1.property .nil))⟩
def String_length_1 (x0 : E .t_string) : E .t_int :=
  ⟨op {} "String.length" [x0.val], .apply (.group1 .String_length_1) (.cons x0.property .nil)⟩
def ZNth_3 {a : Ty} (x0 : E .t_int) (x1 : E (.seq a)) (x2 : E a) : E .t_bool :=
  ⟨op {} "ZNth" [x0.val, x1.val, x2.val], .apply (.group1 .ZNth_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def abort_1 (x0 : E .t_out) : E .t_bool :=
  ⟨op {} "abort" [x0.val], .apply (.group1 .abort_1) (.cons x0.property .nil)⟩
def abrupt_res_1 (x0 : E .t_res) : E .t_bool :=
  ⟨op {} "abrupt_res" [x0.val], .apply (.group1 .abrupt_res_1) (.cons x0.property .nil)⟩
def add_infos_prog_2 (x0 : E .t_bool) (x1 : E .t_prog) : E .t_prog :=
  ⟨op {} "add_infos_prog" [x0.val, x1.val], .apply (.group1 .add_infos_prog_2) (.cons x0.property (.cons x1.property .nil))⟩
def arguments_first_and_rest_2 (x0 : E (.seq .t_value)) (x1 : E (.pair .t_value (.seq .t_value))) : E .t_bool :=
  ⟨op {} "arguments_first_and_rest" [x0.val, x1.val], .apply (.group1 .arguments_first_and_rest_2) (.cons x0.property (.cons x1.property .nil))⟩
def arguments_from_2 (x0 : E (.seq .t_value)) (x1 : E (.seq .t_value)) : E .t_bool :=
  ⟨op {} "arguments_from" [x0.val, x1.val], .apply (.group1 .arguments_from_2) (.cons x0.property (.cons x1.property .nil))⟩
def attributes_accessor_get_1 (x0 : E .t_attributes_accessor) : E .t_value :=
  ⟨op {} "attributes_accessor_get" [x0.val], .apply (.group1 .attributes_accessor_get_1) (.cons x0.property .nil)⟩
def attributes_accessor_set_1 (x0 : E .t_attributes_accessor) : E .t_value :=
  ⟨op {} "attributes_accessor_set" [x0.val], .apply (.group1 .attributes_accessor_set_1) (.cons x0.property .nil)⟩
def attributes_accessor_intro_4 (x0 : E .t_value) (x1 : E .t_value) (x2 : E .t_bool) (x3 : E .t_bool) : E .t_attributes_accessor :=
  ⟨op {} "attributes_accessor_intro" [x0.val, x1.val, x2.val, x3.val], .apply (.group1 .attributes_accessor_intro_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def attributes_accessor_of_attributes_data_1 (x0 : E .t_attributes_data) : E .t_attributes_accessor :=
  ⟨op {} "attributes_accessor_of_attributes_data" [x0.val], .apply (.group1 .attributes_accessor_of_attributes_data_1) (.cons x0.property .nil)⟩
def attributes_accessor_of_descriptor_1 (x0 : E .t_descriptor) : E .t_attributes_accessor :=
  ⟨op {} "attributes_accessor_of_descriptor" [x0.val], .apply (.group1 .attributes_accessor_of_descriptor_1) (.cons x0.property .nil)⟩
def attributes_change_accessor_on_non_configurable_2 (x0 : E .t_attributes_accessor) (x1 : E .t_descriptor) : E .t_bool :=
  ⟨op {} "attributes_change_accessor_on_non_configurable" [x0.val, x1.val], .apply (.group1 .attributes_change_accessor_on_non_configurable_2) (.cons x0.property (.cons x1.property .nil))⟩
def attributes_change_data_on_non_configurable_2 (x0 : E .t_attributes_data) (x1 : E .t_descriptor) : E .t_bool :=
  ⟨op {} "attributes_change_data_on_non_configurable" [x0.val, x1.val], .apply (.group1 .attributes_change_data_on_non_configurable_2) (.cons x0.property (.cons x1.property .nil))⟩
def attributes_change_enumerable_on_non_configurable_2 (x0 : E .t_attributes) (x1 : E .t_descriptor) : E .t_bool :=
  ⟨op {} "attributes_change_enumerable_on_non_configurable" [x0.val, x1.val], .apply (.group1 .attributes_change_enumerable_on_non_configurable_2) (.cons x0.property (.cons x1.property .nil))⟩
def attributes_configurable_1 (x0 : E .t_attributes) : E .t_bool :=
  ⟨op {} "attributes_configurable" [x0.val], .apply (.group1 .attributes_configurable_1) (.cons x0.property .nil)⟩
def attributes_enumerable_1 (x0 : E .t_attributes) : E .t_bool :=
  ⟨op {} "attributes_enumerable" [x0.val], .apply (.group1 .attributes_enumerable_1) (.cons x0.property .nil)⟩
def attributes_is_data_1 (x0 : E .t_attributes) : E .t_bool :=
  ⟨op {} "attributes_is_data" [x0.val], .apply (.group1 .attributes_is_data_1) (.cons x0.property .nil)⟩
def attributes_writable_1 (x0 : E .t_attributes) : E .t_bool :=
  ⟨op {} "attributes_writable" [x0.val], .apply (.group1 .attributes_writable_1) (.cons x0.property .nil)⟩
def attributes_data_intro_4 (x0 : E .t_value) (x1 : E .t_bool) (x2 : E .t_bool) (x3 : E .t_bool) : E .t_attributes_data :=
  ⟨op {} "attributes_data_intro" [x0.val, x1.val, x2.val, x3.val], .apply (.group1 .attributes_data_intro_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def attributes_data_intro_all_true_1 (x0 : E .t_value) : E .t_attributes_data :=
  ⟨op {} "attributes_data_intro_all_true" [x0.val], .apply (.group1 .attributes_data_intro_all_true_1) (.cons x0.property .nil)⟩
def attributes_data_intro_constant_1 (x0 : E .t_value) : E .t_attributes_data :=
  ⟨op {} "attributes_data_intro_constant" [x0.val], .apply (.group1 .attributes_data_intro_constant_1) (.cons x0.property .nil)⟩
def attributes_data_of_attributes_accessor_1 (x0 : E .t_attributes_accessor) : E .t_attributes_data :=
  ⟨op {} "attributes_data_of_attributes_accessor" [x0.val], .apply (.group1 .attributes_data_of_attributes_accessor_1) (.cons x0.property .nil)⟩
def attributes_data_of_descriptor_1 (x0 : E .t_descriptor) : E .t_attributes_data :=
  ⟨op {} "attributes_data_of_descriptor" [x0.val], .apply (.group1 .attributes_data_of_descriptor_1) (.cons x0.property .nil)⟩
def attributes_data_value_1 (x0 : E .t_attributes_data) : E .t_value :=
  ⟨op {} "attributes_data_value" [x0.val], .apply (.group1 .attributes_data_value_1) (.cons x0.property .nil)⟩
def attributes_data_with_value_2 (x0 : E .t_attributes_data) (x1 : E .t_value) : E .t_attributes_data :=
  ⟨op {} "attributes_data_with_value" [x0.val, x1.val], .apply (.group1 .attributes_data_with_value_2) (.cons x0.property (.cons x1.property .nil))⟩
def attributes_data_with_writable_2 (x0 : E .t_attributes_data) (x1 : E .t_bool) : E .t_attributes_data :=
  ⟨op {} "attributes_data_with_writable" [x0.val, x1.val], .apply (.group1 .attributes_data_with_writable_2) (.cons x0.property (.cons x1.property .nil))⟩
def attributes_data_writable_1 (x0 : E .t_attributes_data) : E .t_bool :=
  ⟨op {} "attributes_data_writable" [x0.val], .apply (.group2 .attributes_data_writable_1) (.cons x0.property .nil)⟩
def attributes_update_2 (x0 : E .t_attributes) (x1 : E .t_descriptor) : E .t_attributes :=
  ⟨op {} "attributes_update" [x0.val, x1.val], .apply (.group2 .attributes_update_2) (.cons x0.property (.cons x1.property .nil))⟩
def attributes_with_configurable_2 (x0 : E .t_attributes) (x1 : E .t_bool) : E .t_attributes :=
  ⟨op {} "attributes_with_configurable" [x0.val, x1.val], .apply (.group2 .attributes_with_configurable_2) (.cons x0.property (.cons x1.property .nil))⟩
def bitwise_op_2 (x0 : E .t_binary_op) (x1 : E .t_bits) : E .t_bool :=
  ⟨op {} "bitwise_op" [x0.val, x1.val], .apply (.group2 .bitwise_op_2) (.cons x0.property (.cons x1.property .nil))⟩
def callable_3 (x0 : E .t_state) (x1 : E .t_value) (x2 : E (.opt .t_call)) : E .t_bool :=
  ⟨op {} "callable" [x0.val, x1.val, x2.val], .apply (.group2 .callable_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def convert_bool_to_string_1 (x0 : E .t_bool) : E .t_string :=
  ⟨op {} "convert_bool_to_string" [x0.val], .apply (.group2 .convert_bool_to_string_1) (.cons x0.property .nil)⟩
def convert_literal_to_prim_1 (x0 : E .t_literal) : E .t_prim :=
  ⟨op {} "convert_literal_to_prim" [x0.val], .apply (.group2 .convert_literal_to_prim_1) (.cons x0.property .nil)⟩
def convert_prim_to_number_1 (x0 : E .t_prim) : E .t_number :=
  ⟨op {} "convert_prim_to_number" [x0.val], .apply (.group2 .convert_prim_to_number_1) (.cons x0.property .nil)⟩
def convert_prim_to_string_1 (x0 : E .t_prim) : E .t_string :=
  ⟨op {} "convert_prim_to_string" [x0.val], .apply (.group2 .convert_prim_to_string_1) (.cons x0.property .nil)⟩
def convert_value_to_boolean_1 (x0 : E .t_value) : E .t_bool :=
  ⟨op {} "convert_value_to_boolean" [x0.val], .apply (.group2 .convert_value_to_boolean_1) (.cons x0.property .nil)⟩
def decl_env_record_binds_4 (x0 : E .t_decl_env_record) (x1 : E .t_string) (x2 : E .t_mutability) (x3 : E .t_value) : E .t_bool :=
  ⟨op {} "decl_env_record_binds" [x0.val, x1.val, x2.val, x3.val], .apply (.group2 .decl_env_record_binds_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def decl_env_record_indom_2 (x0 : E .t_decl_env_record) (x1 : E .t_string) : E .t_bool :=
  ⟨op {} "decl_env_record_indom" [x0.val, x1.val], .apply (.group2 .decl_env_record_indom_2) (.cons x0.property (.cons x1.property .nil))⟩
def decl_env_record_rem_2 (x0 : E .t_decl_env_record) (x1 : E .t_string) : E .t_decl_env_record :=
  ⟨op {} "decl_env_record_rem" [x0.val, x1.val], .apply (.group2 .decl_env_record_rem_2) (.cons x0.property (.cons x1.property .nil))⟩
def descriptor_contains_2 (x0 : E .t_descriptor) (x1 : E .t_descriptor) : E .t_bool :=
  ⟨op {} "descriptor_contains" [x0.val, x1.val], .apply (.group2 .descriptor_contains_2) (.cons x0.property (.cons x1.property .nil))⟩
def descriptor_inconsistent_1 (x0 : E .t_descriptor) : E .t_bool :=
  ⟨op {} "descriptor_inconsistent" [x0.val], .apply (.group2 .descriptor_inconsistent_1) (.cons x0.property .nil)⟩
def descriptor_is_accessor_1 (x0 : E .t_descriptor) : E .t_bool :=
  ⟨op {} "descriptor_is_accessor" [x0.val], .apply (.group2 .descriptor_is_accessor_1) (.cons x0.property .nil)⟩
def descriptor_is_data_1 (x0 : E .t_descriptor) : E .t_bool :=
  ⟨op {} "descriptor_is_data" [x0.val], .apply (.group2 .descriptor_is_data_1) (.cons x0.property .nil)⟩
def descriptor_is_generic_1 (x0 : E .t_descriptor) : E .t_bool :=
  ⟨op {} "descriptor_is_generic" [x0.val], .apply (.group2 .descriptor_is_generic_1) (.cons x0.property .nil)⟩
def descriptor_intro_6 (x0 : E (.opt .t_value)) (x1 : E (.opt .t_bool)) (x2 : E (.opt .t_value)) (x3 : E (.opt .t_value)) (x4 : E (.opt .t_bool)) (x5 : E (.opt .t_bool)) : E .t_descriptor :=
  ⟨op {} "descriptor_intro" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group2 .descriptor_intro_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def descriptor_intro_data_4 (x0 : E .t_value) (x1 : E .t_bool) (x2 : E .t_bool) (x3 : E .t_bool) : E .t_descriptor :=
  ⟨op {} "descriptor_intro_data" [x0.val, x1.val, x2.val, x3.val], .apply (.group2 .descriptor_intro_data_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def descriptor_intro_empty_0 : E .t_descriptor :=
  ⟨op {} "descriptor_intro_empty" [], .apply (.group2 .descriptor_intro_empty_0) .nil⟩
def descriptor_of_attributes_1 (x0 : E .t_attributes) : E .t_descriptor :=
  ⟨op {} "descriptor_of_attributes" [x0.val], .apply (.group2 .descriptor_of_attributes_1) (.cons x0.property .nil)⟩
def descriptor_value_1 (x0 : E .t_descriptor) : E (.opt .t_value) :=
  ⟨op {} "descriptor_value" [x0.val], .apply (.group2 .descriptor_value_1) (.cons x0.property .nil)⟩
def descriptor_writable_1 (x0 : E .t_descriptor) : E (.opt .t_bool) :=
  ⟨op {} "descriptor_writable" [x0.val], .apply (.group2 .descriptor_writable_1) (.cons x0.property .nil)⟩
def descriptor_with_configurable_2 (x0 : E .t_descriptor) (x1 : E (.opt .t_bool)) : E .t_descriptor :=
  ⟨op {} "descriptor_with_configurable" [x0.val, x1.val], .apply (.group2 .descriptor_with_configurable_2) (.cons x0.property (.cons x1.property .nil))⟩
def descriptor_with_enumerable_2 (x0 : E .t_descriptor) (x1 : E (.opt .t_bool)) : E .t_descriptor :=
  ⟨op {} "descriptor_with_enumerable" [x0.val, x1.val], .apply (.group2 .descriptor_with_enumerable_2) (.cons x0.property (.cons x1.property .nil))⟩
def descriptor_with_writable_2 (x0 : E .t_descriptor) (x1 : E (.opt .t_bool)) : E .t_descriptor :=
  ⟨op {} "descriptor_with_writable" [x0.val, x1.val], .apply (.group2 .descriptor_with_writable_2) (.cons x0.property (.cons x1.property .nil))⟩
def descriptor_with_get_2 (x0 : E .t_descriptor) (x1 : E (.opt .t_value)) : E .t_descriptor :=
  ⟨op {} "descriptor_with_get" [x0.val, x1.val], .apply (.group2 .descriptor_with_get_2) (.cons x0.property (.cons x1.property .nil))⟩
def descriptor_with_set_2 (x0 : E .t_descriptor) (x1 : E (.opt .t_value)) : E .t_descriptor :=
  ⟨op {} "descriptor_with_set" [x0.val, x1.val], .apply (.group2 .descriptor_with_set_2) (.cons x0.property (.cons x1.property .nil))⟩
def descriptor_with_value_2 (x0 : E .t_descriptor) (x1 : E (.opt .t_value)) : E .t_descriptor :=
  ⟨op {} "descriptor_with_value" [x0.val, x1.val], .apply (.group2 .descriptor_with_value_2) (.cons x0.property (.cons x1.property .nil))⟩
def dret_2 (x0 : E .t_state) (x1 : E .t_full_descriptor) : E (.reply .t_full_descriptor) :=
  ⟨op {} "dret" [x0.val, x1.val], .apply (.group2 .dret_2) (.cons x0.property (.cons x1.property .nil))⟩
def env_loc_global_env_record_0 : E .t_env_loc :=
  ⟨op {} "env_loc_global_env_record" [], .apply (.group2 .env_loc_global_env_record_0) .nil⟩
def env_record_binds_3 (x0 : E .t_state) (x1 : E .t_env_loc) (x2 : E .t_env_record) : E .t_bool :=
  ⟨op {} "env_record_binds" [x0.val, x1.val, x2.val], .apply (.group3 .env_record_binds_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def env_record_write_3 (x0 : E .t_state) (x1 : E .t_env_loc) (x2 : E .t_env_record) : E .t_state :=
  ⟨op {} "env_record_write" [x0.val, x1.val, x2.val], .apply (.group3 .env_record_write_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def env_record_write_decl_env_5 (x0 : E .t_state) (x1 : E .t_env_loc) (x2 : E .t_string) (x3 : E .t_mutability) (x4 : E .t_value) : E .t_state :=
  ⟨op {} "env_record_write_decl_env" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group3 .env_record_write_decl_env_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def eqSection_1 {a : Ty} (x0 : E a) : E (.predicate a) :=
  ⟨op {} "eqSection" [x0.val], .apply (.group3 .eqSection_1) (.cons x0.property .nil)⟩
def equality_test_for_same_type_3 (x0 : E .t_type) (x1 : E .t_value) (x2 : E .t_value) : E .t_bool :=
  ⟨op {} "equality_test_for_same_type" [x0.val, x1.val, x2.val], .apply (.group3 .equality_test_for_same_type_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def execution_ctx_initial_1 (x0 : E .t_bool) : E .t_execution_ctx :=
  ⟨op {} "execution_ctx_initial" [x0.val], .apply (.group3 .execution_ctx_initial_1) (.cons x0.property .nil)⟩
def execution_ctx_intro_same_3 (x0 : E (.seq .t_env_loc)) (x1 : E .t_value) (x2 : E .t_bool) : E .t_execution_ctx :=
  ⟨op {} "execution_ctx_intro_same" [x0.val, x1.val, x2.val], .apply (.group3 .execution_ctx_intro_same_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def execution_ctx_lexical_env_1 (x0 : E .t_execution_ctx) : E (.seq .t_env_loc) :=
  ⟨op {} "execution_ctx_lexical_env" [x0.val], .apply (.group3 .execution_ctx_lexical_env_1) (.cons x0.property .nil)⟩
def execution_ctx_variable_env_1 (x0 : E .t_execution_ctx) : E (.seq .t_env_loc) :=
  ⟨op {} "execution_ctx_variable_env" [x0.val], .apply (.group3 .execution_ctx_variable_env_1) (.cons x0.property .nil)⟩
def execution_ctx_strict_1 (x0 : E .t_execution_ctx) : E .t_bool :=
  ⟨op {} "execution_ctx_strict" [x0.val], .apply (.group3 .execution_ctx_strict_1) (.cons x0.property .nil)⟩
def execution_ctx_this_binding_1 (x0 : E .t_execution_ctx) : E .t_value :=
  ⟨op {} "execution_ctx_this_binding" [x0.val], .apply (.group3 .execution_ctx_this_binding_1) (.cons x0.property .nil)⟩
def execution_ctx_with_lex_2 (x0 : E .t_execution_ctx) (x1 : E (.seq .t_env_loc)) : E .t_execution_ctx :=
  ⟨op {} "execution_ctx_with_lex" [x0.val, x1.val], .apply (.group3 .execution_ctx_with_lex_2) (.cons x0.property (.cons x1.property .nil))⟩
def execution_ctx_with_lex_same_2 (x0 : E .t_execution_ctx) (x1 : E (.seq .t_env_loc)) : E .t_execution_ctx :=
  ⟨op {} "execution_ctx_with_lex_same" [x0.val, x1.val], .apply (.group3 .execution_ctx_with_lex_same_2) (.cons x0.property (.cons x1.property .nil))⟩
def false_0 : E .t_bool :=
  ⟨op {} "false" [], .apply (.group3 .false_0) .nil⟩
def true_0 : E .t_bool :=
  ⟨op {} "true" [], .apply (.group3 .true_0) .nil⟩
def strictness_false_0 : E .t_bool :=
  ⟨op {} "strictness_false" [], .apply (.group3 .strictness_false_0) .nil⟩
def strictness_true_0 : E .t_bool :=
  ⟨op {} "strictness_true" [], .apply (.group3 .strictness_true_0) .nil⟩
def throw_true_0 : E .t_bool :=
  ⟨op {} "throw_true" [], .apply (.group3 .throw_true_0) .nil⟩
def throw_false_0 : E .t_bool :=
  ⟨op {} "throw_false" [], .apply (.group3 .throw_false_0) .nil⟩
def throw_irrelevant_0 : E .t_bool :=
  ⟨op {} "throw_irrelevant" [], .apply (.group3 .throw_irrelevant_0) .nil⟩
def provide_this_true_0 : E .t_bool :=
  ⟨op {} "provide_this_true" [], .apply (.group3 .provide_this_true_0) .nil⟩
def funcbody_empty_1 (x0 : E .t_funcbody) : E .t_bool :=
  ⟨op {} "funcbody_empty" [x0.val], .apply (.group3 .funcbody_empty_1) (.cons x0.property .nil)⟩
def funcbody_is_strict_1 (x0 : E .t_funcbody) : E .t_bool :=
  ⟨op {} "funcbody_is_strict" [x0.val], .apply (.group3 .funcbody_is_strict_1) (.cons x0.property .nil)⟩
def funcbody_prog_1 (x0 : E .t_funcbody) : E .t_prog :=
  ⟨op {} "funcbody_prog" [x0.val], .apply (.group3 .funcbody_prog_1) (.cons x0.property .nil)⟩
def funcdecl_body_1 (x0 : E .t_funcdecl) : E .t_funcbody :=
  ⟨op {} "funcdecl_body" [x0.val], .apply (.group3 .funcdecl_body_1) (.cons x0.property .nil)⟩
def funcdecl_name_1 (x0 : E .t_funcdecl) : E .t_string :=
  ⟨op {} "funcdecl_name" [x0.val], .apply (.group3 .funcdecl_name_1) (.cons x0.property .nil)⟩
def funcdecl_parameters_1 (x0 : E .t_funcdecl) : E (.seq .t_string) :=
  ⟨op {} "funcdecl_parameters" [x0.val], .apply (.group3 .funcdecl_parameters_1) (.cons x0.property .nil)⟩
def implementation_prealloc_1 (x0 : E .t_prealloc) : E .t_bool :=
  ⟨op {} "implementation_prealloc" [x0.val], .apply (.group3 .implementation_prealloc_1) (.cons x0.property .nil)⟩
def inequality_op_3 (x0 : E .t_binary_op) (x1 : E .t_bool) (x2 : E .t_bool) : E .t_bool :=
  ⟨op {} "inequality_op" [x0.val, x1.val, x2.val], .apply (.group3 .inequality_op_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def inequality_test_primitive_2 (x0 : E .t_prim) (x1 : E .t_prim) : E .t_prim :=
  ⟨op {} "inequality_test_primitive" [x0.val, x1.val], .apply (.group3 .inequality_test_primitive_2) (.cons x0.property (.cons x1.property .nil))⟩
def is_callable_2 (x0 : E .t_state) (x1 : E .t_value) : E .t_bool :=
  ⟨op {} "is_callable" [x0.val, x1.val], .apply (.group3 .is_callable_2) (.cons x0.property (.cons x1.property .nil))⟩
def is_syntactic_eval_1 (x0 : E .t_expr) : E .t_bool :=
  ⟨op {} "is_syntactic_eval" [x0.val], .apply (.group3 .is_syntactic_eval_1) (.cons x0.property .nil)⟩
def lazy_op_2 (x0 : E .t_binary_op) (x1 : E .t_bool) : E .t_bool :=
  ⟨op {} "lazy_op" [x0.val, x1.val], .apply (.group4 .lazy_op_2) (.cons x0.property (.cons x1.property .nil))⟩
def length_1 {a : Ty} (x0 : E (.seq a)) : E .t_int :=
  ⟨op {} "length" [x0.val], .apply (.group4 .length_1) (.cons x0.property .nil)⟩
def lexical_env_alloc_decl_2 (x0 : E .t_state) (x1 : E (.seq .t_env_loc)) : E (.pair (.seq .t_env_loc) .t_state) :=
  ⟨op {} "lexical_env_alloc_decl" [x0.val, x1.val], .apply (.group4 .lexical_env_alloc_decl_2) (.cons x0.property (.cons x1.property .nil))⟩
def lexical_env_alloc_object_4 (x0 : E .t_state) (x1 : E (.seq .t_env_loc)) (x2 : E .t_object_loc) (x3 : E .t_bool) : E (.pair (.seq .t_env_loc) .t_state) :=
  ⟨op {} "lexical_env_alloc_object" [x0.val, x1.val, x2.val, x3.val], .apply (.group4 .lexical_env_alloc_object_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def method_of_preftype_1 (x0 : E .t_preftype) : E .t_string :=
  ⟨op {} "method_of_preftype" [x0.val], .apply (.group4 .method_of_preftype_1) (.cons x0.property .nil)⟩
def mutability_is_mutable_1 (x0 : E .t_mutability) : E .t_bool :=
  ⟨op {} "mutability_is_mutable" [x0.val], .apply (.group4 .mutability_is_mutable_1) (.cons x0.property .nil)⟩
def mutability_of_bool_1 (x0 : E .t_bool) : E .t_mutability :=
  ⟨op {} "mutability_of_bool" [x0.val], .apply (.group4 .mutability_of_bool_1) (.cons x0.property .nil)⟩
def neg_1 (x0 : E .t_bool) : E .t_bool :=
  ⟨op {} "neg" [x0.val], .apply (.group4 .neg_1) (.cons x0.property .nil)⟩
def negb_1 (x0 : E .t_bool) : E .t_bool :=
  ⟨op {} "negb" [x0.val], .apply (.group4 .negb_1) (.cons x0.property .nil)⟩
def nil_0 {a : Ty} : E (.seq a) :=
  ⟨op {} "nil" [], .apply (.group4 .nil_0) .nil⟩
def null_0 : E .t_prim :=
  ⟨op {} "null" [], .apply (.group4 .null_0) .nil⟩
def undef_0 : E .t_prim :=
  ⟨op {} "undef" [], .apply (.group4 .undef_0) .nil⟩
def object_alloc_2 (x0 : E .t_state) (x1 : E .t_object) : E (.pair .t_object_loc .t_state) :=
  ⟨op {} "object_alloc" [x0.val, x1.val], .apply (.group4 .object_alloc_2) (.cons x0.property (.cons x1.property .nil))⟩
def object_binds_3 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E .t_object) : E .t_bool :=
  ⟨op {} "object_binds" [x0.val, x1.val, x2.val], .apply (.group4 .object_binds_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def object_class_3 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E .t_string) : E .t_bool :=
  ⟨op {} "object_class" [x0.val, x1.val, x2.val], .apply (.group4 .object_class_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def object_extensible_3 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E .t_bool) : E .t_bool :=
  ⟨op {} "object_extensible" [x0.val, x1.val, x2.val], .apply (.group4 .object_extensible_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def object_for_args_object_6 (x0 : E .t_object) (x1 : E .t_object_loc) (x2 : E .t_builtin_get) (x3 : E .t_builtin_get_own_prop) (x4 : E .t_builtin_define_own_prop) (x5 : E .t_builtin_delete) : E .t_object :=
  ⟨op {} "object_for_args_object" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group4 .object_for_args_object_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def object_for_array_2 (x0 : E .t_object) (x1 : E .t_builtin_define_own_prop) : E .t_object :=
  ⟨op {} "object_for_array" [x0.val, x1.val], .apply (.group4 .object_for_array_2) (.cons x0.property (.cons x1.property .nil))⟩
def object_heap_set_extensible_4 (x0 : E .t_bool) (x1 : E .t_state) (x2 : E .t_object_loc) (x3 : E .t_state) : E .t_bool :=
  ⟨op {} "object_heap_set_extensible" [x0.val, x1.val, x2.val, x3.val], .apply (.group4 .object_heap_set_extensible_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def object_method_4 {a : Ty} (x0 : E (.slot a)) (x1 : E .t_state) (x2 : E .t_object_loc) (x3 : E a) : E .t_bool :=
  ⟨op {} "object_method" [x0.val, x1.val, x2.val, x3.val], .apply (.group4 .object_method_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def object_new_2 (x0 : E .t_value) (x1 : E .t_string) : E .t_object :=
  ⟨op {} "object_new" [x0.val, x1.val], .apply (.group4 .object_new_2) (.cons x0.property (.cons x1.property .nil))⟩
def object_prim_value_3 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E .t_value) : E .t_bool :=
  ⟨op {} "object_prim_value" [x0.val, x1.val, x2.val], .apply (.group4 .object_prim_value_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def object_proto_3 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E .t_value) : E .t_bool :=
  ⟨op {} "object_proto" [x0.val, x1.val, x2.val], .apply (.group4 .object_proto_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def object_properties_enumerable_keys_as_list_3 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E (.seq .t_string)) : E .t_bool :=
  ⟨op {} "object_properties_enumerable_keys_as_list" [x0.val, x1.val, x2.val], .apply (.group4 .object_properties_enumerable_keys_as_list_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def object_properties_keys_as_list_3 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E (.seq .t_string)) : E .t_bool :=
  ⟨op {} "object_properties_keys_as_list" [x0.val, x1.val, x2.val], .apply (.group4 .object_properties_keys_as_list_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def object_property_4 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E (.opt .t_attributes)) : E .t_bool :=
  ⟨op {} "object_property" [x0.val, x1.val, x2.val, x3.val], .apply (.group4 .object_property_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def object_rem_property_4 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E .t_state) : E .t_bool :=
  ⟨op {} "object_rem_property" [x0.val, x1.val, x2.val, x3.val], .apply (.group4 .object_rem_property_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def object_set_class_2 (x0 : E .t_object) (x1 : E .t_string) : E .t_object :=
  ⟨op {} "object_set_class" [x0.val, x1.val], .apply (.group4 .object_set_class_2) (.cons x0.property (.cons x1.property .nil))⟩
def object_set_extensible_2 (x0 : E .t_object) (x1 : E .t_bool) : E .t_object :=
  ⟨op {} "object_set_extensible" [x0.val, x1.val], .apply (.group4 .object_set_extensible_2) (.cons x0.property (.cons x1.property .nil))⟩
def object_with_extension_2 (x0 : E .t_object) (x1 : E .t_bool) : E .t_object :=
  ⟨op {} "object_with_extension" [x0.val, x1.val], .apply (.group4 .object_with_extension_2) (.cons x0.property (.cons x1.property .nil))⟩
def object_set_property_5 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E .t_attributes) (x4 : E .t_state) : E .t_bool :=
  ⟨op {} "object_set_property" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group4 .object_set_property_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def object_set_proto_2 (x0 : E .t_object) (x1 : E .t_value) : E .t_object :=
  ⟨op {} "object_set_proto" [x0.val, x1.val], .apply (.group4 .object_set_proto_2) (.cons x0.property (.cons x1.property .nil))⟩
def object_with_primitive_value_2 (x0 : E .t_object) (x1 : E .t_value) : E .t_object :=
  ⟨op {} "object_with_primitive_value" [x0.val, x1.val], .apply (.group5 .object_with_primitive_value_2) (.cons x0.property (.cons x1.property .nil))⟩
def object_with_details_8 (x0 : E .t_object) (x1 : E (.opt (.seq .t_env_loc))) (x2 : E (.opt (.seq .t_string))) (x3 : E (.opt .t_funcbody)) (x4 : E (.opt .t_object_loc)) (x5 : E (.opt .t_value)) (x6 : E (.opt (.seq .t_value))) (x7 : E (.opt .t_object_loc)) : E .t_object :=
  ⟨op {} "object_with_details" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val], .apply (.group5 .object_with_details_8) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property (.cons x7.property .nil))))))))⟩
def object_with_get_2 (x0 : E .t_object) (x1 : E .t_builtin_get) : E .t_object :=
  ⟨op {} "object_with_get" [x0.val, x1.val], .apply (.group5 .object_with_get_2) (.cons x0.property (.cons x1.property .nil))⟩
def object_with_get_own_property_2 (x0 : E .t_object) (x1 : E .t_builtin_get_own_prop) : E .t_object :=
  ⟨op {} "object_with_get_own_property" [x0.val, x1.val], .apply (.group5 .object_with_get_own_property_2) (.cons x0.property (.cons x1.property .nil))⟩
def object_with_invokation_4 (x0 : E .t_object) (x1 : E (.opt .t_construct)) (x2 : E (.opt .t_call)) (x3 : E (.opt .t_builtin_has_instance)) : E .t_object :=
  ⟨op {} "object_with_invokation" [x0.val, x1.val, x2.val, x3.val], .apply (.group5 .object_with_invokation_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def object_write_3 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E .t_object) : E .t_state :=
  ⟨op {} "object_write" [x0.val, x1.val, x2.val], .apply (.group5 .object_write_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def other_preftypes_1 (x0 : E .t_preftype) : E .t_preftype :=
  ⟨op {} "other_preftypes" [x0.val], .apply (.group5 .other_preftypes_1) (.cons x0.property .nil)⟩
def out_void_1 (x0 : E .t_state) : E .t_out :=
  ⟨op {} "out_void" [x0.val], .apply (.group5 .out_void_1) (.cons x0.property .nil)⟩
def parse_3 (x0 : E .t_string) (x1 : E .t_bool) (x2 : E .t_prog) : E .t_bool :=
  ⟨op {} "parse" [x0.val, x1.val, x2.val], .apply (.group5 .parse_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def prepost_op_3 (x0 : E .t_unary_op) (x1 : E .t_unary) (x2 : E .t_bool) : E .t_bool :=
  ⟨op {} "prepost_op" [x0.val, x1.val, x2.val], .apply (.group5 .prepost_op_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def prepost_unary_op_1 (x0 : E .t_unary_op) : E .t_bool :=
  ⟨op {} "prepost_unary_op" [x0.val], .apply (.group5 .prepost_unary_op_1) (.cons x0.property .nil)⟩
def regular_unary_op_1 (x0 : E .t_unary_op) : E .t_bool :=
  ⟨op {} "regular_unary_op" [x0.val], .apply (.group5 .regular_unary_op_1) (.cons x0.property .nil)⟩
def prog_funcdecl_1 (x0 : E .t_prog) : E (.seq .t_funcdecl) :=
  ⟨op {} "prog_funcdecl" [x0.val], .apply (.group5 .prog_funcdecl_1) (.cons x0.property .nil)⟩
def prog_intro_strictness_1 (x0 : E .t_prog) : E .t_bool :=
  ⟨op {} "prog_intro_strictness" [x0.val], .apply (.group5 .prog_intro_strictness_1) (.cons x0.property .nil)⟩
def prog_vardecl_1 (x0 : E .t_prog) : E (.seq .t_string) :=
  ⟨op {} "prog_vardecl" [x0.val], .apply (.group5 .prog_vardecl_1) (.cons x0.property .nil)⟩
def puremath_op_2 (x0 : E .t_binary_op) (x1 : E .t_math) : E .t_bool :=
  ⟨op {} "puremath_op" [x0.val, x1.val], .apply (.group5 .puremath_op_2) (.cons x0.property (.cons x1.property .nil))⟩
def ref_base_1 (x0 : E .t_ref) : E .t_ref_base_type :=
  ⟨op {} "ref_base" [x0.val], .apply (.group5 .ref_base_1) (.cons x0.property .nil)⟩
def ref_create_env_loc_3 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_bool) : E .t_ref :=
  ⟨op {} "ref_create_env_loc" [x0.val, x1.val, x2.val], .apply (.group5 .ref_create_env_loc_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def ref_create_value_3 (x0 : E .t_value) (x1 : E .t_string) (x2 : E .t_bool) : E .t_ref :=
  ⟨op {} "ref_create_value" [x0.val, x1.val, x2.val], .apply (.group5 .ref_create_value_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def ref_has_primitive_base_1 (x0 : E .t_ref) : E .t_bool :=
  ⟨op {} "ref_has_primitive_base" [x0.val], .apply (.group5 .ref_has_primitive_base_1) (.cons x0.property .nil)⟩
def ref_is_property_1 (x0 : E .t_ref) : E .t_bool :=
  ⟨op {} "ref_is_property" [x0.val], .apply (.group5 .ref_is_property_1) (.cons x0.property .nil)⟩
def ref_is_unresolvable_1 (x0 : E .t_ref) : E .t_bool :=
  ⟨op {} "ref_is_unresolvable" [x0.val], .apply (.group5 .ref_is_unresolvable_1) (.cons x0.property .nil)⟩
def ref_strict_1 (x0 : E .t_ref) : E .t_bool :=
  ⟨op {} "ref_strict" [x0.val], .apply (.group5 .ref_strict_1) (.cons x0.property .nil)⟩
def ref_is_env_record_2 (x0 : E .t_ref) (x1 : E .t_env_loc) : E .t_bool :=
  ⟨op {} "ref_is_env_record" [x0.val, x1.val], .apply (.group5 .ref_is_env_record_2) (.cons x0.property (.cons x1.property .nil))⟩
def ref_is_value_2 (x0 : E .t_ref) (x1 : E .t_value) : E .t_bool :=
  ⟨op {} "ref_is_value" [x0.val, x1.val], .apply (.group5 .ref_is_value_2) (.cons x0.property (.cons x1.property .nil))⟩
def ref_name_1 (x0 : E .t_ref) : E .t_string :=
  ⟨op {} "ref_name" [x0.val], .apply (.group5 .ref_name_1) (.cons x0.property .nil)⟩
def regular_binary_op_1 (x0 : E .t_binary_op) : E .t_bool :=
  ⟨op {} "regular_binary_op" [x0.val], .apply (.group5 .regular_binary_op_1) (.cons x0.property .nil)⟩
def res_break_1 (x0 : E .t_label) : E .t_res :=
  ⟨op {} "res_break" [x0.val], .apply (.group5 .res_break_1) (.cons x0.property .nil)⟩
def res_continue_1 (x0 : E .t_label) : E .t_res :=
  ⟨op {} "res_continue" [x0.val], .apply (.group5 .res_continue_1) (.cons x0.property .nil)⟩
def res_empty_0 : E .t_res :=
  ⟨op {} "res_empty" [], .apply (.group5 .res_empty_0) .nil⟩
def res_intro_3 (x0 : E .t_restype) (x1 : E .t_resvalue) (x2 : E .t_label) : E .t_res :=
  ⟨op {} "res_intro" [x0.val, x1.val, x2.val], .apply (.group5 .res_intro_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def res_label_in_2 (x0 : E .t_res) (x1 : E (.seq .t_label)) : E .t_bool :=
  ⟨op {} "res_label_in" [x0.val, x1.val], .apply (.group5 .res_label_in_2) (.cons x0.property (.cons x1.property .nil))⟩
def res_normal_1 (x0 : E .t_resvalue) : E .t_res :=
  ⟨op {} "res_normal" [x0.val], .apply (.group6 .res_normal_1) (.cons x0.property .nil)⟩
def res_overwrite_value_if_empty_2 (x0 : E .t_resvalue) (x1 : E .t_res) : E .t_res :=
  ⟨op {} "res_overwrite_value_if_empty" [x0.val, x1.val], .apply (.group6 .res_overwrite_value_if_empty_2) (.cons x0.property (.cons x1.property .nil))⟩
def res_return_1 (x0 : E .t_resvalue) : E .t_res :=
  ⟨op {} "res_return" [x0.val], .apply (.group6 .res_return_1) (.cons x0.property .nil)⟩
def res_throw_1 (x0 : E .t_resvalue) : E .t_res :=
  ⟨op {} "res_throw" [x0.val], .apply (.group6 .res_throw_1) (.cons x0.property .nil)⟩
def res_type_1 (x0 : E .t_res) : E .t_restype :=
  ⟨op {} "res_type" [x0.val], .apply (.group6 .res_type_1) (.cons x0.property .nil)⟩
def res_value_1 (x0 : E .t_res) : E .t_resvalue :=
  ⟨op {} "res_value" [x0.val], .apply (.group6 .res_value_1) (.cons x0.property .nil)⟩
def resvalue_is_ref_1 (x0 : E .t_resvalue) : E .t_bool :=
  ⟨op {} "resvalue_is_ref" [x0.val], .apply (.group6 .resvalue_is_ref_1) (.cons x0.property .nil)⟩
def ret_2 {a : Ty} (x0 : E .t_state) (x1 : E a) : E (.reply a) :=
  ⟨op {} "ret" [x0.val, x1.val], .apply (.group6 .ret_2) (.cons x0.property (.cons x1.property .nil))⟩
def specret_val_2 {a : Ty} (x0 : E .t_state) (x1 : E a) : E (.reply a) :=
  ⟨op {} "specret_val" [x0.val, x1.val], .apply (.group6 .specret_val_2) (.cons x0.property (.cons x1.property .nil))⟩
def shift_op_3 (x0 : E .t_binary_op) (x1 : E .t_bool) (x2 : E .t_bits) : E .t_bool :=
  ⟨op {} "shift_op" [x0.val, x1.val, x2.val], .apply (.group6 .shift_op_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_function_get_error_case_3 (x0 : E .t_state) (x1 : E .t_string) (x2 : E .t_value) : E .t_bool :=
  ⟨op {} "spec_function_get_error_case" [x0.val, x1.val, x2.val], .apply (.group6 .spec_function_get_error_case_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_identifier_resolution_2 (x0 : E .t_execution_ctx) (x1 : E .t_string) : E (.request .t_ref) :=
  ⟨op {} "spec_identifier_resolution" [x0.val, x1.val], .apply (.group6 .spec_identifier_resolution_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_to_primitive_auto_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_to_primitive_auto" [x0.val], .apply (.group6 .spec_to_primitive_auto_1) (.cons x0.property .nil)⟩
def state_initial_0 : E .t_state :=
  ⟨op {} "state_initial" [], .apply (.group6 .state_initial_0) .nil⟩
def strict_equality_test_2 (x0 : E .t_value) (x1 : E .t_value) : E .t_bool :=
  ⟨op {} "strict_equality_test" [x0.val, x1.val], .apply (.group6 .strict_equality_test_2) (.cons x0.property (.cons x1.property .nil))⟩
def string_of_propname_1 (x0 : E .t_propname) : E .t_string :=
  ⟨op {} "string_of_propname" [x0.val], .apply (.group6 .string_of_propname_1) (.cons x0.property .nil)⟩
def string_sub_3 (x0 : E .t_string) (x1 : E .t_int) (x2 : E .t_int) : E .t_string :=
  ⟨op {} "string_sub" [x0.val, x1.val, x2.val], .apply (.group6 .string_sub_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def type_of_1 (x0 : E .t_value) : E .t_type :=
  ⟨op {} "type_of" [x0.val], .apply (.group6 .type_of_1) (.cons x0.property .nil)⟩
def typeof_value_2 (x0 : E .t_state) (x1 : E .t_value) : E .t_string :=
  ⟨op {} "typeof_value" [x0.val, x1.val], .apply (.group6 .typeof_value_2) (.cons x0.property (.cons x1.property .nil))⟩
def unsome_default_2 {a : Ty} (x0 : E a) (x1 : E (.opt a)) : E a :=
  ⟨op {} "unsome_default" [x0.val, x1.val], .apply (.group6 .unsome_default_2) (.cons x0.property (.cons x1.property .nil))⟩
def value_viewable_as_4 (x0 : E .t_string) (x1 : E .t_state) (x2 : E .t_value) (x3 : E .t_prim) : E .t_bool :=
  ⟨op {} "value_viewable_as" [x0.val, x1.val, x2.val, x3.val], .apply (.group6 .value_viewable_as_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def vret_2 (x0 : E .t_state) (x1 : E .t_value) : E (.reply .t_value) :=
  ⟨op {} "vret" [x0.val, x1.val], .apply (.group6 .vret_2) (.cons x0.property (.cons x1.property .nil))⟩
def sym47 {a : Ty} (x0 : E a) (x1 : E (.seq a)) : E (.seq a) :=
  ⟨op {} "::" [x0.val, x1.val], .apply (.group6 .sym47) (.cons x0.property (.cons x1.property .nil))⟩
def abort_intercepted_expr_1 (x0 : E .t_ext_expr) : E .t_bool :=
  ⟨op {} "abort_intercepted_expr" [x0.val], .apply (.group6 .abort_intercepted_expr_1) (.cons x0.property .nil)⟩
def out_of_ext_expr_1 (x0 : E .t_ext_expr) : E (.opt .t_out) :=
  ⟨op {} "out_of_ext_expr" [x0.val], .apply (.group6 .out_of_ext_expr_1) (.cons x0.property .nil)⟩
def abort_intercepted_stat_1 (x0 : E .t_ext_stat) : E .t_bool :=
  ⟨op {} "abort_intercepted_stat" [x0.val], .apply (.group6 .abort_intercepted_stat_1) (.cons x0.property .nil)⟩
def out_of_ext_stat_1 (x0 : E .t_ext_stat) : E (.opt .t_out) :=
  ⟨op {} "out_of_ext_stat" [x0.val], .apply (.group6 .out_of_ext_stat_1) (.cons x0.property .nil)⟩
def abort_intercepted_prog_1 (x0 : E .t_ext_prog) : E .t_bool :=
  ⟨op {} "abort_intercepted_prog" [x0.val], .apply (.group6 .abort_intercepted_prog_1) (.cons x0.property .nil)⟩
def out_of_ext_prog_1 (x0 : E .t_ext_prog) : E (.opt .t_out) :=
  ⟨op {} "out_of_ext_prog" [x0.val], .apply (.group6 .out_of_ext_prog_1) (.cons x0.property .nil)⟩
def abort_intercepted_spec_1 {a : Ty} (x0 : E (.request a)) : E .t_bool :=
  ⟨op {} "abort_intercepted_spec" [x0.val], .apply (.group6 .abort_intercepted_spec_1) (.cons x0.property .nil)⟩
def out_of_ext_spec_1 {a : Ty} (x0 : E (.request a)) : E (.opt .t_out) :=
  ⟨op {} "out_of_ext_spec" [x0.val], .apply (.group6 .out_of_ext_spec_1) (.cons x0.property .nil)⟩
def object_proto__1 (x0 : E .t_object) : E .t_value :=
  ⟨op {} "object_proto_" [x0.val], .apply (.group6 .object_proto__1) (.cons x0.property .nil)⟩
def object_class__0 : E (.slot .t_string) :=
  ⟨op {} "object_class_" [], .apply (.group7 .object_class__0) .nil⟩
def object_class__1 (x0 : E .t_object) : E .t_string :=
  ⟨op {} "object_class_" [x0.val], .apply (.group7 .object_class__1) (.cons x0.property .nil)⟩
def object_extensible__1 (x0 : E .t_object) : E .t_bool :=
  ⟨op {} "object_extensible_" [x0.val], .apply (.group7 .object_extensible__1) (.cons x0.property .nil)⟩
def object_prim_value__1 (x0 : E .t_object) : E (.opt .t_value) :=
  ⟨op {} "object_prim_value_" [x0.val], .apply (.group7 .object_prim_value__1) (.cons x0.property .nil)⟩
def object_get__0 : E (.slot .t_builtin_get) :=
  ⟨op {} "object_get_" [], .apply (.group7 .object_get__0) .nil⟩
def object_get_own_prop__0 : E (.slot .t_builtin_get_own_prop) :=
  ⟨op {} "object_get_own_prop_" [], .apply (.group7 .object_get_own_prop__0) .nil⟩
def object_get_own_prop__1 (x0 : E .t_object) : E .t_builtin_get_own_prop :=
  ⟨op {} "object_get_own_prop_" [x0.val], .apply (.group7 .object_get_own_prop__1) (.cons x0.property .nil)⟩
def object_get_prop__0 : E (.slot .t_builtin_get_prop) :=
  ⟨op {} "object_get_prop_" [], .apply (.group7 .object_get_prop__0) .nil⟩
def object_put__0 : E (.slot .t_builtin_put) :=
  ⟨op {} "object_put_" [], .apply (.group7 .object_put__0) .nil⟩
def object_can_put__0 : E (.slot .t_builtin_can_put) :=
  ⟨op {} "object_can_put_" [], .apply (.group7 .object_can_put__0) .nil⟩
def object_has_prop__0 : E (.slot .t_builtin_has_prop) :=
  ⟨op {} "object_has_prop_" [], .apply (.group7 .object_has_prop__0) .nil⟩
def object_delete__0 : E (.slot .t_builtin_delete) :=
  ⟨op {} "object_delete_" [], .apply (.group7 .object_delete__0) .nil⟩
def object_default_value__0 : E (.slot .t_builtin_default_value) :=
  ⟨op {} "object_default_value_" [], .apply (.group7 .object_default_value__0) .nil⟩
def object_define_own_prop__0 : E (.slot .t_builtin_define_own_prop) :=
  ⟨op {} "object_define_own_prop_" [], .apply (.group7 .object_define_own_prop__0) .nil⟩
def object_construct__0 : E (.slot (.opt .t_construct)) :=
  ⟨op {} "object_construct_" [], .apply (.group7 .object_construct__0) .nil⟩
def object_call__0 : E (.slot (.opt .t_call)) :=
  ⟨op {} "object_call_" [], .apply (.group7 .object_call__0) .nil⟩
def object_has_instance__0 : E (.slot (.opt .t_builtin_has_instance)) :=
  ⟨op {} "object_has_instance_" [], .apply (.group7 .object_has_instance__0) .nil⟩
def object_scope__0 : E (.slot (.opt (.seq .t_env_loc))) :=
  ⟨op {} "object_scope_" [], .apply (.group7 .object_scope__0) .nil⟩
def object_formal_parameters__0 : E (.slot (.opt (.seq .t_string))) :=
  ⟨op {} "object_formal_parameters_" [], .apply (.group7 .object_formal_parameters__0) .nil⟩
def object_code__0 : E (.slot (.opt .t_funcbody)) :=
  ⟨op {} "object_code_" [], .apply (.group7 .object_code__0) .nil⟩
def object_target_function__0 : E (.slot (.opt .t_object_loc)) :=
  ⟨op {} "object_target_function_" [], .apply (.group7 .object_target_function__0) .nil⟩
def object_bound_this__0 : E (.slot (.opt .t_value)) :=
  ⟨op {} "object_bound_this_" [], .apply (.group7 .object_bound_this__0) .nil⟩
def object_bound_args__0 : E (.slot (.opt (.seq .t_value))) :=
  ⟨op {} "object_bound_args_" [], .apply (.group7 .object_bound_args__0) .nil⟩
def object_parameter_map__0 : E (.slot (.opt .t_object_loc)) :=
  ⟨op {} "object_parameter_map_" [], .apply (.group7 .object_parameter_map__0) .nil⟩
def lit0 : E .t_string :=
  ⟨op {} "\" = \"" [], .apply (.group7 .lit0) .nil⟩
def lit1 : E .t_string :=
  ⟨op {} "\"\"" [], .apply (.group7 .lit1) .nil⟩
def lit2 : E .t_string :=
  ⟨op {} "\",\"" [], .apply (.group7 .lit2) .nil⟩
def lit3 : E .t_string :=
  ⟨op {} "\"0\"" [], .apply (.group7 .lit3) .nil⟩
def lit4 : E .t_string :=
  ⟨op {} "\": \"" [], .apply (.group7 .lit4) .nil⟩
def lit5 : E .t_string :=
  ⟨op {} "\";\"" [], .apply (.group7 .lit5) .nil⟩
def lit6 : E .t_string :=
  ⟨op {} "\"Arguments\"" [], .apply (.group7 .lit6) .nil⟩
def lit7 : E .t_string :=
  ⟨op {} "\"Array\"" [], .apply (.group7 .lit7) .nil⟩
def lit8 : E .t_string :=
  ⟨op {} "\"Boolean\"" [], .apply (.group8 .lit8) .nil⟩
def lit9 : E .t_string :=
  ⟨op {} "\"Error\"" [], .apply (.group8 .lit9) .nil⟩
def lit10 : E .t_string :=
  ⟨op {} "\"Function\"" [], .apply (.group8 .lit10) .nil⟩
def lit11 : E .t_string :=
  ⟨op {} "\"Number\"" [], .apply (.group8 .lit11) .nil⟩
def lit12 : E .t_string :=
  ⟨op {} "\"Object\"" [], .apply (.group8 .lit12) .nil⟩
def lit13 : E .t_string :=
  ⟨op {} "\"String\"" [], .apply (.group8 .lit13) .nil⟩
def lit14 : E .t_string :=
  ⟨op {} "\"[object \"" [], .apply (.group8 .lit14) .nil⟩
def lit15 : E .t_string :=
  ⟨op {} "\"[object Null]\"" [], .apply (.group8 .lit15) .nil⟩
def lit16 : E .t_string :=
  ⟨op {} "\"[object Undefined]\"" [], .apply (.group8 .lit16) .nil⟩
def lit17 : E .t_string :=
  ⟨op {} "\"]\"" [], .apply (.group8 .lit17) .nil⟩
def lit18 : E .t_string :=
  ⟨op {} "\"_arg\"" [], .apply (.group8 .lit18) .nil⟩
def lit19 : E .t_string :=
  ⟨op {} "\"arguments\"" [], .apply (.group8 .lit19) .nil⟩
def lit20 : E .t_string :=
  ⟨op {} "\"callee\"" [], .apply (.group8 .lit20) .nil⟩
def lit21 : E .t_string :=
  ⟨op {} "\"caller\"" [], .apply (.group8 .lit21) .nil⟩
def lit22 : E .t_string :=
  ⟨op {} "\"configurable\"" [], .apply (.group8 .lit22) .nil⟩
def lit23 : E .t_string :=
  ⟨op {} "\"constructor\"" [], .apply (.group8 .lit23) .nil⟩
def lit24 : E .t_string :=
  ⟨op {} "\"enumerable\"" [], .apply (.group8 .lit24) .nil⟩
def lit25 : E .t_string :=
  ⟨op {} "\"get\"" [], .apply (.group8 .lit25) .nil⟩
def lit26 : E .t_string :=
  ⟨op {} "\"join\"" [], .apply (.group8 .lit26) .nil⟩
def lit27 : E .t_string :=
  ⟨op {} "\"length\"" [], .apply (.group8 .lit27) .nil⟩
def lit28 : E .t_string :=
  ⟨op {} "\"message\"" [], .apply (.group8 .lit28) .nil⟩
def lit29 : E .t_string :=
  ⟨op {} "\"name\"" [], .apply (.group8 .lit29) .nil⟩
def lit30 : E .t_string :=
  ⟨op {} "\"prototype\"" [], .apply (.group8 .lit30) .nil⟩
def lit31 : E .t_string :=
  ⟨op {} "\"return \"" [], .apply (.group8 .lit31) .nil⟩
def lit32 : E .t_string :=
  ⟨op {} "\"set\"" [], .apply (.group8 .lit32) .nil⟩
def lit33 : E .t_string :=
  ⟨op {} "\"undefined\"" [], .apply (.group8 .lit33) .nil⟩
def lit34 : E .t_string :=
  ⟨op {} "\"value\"" [], .apply (.group8 .lit34) .nil⟩
def lit35 : E .t_string :=
  ⟨op {} "\"writable\"" [], .apply (.group8 .lit35) .nil⟩
def attributes_accessor_of_1 (x0 : E .t_attributes_accessor) : E .t_attributes :=
  ⟨op {} "attributes_accessor_of" [x0.val], .apply (.group8 .attributes_accessor_of_1) (.cons x0.property .nil)⟩
def attributes_data_of_1 (x0 : E .t_attributes_data) : E .t_attributes :=
  ⟨op {} "attributes_data_of" [x0.val], .apply (.group8 .attributes_data_of_1) (.cons x0.property .nil)⟩
def binary_op_add_0 : E .t_binary_op :=
  ⟨op {} "binary_op_add" [], .apply (.group8 .binary_op_add_0) .nil⟩
def binary_op_coma_0 : E .t_binary_op :=
  ⟨op {} "binary_op_coma" [], .apply (.group8 .binary_op_coma_0) .nil⟩
def binary_op_disequal_0 : E .t_binary_op :=
  ⟨op {} "binary_op_disequal" [], .apply (.group9 .binary_op_disequal_0) .nil⟩
def binary_op_equal_0 : E .t_binary_op :=
  ⟨op {} "binary_op_equal" [], .apply (.group9 .binary_op_equal_0) .nil⟩
def binary_op_in_0 : E .t_binary_op :=
  ⟨op {} "binary_op_in" [], .apply (.group9 .binary_op_in_0) .nil⟩
def binary_op_instanceof_0 : E .t_binary_op :=
  ⟨op {} "binary_op_instanceof" [], .apply (.group9 .binary_op_instanceof_0) .nil⟩
def binary_op_strict_disequal_0 : E .t_binary_op :=
  ⟨op {} "binary_op_strict_disequal" [], .apply (.group9 .binary_op_strict_disequal_0) .nil⟩
def binary_op_strict_equal_0 : E .t_binary_op :=
  ⟨op {} "binary_op_strict_equal" [], .apply (.group9 .binary_op_strict_equal_0) .nil⟩
def builtin_can_put_default_0 : E .t_builtin_can_put :=
  ⟨op {} "builtin_can_put_default" [], .apply (.group9 .builtin_can_put_default_0) .nil⟩
def builtin_default_value_default_0 : E .t_builtin_default_value :=
  ⟨op {} "builtin_default_value_default" [], .apply (.group9 .builtin_default_value_default_0) .nil⟩
def builtin_define_own_prop_args_obj_0 : E .t_builtin_define_own_prop :=
  ⟨op {} "builtin_define_own_prop_args_obj" [], .apply (.group9 .builtin_define_own_prop_args_obj_0) .nil⟩
def builtin_define_own_prop_array_0 : E .t_builtin_define_own_prop :=
  ⟨op {} "builtin_define_own_prop_array" [], .apply (.group9 .builtin_define_own_prop_array_0) .nil⟩
def builtin_define_own_prop_default_0 : E .t_builtin_define_own_prop :=
  ⟨op {} "builtin_define_own_prop_default" [], .apply (.group9 .builtin_define_own_prop_default_0) .nil⟩
def builtin_delete_args_obj_0 : E .t_builtin_delete :=
  ⟨op {} "builtin_delete_args_obj" [], .apply (.group9 .builtin_delete_args_obj_0) .nil⟩
def builtin_delete_default_0 : E .t_builtin_delete :=
  ⟨op {} "builtin_delete_default" [], .apply (.group9 .builtin_delete_default_0) .nil⟩
def builtin_get_args_obj_0 : E .t_builtin_get :=
  ⟨op {} "builtin_get_args_obj" [], .apply (.group9 .builtin_get_args_obj_0) .nil⟩
def builtin_get_default_0 : E .t_builtin_get :=
  ⟨op {} "builtin_get_default" [], .apply (.group9 .builtin_get_default_0) .nil⟩
def builtin_get_function_0 : E .t_builtin_get :=
  ⟨op {} "builtin_get_function" [], .apply (.group9 .builtin_get_function_0) .nil⟩
def builtin_get_own_prop_args_obj_0 : E .t_builtin_get_own_prop :=
  ⟨op {} "builtin_get_own_prop_args_obj" [], .apply (.group9 .builtin_get_own_prop_args_obj_0) .nil⟩
def builtin_get_own_prop_default_0 : E .t_builtin_get_own_prop :=
  ⟨op {} "builtin_get_own_prop_default" [], .apply (.group9 .builtin_get_own_prop_default_0) .nil⟩
def builtin_get_own_prop_string_0 : E .t_builtin_get_own_prop :=
  ⟨op {} "builtin_get_own_prop_string" [], .apply (.group9 .builtin_get_own_prop_string_0) .nil⟩
def builtin_get_prop_default_0 : E .t_builtin_get_prop :=
  ⟨op {} "builtin_get_prop_default" [], .apply (.group9 .builtin_get_prop_default_0) .nil⟩
def builtin_has_instance_after_bind_0 : E .t_builtin_has_instance :=
  ⟨op {} "builtin_has_instance_after_bind" [], .apply (.group9 .builtin_has_instance_after_bind_0) .nil⟩
def builtin_has_instance_function_0 : E .t_builtin_has_instance :=
  ⟨op {} "builtin_has_instance_function" [], .apply (.group9 .builtin_has_instance_function_0) .nil⟩
def builtin_has_prop_default_0 : E .t_builtin_has_prop :=
  ⟨op {} "builtin_has_prop_default" [], .apply (.group9 .builtin_has_prop_default_0) .nil⟩
def builtin_put_default_0 : E .t_builtin_put :=
  ⟨op {} "builtin_put_default" [], .apply (.group9 .builtin_put_default_0) .nil⟩
def call_after_bind_0 : E .t_call :=
  ⟨op {} "call_after_bind" [], .apply (.group9 .call_after_bind_0) .nil⟩
def call_default_0 : E .t_call :=
  ⟨op {} "call_default" [], .apply (.group9 .call_default_0) .nil⟩
def call_prealloc_1 (x0 : E .t_prealloc) : E .t_call :=
  ⟨op {} "call_prealloc" [x0.val], .apply (.group9 .call_prealloc_1) (.cons x0.property .nil)⟩
def codetype_eval_0 : E .t_codetype :=
  ⟨op {} "codetype_eval" [], .apply (.group9 .codetype_eval_0) .nil⟩
def codetype_func_0 : E .t_codetype :=
  ⟨op {} "codetype_func" [], .apply (.group9 .codetype_func_0) .nil⟩
def codetype_global_0 : E .t_codetype :=
  ⟨op {} "codetype_global" [], .apply (.group9 .codetype_global_0) .nil⟩
def construct_after_bind_0 : E .t_construct :=
  ⟨op {} "construct_after_bind" [], .apply (.group9 .construct_after_bind_0) .nil⟩
def construct_default_0 : E .t_construct :=
  ⟨op {} "construct_default" [], .apply (.group9 .construct_default_0) .nil⟩
def construct_prealloc_1 (x0 : E .t_prealloc) : E .t_construct :=
  ⟨op {} "construct_prealloc" [x0.val], .apply (.group10 .construct_prealloc_1) (.cons x0.property .nil)⟩
def element_func_decl_3 (x0 : E .t_string) (x1 : E (.seq .t_string)) (x2 : E .t_funcbody) : E .t_element :=
  ⟨op {} "element_func_decl" [x0.val, x1.val, x2.val], .apply (.group10 .element_func_decl_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def element_stat_1 (x0 : E .t_stat) : E .t_element :=
  ⟨op {} "element_stat" [x0.val], .apply (.group10 .element_stat_1) (.cons x0.property .nil)⟩
def env_record_decl_1 (x0 : E .t_decl_env_record) : E .t_env_record :=
  ⟨op {} "env_record_decl" [x0.val], .apply (.group10 .env_record_decl_1) (.cons x0.property .nil)⟩
def env_record_object_2 (x0 : E .t_object_loc) (x1 : E .t_bool) : E .t_env_record :=
  ⟨op {} "env_record_object" [x0.val, x1.val], .apply (.group10 .env_record_object_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_access_2 (x0 : E .t_expr) (x1 : E .t_expr) : E .t_expr :=
  ⟨op {} "expr_access" [x0.val, x1.val], .apply (.group10 .expr_access_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_access_1_2 (x0 : E (.reply .t_value)) (x1 : E .t_expr) : E .t_ext_expr :=
  ⟨op {} "expr_access_1" [x0.val, x1.val], .apply (.group10 .expr_access_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_access_2_2 (x0 : E .t_value) (x1 : E (.reply .t_value)) : E .t_ext_expr :=
  ⟨op {} "expr_access_2" [x0.val, x1.val], .apply (.group10 .expr_access_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_access_3_3 (x0 : E .t_value) (x1 : E .t_out) (x2 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "expr_access_3" [x0.val, x1.val, x2.val], .apply (.group10 .expr_access_3_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_access_4_2 (x0 : E .t_value) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_access_4" [x0.val, x1.val], .apply (.group10 .expr_access_4_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_array_1 (x0 : E (.seq (.opt .t_expr))) : E .t_expr :=
  ⟨op {} "expr_array" [x0.val], .apply (.group10 .expr_array_1) (.cons x0.property .nil)⟩
def expr_array_0_2 (x0 : E .t_out) (x1 : E (.seq (.opt .t_expr))) : E .t_ext_expr :=
  ⟨op {} "expr_array_0" [x0.val, x1.val], .apply (.group10 .expr_array_0_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_array_1_2 (x0 : E .t_object_loc) (x1 : E (.seq (.opt .t_expr))) : E .t_ext_expr :=
  ⟨op {} "expr_array_1" [x0.val, x1.val], .apply (.group10 .expr_array_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_array_2_3 (x0 : E .t_object_loc) (x1 : E (.seq (.opt .t_expr))) (x2 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "expr_array_2" [x0.val, x1.val, x2.val], .apply (.group10 .expr_array_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_array_3_3 (x0 : E .t_object_loc) (x1 : E (.seq (.opt .t_expr))) (x2 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "expr_array_3" [x0.val, x1.val, x2.val], .apply (.group10 .expr_array_3_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_array_3_1_4 (x0 : E .t_object_loc) (x1 : E (.reply .t_value)) (x2 : E (.seq (.opt .t_expr))) (x3 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "expr_array_3_1" [x0.val, x1.val, x2.val, x3.val], .apply (.group10 .expr_array_3_1_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def expr_array_3_2_5 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E .t_out) (x3 : E (.seq (.opt .t_expr))) (x4 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "expr_array_3_2" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group10 .expr_array_3_2_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def expr_array_3_3_5 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E (.reply .t_int)) (x3 : E (.seq (.opt .t_expr))) (x4 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "expr_array_3_3" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group10 .expr_array_3_3_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def expr_array_3_4_4 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E .t_out) (x3 : E (.seq (.opt .t_expr))) : E .t_ext_expr :=
  ⟨op {} "expr_array_3_4" [x0.val, x1.val, x2.val, x3.val], .apply (.group10 .expr_array_3_4_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def expr_array_3_5_3 (x0 : E .t_object_loc) (x1 : E .t_out) (x2 : E (.seq (.opt .t_expr))) : E .t_ext_expr :=
  ⟨op {} "expr_array_3_5" [x0.val, x1.val, x2.val], .apply (.group10 .expr_array_3_5_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_array_add_length_3 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_array_add_length" [x0.val, x1.val, x2.val], .apply (.group10 .expr_array_add_length_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_array_add_length_0_2 (x0 : E .t_object_loc) (x1 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "expr_array_add_length_0" [x0.val, x1.val], .apply (.group10 .expr_array_add_length_0_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_array_add_length_1_3 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_array_add_length_1" [x0.val, x1.val, x2.val], .apply (.group10 .expr_array_add_length_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_array_add_length_2_3 (x0 : E .t_object_loc) (x1 : E (.reply .t_int)) (x2 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "expr_array_add_length_2" [x0.val, x1.val, x2.val], .apply (.group10 .expr_array_add_length_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_array_add_length_3_2 (x0 : E .t_object_loc) (x1 : E (.reply .t_int)) : E .t_ext_expr :=
  ⟨op {} "expr_array_add_length_3" [x0.val, x1.val], .apply (.group10 .expr_array_add_length_3_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_array_add_length_4_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_array_add_length_4" [x0.val, x1.val], .apply (.group10 .expr_array_add_length_4_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_assign_3 (x0 : E .t_expr) (x1 : E (.opt .t_binary_op)) (x2 : E .t_expr) : E .t_expr :=
  ⟨op {} "expr_assign" [x0.val, x1.val, x2.val], .apply (.group10 .expr_assign_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_assign_1_3 (x0 : E .t_out) (x1 : E (.opt .t_binary_op)) (x2 : E .t_expr) : E .t_ext_expr :=
  ⟨op {} "expr_assign_1" [x0.val, x1.val, x2.val], .apply (.group10 .expr_assign_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_assign_2_4 (x0 : E .t_res) (x1 : E (.reply .t_value)) (x2 : E .t_binary_op) (x3 : E .t_expr) : E .t_ext_expr :=
  ⟨op {} "expr_assign_2" [x0.val, x1.val, x2.val, x3.val], .apply (.group10 .expr_assign_2_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def expr_assign_3_4 (x0 : E .t_res) (x1 : E .t_value) (x2 : E .t_binary_op) (x3 : E (.reply .t_value)) : E .t_ext_expr :=
  ⟨op {} "expr_assign_3" [x0.val, x1.val, x2.val, x3.val], .apply (.group10 .expr_assign_3_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def expr_assign_3'_2 (x0 : E .t_res) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_assign_3'" [x0.val, x1.val], .apply (.group10 .expr_assign_3'_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_assign_4_2 (x0 : E .t_res) (x1 : E (.reply .t_value)) : E .t_ext_expr :=
  ⟨op {} "expr_assign_4" [x0.val, x1.val], .apply (.group10 .expr_assign_4_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_assign_5_2 (x0 : E .t_value) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_assign_5" [x0.val, x1.val], .apply (.group11 .expr_assign_5_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_binary_op_3 (x0 : E .t_expr) (x1 : E .t_binary_op) (x2 : E .t_expr) : E .t_expr :=
  ⟨op {} "expr_binary_op" [x0.val, x1.val, x2.val], .apply (.group11 .expr_binary_op_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_binary_op_1_3 (x0 : E .t_binary_op) (x1 : E (.reply .t_value)) (x2 : E .t_expr) : E .t_ext_expr :=
  ⟨op {} "expr_binary_op_1" [x0.val, x1.val, x2.val], .apply (.group11 .expr_binary_op_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_binary_op_2_3 (x0 : E .t_binary_op) (x1 : E .t_value) (x2 : E (.reply .t_value)) : E .t_ext_expr :=
  ⟨op {} "expr_binary_op_2" [x0.val, x1.val, x2.val], .apply (.group11 .expr_binary_op_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_binary_op_3_3 (x0 : E .t_binary_op) (x1 : E .t_value) (x2 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "expr_binary_op_3" [x0.val, x1.val, x2.val], .apply (.group11 .expr_binary_op_3_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_binary_op_add_1_1 (x0 : E (.reply (.pair .t_value .t_value))) : E .t_ext_expr :=
  ⟨op {} "expr_binary_op_add_1" [x0.val], .apply (.group11 .expr_binary_op_add_1_1) (.cons x0.property .nil)⟩
def expr_binary_op_add_string_1_1 (x0 : E (.reply (.pair .t_value .t_value))) : E .t_ext_expr :=
  ⟨op {} "expr_binary_op_add_string_1" [x0.val], .apply (.group11 .expr_binary_op_add_string_1_1) (.cons x0.property .nil)⟩
def expr_binary_op_disequal_1_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_binary_op_disequal_1" [x0.val], .apply (.group11 .expr_binary_op_disequal_1_1) (.cons x0.property .nil)⟩
def expr_binary_op_in_1_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_binary_op_in_1" [x0.val, x1.val], .apply (.group11 .expr_binary_op_in_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_bitwise_op_1_3 (x0 : E .t_bits) (x1 : E (.reply .t_int)) (x2 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "expr_bitwise_op_1" [x0.val, x1.val, x2.val], .apply (.group11 .expr_bitwise_op_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_bitwise_op_2_3 (x0 : E .t_bits) (x1 : E .t_int) (x2 : E (.reply .t_int)) : E .t_ext_expr :=
  ⟨op {} "expr_bitwise_op_2" [x0.val, x1.val, x2.val], .apply (.group11 .expr_bitwise_op_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_call_2 (x0 : E .t_expr) (x1 : E (.seq .t_expr)) : E .t_expr :=
  ⟨op {} "expr_call" [x0.val, x1.val], .apply (.group11 .expr_call_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_call_1_3 (x0 : E .t_out) (x1 : E .t_bool) (x2 : E (.seq .t_expr)) : E .t_ext_expr :=
  ⟨op {} "expr_call_1" [x0.val, x1.val, x2.val], .apply (.group11 .expr_call_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_call_2_4 (x0 : E .t_res) (x1 : E .t_bool) (x2 : E (.seq .t_expr)) (x3 : E (.reply .t_value)) : E .t_ext_expr :=
  ⟨op {} "expr_call_2" [x0.val, x1.val, x2.val, x3.val], .apply (.group11 .expr_call_2_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def expr_call_3_4 (x0 : E .t_res) (x1 : E .t_value) (x2 : E .t_bool) (x3 : E (.reply (.seq .t_value))) : E .t_ext_expr :=
  ⟨op {} "expr_call_3" [x0.val, x1.val, x2.val, x3.val], .apply (.group11 .expr_call_3_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def expr_call_4_4 (x0 : E .t_res) (x1 : E .t_object_loc) (x2 : E .t_bool) (x3 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "expr_call_4" [x0.val, x1.val, x2.val, x3.val], .apply (.group11 .expr_call_4_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def expr_call_5_4 (x0 : E .t_object_loc) (x1 : E .t_bool) (x2 : E (.seq .t_value)) (x3 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_call_5" [x0.val, x1.val, x2.val, x3.val], .apply (.group11 .expr_call_5_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def expr_conditional_3 (x0 : E .t_expr) (x1 : E .t_expr) (x2 : E .t_expr) : E .t_expr :=
  ⟨op {} "expr_conditional" [x0.val, x1.val, x2.val], .apply (.group11 .expr_conditional_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_conditional_1_3 (x0 : E (.reply .t_value)) (x1 : E .t_expr) (x2 : E .t_expr) : E .t_ext_expr :=
  ⟨op {} "expr_conditional_1" [x0.val, x1.val, x2.val], .apply (.group11 .expr_conditional_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_conditional_2_1 (x0 : E (.reply .t_value)) : E .t_ext_expr :=
  ⟨op {} "expr_conditional_2" [x0.val], .apply (.group11 .expr_conditional_2_1) (.cons x0.property .nil)⟩
def expr_delete_1_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_delete_1" [x0.val], .apply (.group11 .expr_delete_1_1) (.cons x0.property .nil)⟩
def expr_delete_2_1 (x0 : E .t_ref) : E .t_ext_expr :=
  ⟨op {} "expr_delete_2" [x0.val], .apply (.group11 .expr_delete_2_1) (.cons x0.property .nil)⟩
def expr_delete_3_2 (x0 : E .t_ref) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_delete_3" [x0.val, x1.val], .apply (.group11 .expr_delete_3_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_delete_4_2 (x0 : E .t_ref) (x1 : E .t_env_loc) : E .t_ext_expr :=
  ⟨op {} "expr_delete_4" [x0.val, x1.val], .apply (.group11 .expr_delete_4_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_function_3 (x0 : E (.opt .t_string)) (x1 : E (.seq .t_string)) (x2 : E .t_funcbody) : E .t_expr :=
  ⟨op {} "expr_function" [x0.val, x1.val, x2.val], .apply (.group11 .expr_function_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_function_1_6 (x0 : E .t_string) (x1 : E (.seq .t_string)) (x2 : E .t_funcbody) (x3 : E .t_env_loc) (x4 : E (.seq .t_env_loc)) (x5 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_function_1" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group11 .expr_function_1_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def expr_function_2_3 (x0 : E .t_string) (x1 : E .t_env_loc) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_function_2" [x0.val, x1.val, x2.val], .apply (.group11 .expr_function_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_function_3_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_function_3" [x0.val, x1.val], .apply (.group11 .expr_function_3_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_identifier_1 (x0 : E .t_string) : E .t_expr :=
  ⟨op {} "expr_identifier" [x0.val], .apply (.group11 .expr_identifier_1) (.cons x0.property .nil)⟩
def expr_identifier_1_1 (x0 : E (.reply .t_ref)) : E .t_ext_expr :=
  ⟨op {} "expr_identifier_1" [x0.val], .apply (.group11 .expr_identifier_1_1) (.cons x0.property .nil)⟩
def expr_inequality_op_1_4 (x0 : E .t_bool) (x1 : E .t_bool) (x2 : E .t_value) (x3 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "expr_inequality_op_1" [x0.val, x1.val, x2.val, x3.val], .apply (.group11 .expr_inequality_op_1_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def expr_inequality_op_2_3 (x0 : E .t_bool) (x1 : E .t_bool) (x2 : E (.reply (.pair .t_value .t_value))) : E .t_ext_expr :=
  ⟨op {} "expr_inequality_op_2" [x0.val, x1.val, x2.val], .apply (.group11 .expr_inequality_op_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_lazy_op_1_3 (x0 : E .t_bool) (x1 : E (.reply .t_value)) (x2 : E .t_expr) : E .t_ext_expr :=
  ⟨op {} "expr_lazy_op_1" [x0.val, x1.val, x2.val], .apply (.group12 .expr_lazy_op_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_lazy_op_2_4 (x0 : E .t_bool) (x1 : E .t_value) (x2 : E .t_out) (x3 : E .t_expr) : E .t_ext_expr :=
  ⟨op {} "expr_lazy_op_2" [x0.val, x1.val, x2.val, x3.val], .apply (.group12 .expr_lazy_op_2_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def expr_lazy_op_2_1_1 (x0 : E (.reply .t_value)) : E .t_ext_expr :=
  ⟨op {} "expr_lazy_op_2_1" [x0.val], .apply (.group12 .expr_lazy_op_2_1_1) (.cons x0.property .nil)⟩
def expr_literal_1 (x0 : E .t_literal) : E .t_expr :=
  ⟨op {} "expr_literal" [x0.val], .apply (.group12 .expr_literal_1) (.cons x0.property .nil)⟩
def expr_member_2 (x0 : E .t_expr) (x1 : E .t_string) : E .t_expr :=
  ⟨op {} "expr_member" [x0.val, x1.val], .apply (.group12 .expr_member_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_new_2 (x0 : E .t_expr) (x1 : E (.seq .t_expr)) : E .t_expr :=
  ⟨op {} "expr_new" [x0.val, x1.val], .apply (.group12 .expr_new_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_new_1_2 (x0 : E (.reply .t_value)) (x1 : E (.seq .t_expr)) : E .t_ext_expr :=
  ⟨op {} "expr_new_1" [x0.val, x1.val], .apply (.group12 .expr_new_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_new_2_2 (x0 : E .t_value) (x1 : E (.reply (.seq .t_value))) : E .t_ext_expr :=
  ⟨op {} "expr_new_2" [x0.val, x1.val], .apply (.group12 .expr_new_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_object_1 (x0 : E (.seq (.pair .t_propname .t_propbody))) : E .t_expr :=
  ⟨op {} "expr_object" [x0.val], .apply (.group12 .expr_object_1) (.cons x0.property .nil)⟩
def expr_object_0_2 (x0 : E .t_out) (x1 : E (.seq (.pair .t_propname .t_propbody))) : E .t_ext_expr :=
  ⟨op {} "expr_object_0" [x0.val, x1.val], .apply (.group12 .expr_object_0_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_object_1_2 (x0 : E .t_object_loc) (x1 : E (.seq (.pair .t_propname .t_propbody))) : E .t_ext_expr :=
  ⟨op {} "expr_object_1" [x0.val, x1.val], .apply (.group12 .expr_object_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_object_2_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_propbody) (x3 : E (.seq (.pair .t_propname .t_propbody))) : E .t_ext_expr :=
  ⟨op {} "expr_object_2" [x0.val, x1.val, x2.val, x3.val], .apply (.group12 .expr_object_2_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def expr_object_3_get_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_out) (x3 : E (.seq (.pair .t_propname .t_propbody))) : E .t_ext_expr :=
  ⟨op {} "expr_object_3_get" [x0.val, x1.val, x2.val, x3.val], .apply (.group12 .expr_object_3_get_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def expr_object_3_set_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_out) (x3 : E (.seq (.pair .t_propname .t_propbody))) : E .t_ext_expr :=
  ⟨op {} "expr_object_3_set" [x0.val, x1.val, x2.val, x3.val], .apply (.group12 .expr_object_3_set_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def expr_object_3_val_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.reply .t_value)) (x3 : E (.seq (.pair .t_propname .t_propbody))) : E .t_ext_expr :=
  ⟨op {} "expr_object_3_val" [x0.val, x1.val, x2.val, x3.val], .apply (.group12 .expr_object_3_val_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def expr_object_4_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E (.seq (.pair .t_propname .t_propbody))) : E .t_ext_expr :=
  ⟨op {} "expr_object_4" [x0.val, x1.val, x2.val, x3.val], .apply (.group12 .expr_object_4_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def expr_object_5_3 (x0 : E .t_object_loc) (x1 : E (.seq (.pair .t_propname .t_propbody))) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_object_5" [x0.val, x1.val, x2.val], .apply (.group12 .expr_object_5_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_prepost_1_2 (x0 : E .t_unary_op) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_prepost_1" [x0.val, x1.val], .apply (.group12 .expr_prepost_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_prepost_2_3 (x0 : E .t_unary_op) (x1 : E .t_res) (x2 : E (.reply .t_value)) : E .t_ext_expr :=
  ⟨op {} "expr_prepost_2" [x0.val, x1.val, x2.val], .apply (.group12 .expr_prepost_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_prepost_3_3 (x0 : E .t_unary_op) (x1 : E .t_res) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_prepost_3" [x0.val, x1.val, x2.val], .apply (.group12 .expr_prepost_3_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_prepost_4_2 (x0 : E .t_value) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_prepost_4" [x0.val, x1.val], .apply (.group12 .expr_prepost_4_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_puremath_op_1_2 (x0 : E .t_math) (x1 : E (.reply (.pair .t_value .t_value))) : E .t_ext_expr :=
  ⟨op {} "expr_puremath_op_1" [x0.val, x1.val], .apply (.group12 .expr_puremath_op_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_shift_op_1_3 (x0 : E .t_bits) (x1 : E (.reply .t_int)) (x2 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "expr_shift_op_1" [x0.val, x1.val, x2.val], .apply (.group12 .expr_shift_op_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_shift_op_2_3 (x0 : E .t_bits) (x1 : E .t_int) (x2 : E (.reply .t_int)) : E .t_ext_expr :=
  ⟨op {} "expr_shift_op_2" [x0.val, x1.val, x2.val], .apply (.group12 .expr_shift_op_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def expr_this_0 : E .t_expr :=
  ⟨op {} "expr_this" [], .apply (.group12 .expr_this_0) .nil⟩
def expr_typeof_1_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_typeof_1" [x0.val], .apply (.group12 .expr_typeof_1_1) (.cons x0.property .nil)⟩
def expr_typeof_2_1 (x0 : E (.reply .t_value)) : E .t_ext_expr :=
  ⟨op {} "expr_typeof_2" [x0.val], .apply (.group12 .expr_typeof_2_1) (.cons x0.property .nil)⟩
def expr_unary_op_2 (x0 : E .t_unary_op) (x1 : E .t_expr) : E .t_expr :=
  ⟨op {} "expr_unary_op" [x0.val, x1.val], .apply (.group12 .expr_unary_op_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_unary_op_1_2 (x0 : E .t_unary_op) (x1 : E (.reply .t_value)) : E .t_ext_expr :=
  ⟨op {} "expr_unary_op_1" [x0.val, x1.val], .apply (.group12 .expr_unary_op_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_unary_op_2_2 (x0 : E .t_unary_op) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "expr_unary_op_2" [x0.val, x1.val], .apply (.group12 .expr_unary_op_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def expr_unary_op_bitwise_not_1_1 (x0 : E (.reply .t_int)) : E .t_ext_expr :=
  ⟨op {} "expr_unary_op_bitwise_not_1" [x0.val], .apply (.group12 .expr_unary_op_bitwise_not_1_1) (.cons x0.property .nil)⟩
def expr_unary_op_neg_1_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_unary_op_neg_1" [x0.val], .apply (.group12 .expr_unary_op_neg_1_1) (.cons x0.property .nil)⟩
def expr_unary_op_not_1_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "expr_unary_op_not_1" [x0.val], .apply (.group13 .expr_unary_op_not_1_1) (.cons x0.property .nil)⟩
def full_descriptor_some_1 (x0 : E .t_attributes) : E .t_full_descriptor :=
  ⟨op {} "full_descriptor_some" [x0.val], .apply (.group13 .full_descriptor_some_1) (.cons x0.property .nil)⟩
def full_descriptor_undef_0 : E .t_full_descriptor :=
  ⟨op {} "full_descriptor_undef" [], .apply (.group13 .full_descriptor_undef_0) .nil⟩
def funcbody_intro_2 (x0 : E .t_prog) (x1 : E .t_string) : E .t_funcbody :=
  ⟨op {} "funcbody_intro" [x0.val, x1.val], .apply (.group13 .funcbody_intro_2) (.cons x0.property (.cons x1.property .nil))⟩
def javascript_1_2 (x0 : E .t_out) (x1 : E .t_prog) : E .t_ext_prog :=
  ⟨op {} "javascript_1" [x0.val, x1.val], .apply (.group13 .javascript_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def label_string_1 (x0 : E .t_string) : E .t_label :=
  ⟨op {} "label_string" [x0.val], .apply (.group13 .label_string_1) (.cons x0.property .nil)⟩
def literal_string_1 (x0 : E .t_string) : E .t_literal :=
  ⟨op {} "literal_string" [x0.val], .apply (.group13 .literal_string_1) (.cons x0.property .nil)⟩
def mutability_deletable_0 : E .t_mutability :=
  ⟨op {} "mutability_deletable" [], .apply (.group13 .mutability_deletable_0) .nil⟩
def mutability_immutable_0 : E .t_mutability :=
  ⟨op {} "mutability_immutable" [], .apply (.group13 .mutability_immutable_0) .nil⟩
def mutability_uninitialized_immutable_0 : E .t_mutability :=
  ⟨op {} "mutability_uninitialized_immutable" [], .apply (.group13 .mutability_uninitialized_immutable_0) .nil⟩
def native_error_range_0 : E .t_native_error :=
  ⟨op {} "native_error_range" [], .apply (.group13 .native_error_range_0) .nil⟩
def native_error_ref_0 : E .t_native_error :=
  ⟨op {} "native_error_ref" [], .apply (.group13 .native_error_ref_0) .nil⟩
def native_error_syntax_0 : E .t_native_error :=
  ⟨op {} "native_error_syntax" [], .apply (.group13 .native_error_syntax_0) .nil⟩
def native_error_type_0 : E .t_native_error :=
  ⟨op {} "native_error_type" [], .apply (.group13 .native_error_type_0) .nil⟩
def out_ter_2 (x0 : E .t_state) (x1 : E .t_res) : E .t_out :=
  ⟨op {} "out_ter" [x0.val, x1.val], .apply (.group13 .out_ter_2) (.cons x0.property (.cons x1.property .nil))⟩
def prealloc_array_0 : E .t_prealloc :=
  ⟨op {} "prealloc_array" [], .apply (.group13 .prealloc_array_0) .nil⟩
def prealloc_array_is_array_0 : E .t_prealloc :=
  ⟨op {} "prealloc_array_is_array" [], .apply (.group13 .prealloc_array_is_array_0) .nil⟩
def prealloc_array_proto_0 : E .t_prealloc :=
  ⟨op {} "prealloc_array_proto" [], .apply (.group13 .prealloc_array_proto_0) .nil⟩
def prealloc_array_proto_join_0 : E .t_prealloc :=
  ⟨op {} "prealloc_array_proto_join" [], .apply (.group13 .prealloc_array_proto_join_0) .nil⟩
def prealloc_array_proto_pop_0 : E .t_prealloc :=
  ⟨op {} "prealloc_array_proto_pop" [], .apply (.group13 .prealloc_array_proto_pop_0) .nil⟩
def prealloc_array_proto_push_0 : E .t_prealloc :=
  ⟨op {} "prealloc_array_proto_push" [], .apply (.group13 .prealloc_array_proto_push_0) .nil⟩
def prealloc_array_proto_to_string_0 : E .t_prealloc :=
  ⟨op {} "prealloc_array_proto_to_string" [], .apply (.group13 .prealloc_array_proto_to_string_0) .nil⟩
def prealloc_bool_0 : E .t_prealloc :=
  ⟨op {} "prealloc_bool" [], .apply (.group13 .prealloc_bool_0) .nil⟩
def prealloc_bool_proto_0 : E .t_prealloc :=
  ⟨op {} "prealloc_bool_proto" [], .apply (.group13 .prealloc_bool_proto_0) .nil⟩
def prealloc_bool_proto_to_string_0 : E .t_prealloc :=
  ⟨op {} "prealloc_bool_proto_to_string" [], .apply (.group13 .prealloc_bool_proto_to_string_0) .nil⟩
def prealloc_bool_proto_value_of_0 : E .t_prealloc :=
  ⟨op {} "prealloc_bool_proto_value_of" [], .apply (.group13 .prealloc_bool_proto_value_of_0) .nil⟩
def prealloc_error_0 : E .t_prealloc :=
  ⟨op {} "prealloc_error" [], .apply (.group13 .prealloc_error_0) .nil⟩
def prealloc_error_proto_0 : E .t_prealloc :=
  ⟨op {} "prealloc_error_proto" [], .apply (.group13 .prealloc_error_proto_0) .nil⟩
def prealloc_error_proto_to_string_0 : E .t_prealloc :=
  ⟨op {} "prealloc_error_proto_to_string" [], .apply (.group13 .prealloc_error_proto_to_string_0) .nil⟩
def prealloc_function_proto_0 : E .t_prealloc :=
  ⟨op {} "prealloc_function_proto" [], .apply (.group13 .prealloc_function_proto_0) .nil⟩
def prealloc_function_proto_apply_0 : E .t_prealloc :=
  ⟨op {} "prealloc_function_proto_apply" [], .apply (.group13 .prealloc_function_proto_apply_0) .nil⟩
def prealloc_function_proto_bind_0 : E .t_prealloc :=
  ⟨op {} "prealloc_function_proto_bind" [], .apply (.group13 .prealloc_function_proto_bind_0) .nil⟩
def prealloc_function_proto_call_0 : E .t_prealloc :=
  ⟨op {} "prealloc_function_proto_call" [], .apply (.group14 .prealloc_function_proto_call_0) .nil⟩
def prealloc_function_proto_to_string_0 : E .t_prealloc :=
  ⟨op {} "prealloc_function_proto_to_string" [], .apply (.group14 .prealloc_function_proto_to_string_0) .nil⟩
def prealloc_global_0 : E .t_prealloc :=
  ⟨op {} "prealloc_global" [], .apply (.group14 .prealloc_global_0) .nil⟩
def prealloc_global_eval_0 : E .t_prealloc :=
  ⟨op {} "prealloc_global_eval" [], .apply (.group14 .prealloc_global_eval_0) .nil⟩
def prealloc_global_is_finite_0 : E .t_prealloc :=
  ⟨op {} "prealloc_global_is_finite" [], .apply (.group14 .prealloc_global_is_finite_0) .nil⟩
def prealloc_global_is_nan_0 : E .t_prealloc :=
  ⟨op {} "prealloc_global_is_nan" [], .apply (.group14 .prealloc_global_is_nan_0) .nil⟩
def prealloc_native_error_1 (x0 : E .t_native_error) : E .t_prealloc :=
  ⟨op {} "prealloc_native_error" [x0.val], .apply (.group14 .prealloc_native_error_1) (.cons x0.property .nil)⟩
def prealloc_native_error_proto_1 (x0 : E .t_native_error) : E .t_prealloc :=
  ⟨op {} "prealloc_native_error_proto" [x0.val], .apply (.group14 .prealloc_native_error_proto_1) (.cons x0.property .nil)⟩
def prealloc_number_0 : E .t_prealloc :=
  ⟨op {} "prealloc_number" [], .apply (.group14 .prealloc_number_0) .nil⟩
def prealloc_number_proto_0 : E .t_prealloc :=
  ⟨op {} "prealloc_number_proto" [], .apply (.group14 .prealloc_number_proto_0) .nil⟩
def prealloc_number_proto_value_of_0 : E .t_prealloc :=
  ⟨op {} "prealloc_number_proto_value_of" [], .apply (.group14 .prealloc_number_proto_value_of_0) .nil⟩
def prealloc_object_0 : E .t_prealloc :=
  ⟨op {} "prealloc_object" [], .apply (.group14 .prealloc_object_0) .nil⟩
def prealloc_object_create_0 : E .t_prealloc :=
  ⟨op {} "prealloc_object_create" [], .apply (.group14 .prealloc_object_create_0) .nil⟩
def prealloc_object_define_prop_0 : E .t_prealloc :=
  ⟨op {} "prealloc_object_define_prop" [], .apply (.group14 .prealloc_object_define_prop_0) .nil⟩
def prealloc_object_define_props_0 : E .t_prealloc :=
  ⟨op {} "prealloc_object_define_props" [], .apply (.group14 .prealloc_object_define_props_0) .nil⟩
def prealloc_object_freeze_0 : E .t_prealloc :=
  ⟨op {} "prealloc_object_freeze" [], .apply (.group14 .prealloc_object_freeze_0) .nil⟩
def prealloc_object_get_own_prop_descriptor_0 : E .t_prealloc :=
  ⟨op {} "prealloc_object_get_own_prop_descriptor" [], .apply (.group14 .prealloc_object_get_own_prop_descriptor_0) .nil⟩
def prealloc_object_get_proto_of_0 : E .t_prealloc :=
  ⟨op {} "prealloc_object_get_proto_of" [], .apply (.group14 .prealloc_object_get_proto_of_0) .nil⟩
def prealloc_object_is_extensible_0 : E .t_prealloc :=
  ⟨op {} "prealloc_object_is_extensible" [], .apply (.group14 .prealloc_object_is_extensible_0) .nil⟩
def prealloc_object_is_frozen_0 : E .t_prealloc :=
  ⟨op {} "prealloc_object_is_frozen" [], .apply (.group14 .prealloc_object_is_frozen_0) .nil⟩
def prealloc_object_is_sealed_0 : E .t_prealloc :=
  ⟨op {} "prealloc_object_is_sealed" [], .apply (.group14 .prealloc_object_is_sealed_0) .nil⟩
def prealloc_object_prevent_extensions_0 : E .t_prealloc :=
  ⟨op {} "prealloc_object_prevent_extensions" [], .apply (.group14 .prealloc_object_prevent_extensions_0) .nil⟩
def prealloc_object_proto_0 : E .t_prealloc :=
  ⟨op {} "prealloc_object_proto" [], .apply (.group14 .prealloc_object_proto_0) .nil⟩
def prealloc_object_proto_has_own_prop_0 : E .t_prealloc :=
  ⟨op {} "prealloc_object_proto_has_own_prop" [], .apply (.group14 .prealloc_object_proto_has_own_prop_0) .nil⟩
def prealloc_object_proto_is_prototype_of_0 : E .t_prealloc :=
  ⟨op {} "prealloc_object_proto_is_prototype_of" [], .apply (.group14 .prealloc_object_proto_is_prototype_of_0) .nil⟩
def prealloc_object_proto_prop_is_enumerable_0 : E .t_prealloc :=
  ⟨op {} "prealloc_object_proto_prop_is_enumerable" [], .apply (.group14 .prealloc_object_proto_prop_is_enumerable_0) .nil⟩
def prealloc_object_proto_to_string_0 : E .t_prealloc :=
  ⟨op {} "prealloc_object_proto_to_string" [], .apply (.group14 .prealloc_object_proto_to_string_0) .nil⟩
def prealloc_object_proto_value_of_0 : E .t_prealloc :=
  ⟨op {} "prealloc_object_proto_value_of" [], .apply (.group14 .prealloc_object_proto_value_of_0) .nil⟩
def prealloc_object_seal_0 : E .t_prealloc :=
  ⟨op {} "prealloc_object_seal" [], .apply (.group14 .prealloc_object_seal_0) .nil⟩
def prealloc_string_0 : E .t_prealloc :=
  ⟨op {} "prealloc_string" [], .apply (.group14 .prealloc_string_0) .nil⟩
def prealloc_string_proto_0 : E .t_prealloc :=
  ⟨op {} "prealloc_string_proto" [], .apply (.group14 .prealloc_string_proto_0) .nil⟩
def prealloc_string_proto_to_string_0 : E .t_prealloc :=
  ⟨op {} "prealloc_string_proto_to_string" [], .apply (.group14 .prealloc_string_proto_to_string_0) .nil⟩
def prealloc_string_proto_value_of_0 : E .t_prealloc :=
  ⟨op {} "prealloc_string_proto_value_of" [], .apply (.group15 .prealloc_string_proto_value_of_0) .nil⟩
def prealloc_throw_type_error_0 : E .t_prealloc :=
  ⟨op {} "prealloc_throw_type_error" [], .apply (.group15 .prealloc_throw_type_error_0) .nil⟩
def preftype_number_0 : E .t_preftype :=
  ⟨op {} "preftype_number" [], .apply (.group15 .preftype_number_0) .nil⟩
def preftype_string_0 : E .t_preftype :=
  ⟨op {} "preftype_string" [], .apply (.group15 .preftype_string_0) .nil⟩
def prim_bool_1 (x0 : E .t_bool) : E .t_prim :=
  ⟨op {} "prim_bool" [x0.val], .apply (.group15 .prim_bool_1) (.cons x0.property .nil)⟩
def prim_null_0 : E .t_prim :=
  ⟨op {} "prim_null" [], .apply (.group15 .prim_null_0) .nil⟩
def prim_number_1 (x0 : E .t_number) : E .t_prim :=
  ⟨op {} "prim_number" [x0.val], .apply (.group15 .prim_number_1) (.cons x0.property .nil)⟩
def prim_string_1 (x0 : E .t_string) : E .t_prim :=
  ⟨op {} "prim_string" [x0.val], .apply (.group15 .prim_string_1) (.cons x0.property .nil)⟩
def prim_undef_0 : E .t_prim :=
  ⟨op {} "prim_undef" [], .apply (.group15 .prim_undef_0) .nil⟩
def prog_1_2 (x0 : E .t_out) (x1 : E .t_element) : E .t_ext_prog :=
  ⟨op {} "prog_1" [x0.val, x1.val], .apply (.group15 .prog_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def prog_2_2 (x0 : E .t_resvalue) (x1 : E .t_out) : E .t_ext_prog :=
  ⟨op {} "prog_2" [x0.val, x1.val], .apply (.group15 .prog_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def prog_intro_2 (x0 : E .t_bool) (x1 : E (.seq .t_element)) : E .t_prog :=
  ⟨op {} "prog_intro" [x0.val, x1.val], .apply (.group15 .prog_intro_2) (.cons x0.property (.cons x1.property .nil))⟩
def propbody_get_1 (x0 : E .t_funcbody) : E .t_propbody :=
  ⟨op {} "propbody_get" [x0.val], .apply (.group15 .propbody_get_1) (.cons x0.property .nil)⟩
def propbody_set_2 (x0 : E (.seq .t_string)) (x1 : E .t_funcbody) : E .t_propbody :=
  ⟨op {} "propbody_set" [x0.val, x1.val], .apply (.group15 .propbody_set_2) (.cons x0.property (.cons x1.property .nil))⟩
def propbody_val_1 (x0 : E .t_expr) : E .t_propbody :=
  ⟨op {} "propbody_val" [x0.val], .apply (.group15 .propbody_val_1) (.cons x0.property .nil)⟩
def ref_base_type_env_loc_1 (x0 : E .t_env_loc) : E .t_ref_base_type :=
  ⟨op {} "ref_base_type_env_loc" [x0.val], .apply (.group15 .ref_base_type_env_loc_1) (.cons x0.property .nil)⟩
def ref_base_type_value_1 (x0 : E .t_value) : E .t_ref_base_type :=
  ⟨op {} "ref_base_type_value" [x0.val], .apply (.group15 .ref_base_type_value_1) (.cons x0.property .nil)⟩
def restype_break_0 : E .t_restype :=
  ⟨op {} "restype_break" [], .apply (.group15 .restype_break_0) .nil⟩
def restype_continue_0 : E .t_restype :=
  ⟨op {} "restype_continue" [], .apply (.group15 .restype_continue_0) .nil⟩
def restype_normal_0 : E .t_restype :=
  ⟨op {} "restype_normal" [], .apply (.group15 .restype_normal_0) .nil⟩
def restype_throw_0 : E .t_restype :=
  ⟨op {} "restype_throw" [], .apply (.group15 .restype_throw_0) .nil⟩
def resvalue_empty_0 : E .t_resvalue :=
  ⟨op {} "resvalue_empty" [], .apply (.group15 .resvalue_empty_0) .nil⟩
def resvalue_ref_1 (x0 : E .t_ref) : E .t_resvalue :=
  ⟨op {} "resvalue_ref" [x0.val], .apply (.group15 .resvalue_ref_1) (.cons x0.property .nil)⟩
def resvalue_value_1 (x0 : E .t_value) : E .t_resvalue :=
  ⟨op {} "resvalue_value" [x0.val], .apply (.group15 .resvalue_value_1) (.cons x0.property .nil)⟩
def spec_args_obj_define_own_prop_1_6 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_object_loc) (x5 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_args_obj_define_own_prop_1" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group15 .spec_args_obj_define_own_prop_1_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_args_obj_define_own_prop_2_7 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_object_loc) (x5 : E .t_full_descriptor) (x6 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_args_obj_define_own_prop_2" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val], .apply (.group15 .spec_args_obj_define_own_prop_2_7) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property .nil)))))))⟩
def spec_args_obj_define_own_prop_3_6 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_object_loc) (x5 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_args_obj_define_own_prop_3" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group15 .spec_args_obj_define_own_prop_3_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_args_obj_define_own_prop_4_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_object_loc) : E .t_ext_expr :=
  ⟨op {} "spec_args_obj_define_own_prop_4" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group15 .spec_args_obj_define_own_prop_4_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_args_obj_define_own_prop_5_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_args_obj_define_own_prop_5" [x0.val], .apply (.group15 .spec_args_obj_define_own_prop_5_1) (.cons x0.property .nil)⟩
def spec_args_obj_define_own_prop_6_0 : E .t_ext_expr :=
  ⟨op {} "spec_args_obj_define_own_prop_6" [], .apply (.group15 .spec_args_obj_define_own_prop_6_0) .nil⟩
def spec_args_obj_delete_1_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_bool) (x3 : E .t_object_loc) (x4 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_args_obj_delete_1" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group15 .spec_args_obj_delete_1_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_args_obj_delete_2_6 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_bool) (x3 : E .t_object_loc) (x4 : E .t_full_descriptor) (x5 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_args_obj_delete_2" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group15 .spec_args_obj_delete_2_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_args_obj_delete_3_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_args_obj_delete_3" [x0.val], .apply (.group16 .spec_args_obj_delete_3_1) (.cons x0.property .nil)⟩
def spec_args_obj_delete_4_1 (x0 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_args_obj_delete_4" [x0.val], .apply (.group16 .spec_args_obj_delete_4_1) (.cons x0.property .nil)⟩
def spec_args_obj_get_1_5 (x0 : E .t_value) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E .t_object_loc) (x4 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_args_obj_get_1" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group16 .spec_args_obj_get_1_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_args_obj_get_own_prop_1_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.reply .t_full_descriptor)) : E (.request .t_full_descriptor) :=
  ⟨op {} "spec_args_obj_get_own_prop_1" [x0.val, x1.val, x2.val], .apply (.group16 .spec_args_obj_get_own_prop_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_args_obj_get_own_prop_2_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_object_loc) (x3 : E .t_full_descriptor) (x4 : E (.reply .t_full_descriptor)) : E (.request .t_full_descriptor) :=
  ⟨op {} "spec_args_obj_get_own_prop_2" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group16 .spec_args_obj_get_own_prop_2_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_args_obj_get_own_prop_3_2 (x0 : E .t_full_descriptor) (x1 : E .t_out) : E (.request .t_full_descriptor) :=
  ⟨op {} "spec_args_obj_get_own_prop_3" [x0.val, x1.val], .apply (.group16 .spec_args_obj_get_own_prop_3_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_args_obj_get_own_prop_4_1 (x0 : E .t_full_descriptor) : E (.request .t_full_descriptor) :=
  ⟨op {} "spec_args_obj_get_own_prop_4" [x0.val], .apply (.group16 .spec_args_obj_get_own_prop_4_1) (.cons x0.property .nil)⟩
def spec_arguments_object_map_5 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_arguments_object_map" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group16 .spec_arguments_object_map_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_arguments_object_map_1_6 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) (x5 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_arguments_object_map_1" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group16 .spec_arguments_object_map_1_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_arguments_object_map_2_8 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) (x5 : E .t_object_loc) (x6 : E (.seq .t_string)) (x7 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "spec_arguments_object_map_2" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val], .apply (.group16 .spec_arguments_object_map_2_8) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property (.cons x7.property .nil))))))))⟩
def spec_arguments_object_map_3_9 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) (x5 : E .t_object_loc) (x6 : E (.seq .t_string)) (x7 : E .t_int) (x8 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_arguments_object_map_3" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val, x8.val], .apply (.group16 .spec_arguments_object_map_3_9) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property (.cons x7.property (.cons x8.property .nil)))))))))⟩
def spec_arguments_object_map_4_9 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) (x5 : E .t_object_loc) (x6 : E (.seq .t_string)) (x7 : E .t_int) (x8 : E .t_string) : E .t_ext_expr :=
  ⟨op {} "spec_arguments_object_map_4" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val, x8.val], .apply (.group16 .spec_arguments_object_map_4_9) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property (.cons x7.property (.cons x8.property .nil)))))))))⟩
def spec_arguments_object_map_5_10 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) (x5 : E .t_object_loc) (x6 : E (.seq .t_string)) (x7 : E .t_int) (x8 : E .t_string) (x9 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_arguments_object_map_5" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val, x8.val, x9.val], .apply (.group16 .spec_arguments_object_map_5_10) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property (.cons x7.property (.cons x8.property (.cons x9.property .nil))))))))))⟩
def spec_arguments_object_map_6_10 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) (x5 : E .t_object_loc) (x6 : E (.seq .t_string)) (x7 : E .t_int) (x8 : E .t_object_loc) (x9 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_arguments_object_map_6" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val, x8.val, x9.val], .apply (.group16 .spec_arguments_object_map_6_10) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property (.cons x7.property (.cons x8.property (.cons x9.property .nil))))))))))⟩
def spec_arguments_object_map_7_9 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) (x5 : E .t_object_loc) (x6 : E (.seq .t_string)) (x7 : E .t_int) (x8 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_arguments_object_map_7" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val, x8.val], .apply (.group16 .spec_arguments_object_map_7_9) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property (.cons x7.property (.cons x8.property .nil)))))))))⟩
def spec_arguments_object_map_8_3 (x0 : E .t_object_loc) (x1 : E .t_object_loc) (x2 : E (.seq .t_string)) : E .t_ext_expr :=
  ⟨op {} "spec_arguments_object_map_8" [x0.val, x1.val, x2.val], .apply (.group16 .spec_arguments_object_map_8_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_binding_inst_4 (x0 : E .t_codetype) (x1 : E (.opt .t_object_loc)) (x2 : E .t_prog) (x3 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst" [x0.val, x1.val, x2.val, x3.val], .apply (.group16 .spec_binding_inst_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_binding_inst_1_5 (x0 : E .t_codetype) (x1 : E (.opt .t_object_loc)) (x2 : E .t_prog) (x3 : E (.seq .t_value)) (x4 : E .t_env_loc) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_1" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group16 .spec_binding_inst_1_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_binding_inst_2_7 (x0 : E .t_codetype) (x1 : E .t_object_loc) (x2 : E .t_prog) (x3 : E (.seq .t_string)) (x4 : E (.seq .t_value)) (x5 : E .t_env_loc) (x6 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_2" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val], .apply (.group16 .spec_binding_inst_2_7) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property .nil)))))))⟩
def spec_binding_inst_3_6 (x0 : E .t_codetype) (x1 : E (.opt .t_object_loc)) (x2 : E .t_prog) (x3 : E (.seq .t_string)) (x4 : E (.seq .t_value)) (x5 : E .t_env_loc) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_3" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group16 .spec_binding_inst_3_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_binding_inst_4_8 (x0 : E .t_codetype) (x1 : E (.opt .t_object_loc)) (x2 : E .t_prog) (x3 : E (.seq .t_string)) (x4 : E (.seq .t_value)) (x5 : E .t_bool) (x6 : E .t_env_loc) (x7 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_4" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val], .apply (.group16 .spec_binding_inst_4_8) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property (.cons x7.property .nil))))))))⟩
def spec_binding_inst_5_7 (x0 : E .t_codetype) (x1 : E (.opt .t_object_loc)) (x2 : E .t_prog) (x3 : E (.seq .t_string)) (x4 : E (.seq .t_value)) (x5 : E .t_bool) (x6 : E .t_env_loc) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_5" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val], .apply (.group16 .spec_binding_inst_5_7) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property .nil)))))))⟩
def spec_binding_inst_6_8 (x0 : E .t_codetype) (x1 : E (.opt .t_object_loc)) (x2 : E .t_prog) (x3 : E (.seq .t_string)) (x4 : E (.seq .t_value)) (x5 : E .t_bool) (x6 : E .t_env_loc) (x7 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_6" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val], .apply (.group16 .spec_binding_inst_6_8) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property (.cons x7.property .nil))))))))⟩
def spec_binding_inst_7_4 (x0 : E .t_prog) (x1 : E .t_bool) (x2 : E .t_env_loc) (x3 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_7" [x0.val, x1.val, x2.val, x3.val], .apply (.group16 .spec_binding_inst_7_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_binding_inst_8_3 (x0 : E .t_prog) (x1 : E .t_bool) (x2 : E .t_env_loc) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_8" [x0.val, x1.val, x2.val], .apply (.group16 .spec_binding_inst_8_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_binding_inst_arg_obj_5 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E .t_env_loc) (x4 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_arg_obj" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group16 .spec_binding_inst_arg_obj_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_binding_inst_arg_obj_1_3 (x0 : E .t_env_loc) (x1 : E .t_bool) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_arg_obj_1" [x0.val, x1.val, x2.val], .apply (.group16 .spec_binding_inst_arg_obj_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_binding_inst_arg_obj_2_3 (x0 : E .t_env_loc) (x1 : E .t_object_loc) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_arg_obj_2" [x0.val, x1.val, x2.val], .apply (.group16 .spec_binding_inst_arg_obj_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_binding_inst_formal_params_4 (x0 : E (.seq .t_value)) (x1 : E .t_env_loc) (x2 : E (.seq .t_string)) (x3 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_formal_params" [x0.val, x1.val, x2.val, x3.val], .apply (.group16 .spec_binding_inst_formal_params_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_binding_inst_formal_params_1_7 (x0 : E (.seq .t_value)) (x1 : E .t_env_loc) (x2 : E .t_string) (x3 : E (.seq .t_string)) (x4 : E .t_bool) (x5 : E .t_value) (x6 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_formal_params_1" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val], .apply (.group16 .spec_binding_inst_formal_params_1_7) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property .nil)))))))⟩
def spec_binding_inst_formal_params_2_7 (x0 : E (.seq .t_value)) (x1 : E .t_env_loc) (x2 : E .t_string) (x3 : E (.seq .t_string)) (x4 : E .t_bool) (x5 : E .t_value) (x6 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_formal_params_2" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val], .apply (.group16 .spec_binding_inst_formal_params_2_7) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property .nil)))))))⟩
def spec_binding_inst_formal_params_3_6 (x0 : E (.seq .t_value)) (x1 : E .t_env_loc) (x2 : E .t_string) (x3 : E (.seq .t_string)) (x4 : E .t_bool) (x5 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_formal_params_3" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group16 .spec_binding_inst_formal_params_3_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_binding_inst_formal_params_4_5 (x0 : E (.seq .t_value)) (x1 : E .t_env_loc) (x2 : E (.seq .t_string)) (x3 : E .t_bool) (x4 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_formal_params_4" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group17 .spec_binding_inst_formal_params_4_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_binding_inst_function_decls_4 (x0 : E .t_env_loc) (x1 : E (.seq .t_funcdecl)) (x2 : E .t_bool) (x3 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_function_decls" [x0.val, x1.val, x2.val, x3.val], .apply (.group17 .spec_binding_inst_function_decls_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_binding_inst_function_decls_1_6 (x0 : E .t_env_loc) (x1 : E .t_funcdecl) (x2 : E (.seq .t_funcdecl)) (x3 : E .t_bool) (x4 : E .t_bool) (x5 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_function_decls_1" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group17 .spec_binding_inst_function_decls_1_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_binding_inst_function_decls_2_7 (x0 : E .t_env_loc) (x1 : E .t_funcdecl) (x2 : E (.seq .t_funcdecl)) (x3 : E .t_bool) (x4 : E .t_object_loc) (x5 : E .t_bool) (x6 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_function_decls_2" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val], .apply (.group17 .spec_binding_inst_function_decls_2_7) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property .nil)))))))⟩
def spec_binding_inst_function_decls_3_6 (x0 : E .t_funcdecl) (x1 : E (.seq .t_funcdecl)) (x2 : E .t_bool) (x3 : E .t_object_loc) (x4 : E .t_bool) (x5 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_function_decls_3" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group17 .spec_binding_inst_function_decls_3_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_binding_inst_function_decls_3a_6 (x0 : E .t_funcdecl) (x1 : E (.seq .t_funcdecl)) (x2 : E .t_bool) (x3 : E .t_object_loc) (x4 : E .t_bool) (x5 : E .t_full_descriptor) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_function_decls_3a" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group17 .spec_binding_inst_function_decls_3a_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_binding_inst_function_decls_4_7 (x0 : E .t_env_loc) (x1 : E .t_funcdecl) (x2 : E (.seq .t_funcdecl)) (x3 : E .t_bool) (x4 : E .t_object_loc) (x5 : E .t_bool) (x6 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_function_decls_4" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val], .apply (.group17 .spec_binding_inst_function_decls_4_7) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property .nil)))))))⟩
def spec_binding_inst_function_decls_5_6 (x0 : E .t_env_loc) (x1 : E .t_funcdecl) (x2 : E (.seq .t_funcdecl)) (x3 : E .t_bool) (x4 : E .t_object_loc) (x5 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_function_decls_5" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group17 .spec_binding_inst_function_decls_5_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_binding_inst_function_decls_6_5 (x0 : E .t_env_loc) (x1 : E (.seq .t_funcdecl)) (x2 : E .t_bool) (x3 : E .t_bool) (x4 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_function_decls_6" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group17 .spec_binding_inst_function_decls_6_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_binding_inst_var_decls_4 (x0 : E .t_env_loc) (x1 : E (.seq .t_string)) (x2 : E .t_bool) (x3 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_var_decls" [x0.val, x1.val, x2.val, x3.val], .apply (.group17 .spec_binding_inst_var_decls_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_binding_inst_var_decls_1_6 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E (.seq .t_string)) (x3 : E .t_bool) (x4 : E .t_bool) (x5 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_var_decls_1" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group17 .spec_binding_inst_var_decls_1_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_binding_inst_var_decls_2_5 (x0 : E .t_env_loc) (x1 : E (.seq .t_string)) (x2 : E .t_bool) (x3 : E .t_bool) (x4 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_binding_inst_var_decls_2" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group17 .spec_binding_inst_var_decls_2_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_build_error_2 (x0 : E .t_value) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_build_error" [x0.val, x1.val], .apply (.group17 .spec_build_error_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_build_error_1_2 (x0 : E .t_object_loc) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_build_error_1" [x0.val, x1.val], .apply (.group17 .spec_build_error_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_build_error_2_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_build_error_2" [x0.val, x1.val], .apply (.group17 .spec_build_error_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_3 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "spec_call" [x0.val, x1.val, x2.val], .apply (.group17 .spec_call_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_1_4 (x0 : E .t_call) (x1 : E .t_object_loc) (x2 : E .t_value) (x3 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "spec_call_1" [x0.val, x1.val, x2.val, x3.val], .apply (.group17 .spec_call_1_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_call_array_is_array_1_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_is_array_1" [x0.val], .apply (.group17 .spec_call_array_is_array_1_1) (.cons x0.property .nil)⟩
def spec_call_array_is_array_2_3_1 (x0 : E .t_string) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_is_array_2_3" [x0.val], .apply (.group17 .spec_call_array_is_array_2_3_1) (.cons x0.property .nil)⟩
def spec_call_array_new_1_1 (x0 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_new_1" [x0.val], .apply (.group17 .spec_call_array_new_1_1) (.cons x0.property .nil)⟩
def spec_call_array_new_2_2 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_new_2" [x0.val, x1.val], .apply (.group17 .spec_call_array_new_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_array_new_3_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_new_3" [x0.val, x1.val, x2.val], .apply (.group17 .spec_call_array_new_3_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_array_new_single_1_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_new_single_1" [x0.val], .apply (.group17 .spec_call_array_new_single_1_1) (.cons x0.property .nil)⟩
def spec_call_array_new_single_2_2 (x0 : E .t_object_loc) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_new_single_2" [x0.val, x1.val], .apply (.group17 .spec_call_array_new_single_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_array_new_single_3_3 (x0 : E .t_object_loc) (x1 : E .t_number) (x2 : E (.reply .t_int)) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_new_single_3" [x0.val, x1.val, x2.val], .apply (.group17 .spec_call_array_new_single_3_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_array_new_single_4_2 (x0 : E .t_object_loc) (x1 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_new_single_4" [x0.val, x1.val], .apply (.group17 .spec_call_array_new_single_4_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_array_proto_join_2 (x0 : E .t_out) (x1 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_join" [x0.val, x1.val], .apply (.group17 .spec_call_array_proto_join_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_array_proto_join_1_3 (x0 : E .t_object_loc) (x1 : E .t_out) (x2 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_join_1" [x0.val, x1.val, x2.val], .apply (.group17 .spec_call_array_proto_join_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_array_proto_join_2_3 (x0 : E .t_object_loc) (x1 : E (.reply .t_int)) (x2 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_join_2" [x0.val, x1.val, x2.val], .apply (.group17 .spec_call_array_proto_join_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_array_proto_join_3_3 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_join_3" [x0.val, x1.val, x2.val], .apply (.group17 .spec_call_array_proto_join_3_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_array_proto_join_4_3 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_join_4" [x0.val, x1.val, x2.val], .apply (.group17 .spec_call_array_proto_join_4_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_array_proto_join_5_4 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_string) (x3 : E (.reply .t_string)) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_join_5" [x0.val, x1.val, x2.val, x3.val], .apply (.group17 .spec_call_array_proto_join_5_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_call_array_proto_join_elements_5 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_string) (x4 : E .t_string) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_join_elements" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group18 .spec_call_array_proto_join_elements_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_call_array_proto_join_elements_1_5 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_string) (x4 : E .t_string) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_join_elements_1" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group18 .spec_call_array_proto_join_elements_1_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_call_array_proto_join_elements_2_6 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_string) (x4 : E .t_string) (x5 : E (.reply .t_string)) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_join_elements_2" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group18 .spec_call_array_proto_join_elements_2_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_call_array_proto_join_vtsfj_2 (x0 : E .t_object_loc) (x1 : E .t_int) : E (.request .t_string) :=
  ⟨op {} "spec_call_array_proto_join_vtsfj" [x0.val, x1.val], .apply (.group18 .spec_call_array_proto_join_vtsfj_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_array_proto_join_vtsfj_1_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E (.request .t_string) :=
  ⟨op {} "spec_call_array_proto_join_vtsfj_1" [x0.val, x1.val], .apply (.group18 .spec_call_array_proto_join_vtsfj_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_array_proto_join_vtsfj_2_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E (.request .t_string) :=
  ⟨op {} "spec_call_array_proto_join_vtsfj_2" [x0.val, x1.val], .apply (.group18 .spec_call_array_proto_join_vtsfj_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_array_proto_join_vtsfj_3_1 (x0 : E .t_out) : E (.request .t_string) :=
  ⟨op {} "spec_call_array_proto_join_vtsfj_3" [x0.val], .apply (.group18 .spec_call_array_proto_join_vtsfj_3_1) (.cons x0.property .nil)⟩
def spec_call_array_proto_pop_1_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_pop_1" [x0.val], .apply (.group18 .spec_call_array_proto_pop_1_1) (.cons x0.property .nil)⟩
def spec_call_array_proto_pop_2_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_pop_2" [x0.val, x1.val], .apply (.group18 .spec_call_array_proto_pop_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_array_proto_pop_3_2 (x0 : E .t_object_loc) (x1 : E (.reply .t_int)) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_pop_3" [x0.val, x1.val], .apply (.group18 .spec_call_array_proto_pop_3_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_array_proto_pop_3_empty_1_1 (x0 : E .t_object_loc) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_pop_3_empty_1" [x0.val], .apply (.group18 .spec_call_array_proto_pop_3_empty_1_1) (.cons x0.property .nil)⟩
def spec_call_array_proto_pop_3_empty_2_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_pop_3_empty_2" [x0.val], .apply (.group18 .spec_call_array_proto_pop_3_empty_2_1) (.cons x0.property .nil)⟩
def spec_call_array_proto_pop_3_nonempty_1_2 (x0 : E .t_object_loc) (x1 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_pop_3_nonempty_1" [x0.val, x1.val], .apply (.group18 .spec_call_array_proto_pop_3_nonempty_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_array_proto_pop_3_nonempty_2_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_pop_3_nonempty_2" [x0.val, x1.val], .apply (.group18 .spec_call_array_proto_pop_3_nonempty_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_array_proto_pop_3_nonempty_3_3 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_pop_3_nonempty_3" [x0.val, x1.val, x2.val], .apply (.group18 .spec_call_array_proto_pop_3_nonempty_3_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_array_proto_pop_3_nonempty_4_4 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E .t_value) (x3 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_pop_3_nonempty_4" [x0.val, x1.val, x2.val, x3.val], .apply (.group18 .spec_call_array_proto_pop_3_nonempty_4_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_call_array_proto_pop_3_nonempty_5_2 (x0 : E .t_value) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_pop_3_nonempty_5" [x0.val, x1.val], .apply (.group18 .spec_call_array_proto_pop_3_nonempty_5_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_array_proto_push_1_2 (x0 : E .t_out) (x1 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_push_1" [x0.val, x1.val], .apply (.group18 .spec_call_array_proto_push_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_array_proto_push_2_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_push_2" [x0.val, x1.val, x2.val], .apply (.group18 .spec_call_array_proto_push_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_array_proto_push_3_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E (.reply .t_int)) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_push_3" [x0.val, x1.val, x2.val], .apply (.group18 .spec_call_array_proto_push_3_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_array_proto_push_4_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_push_4" [x0.val, x1.val, x2.val], .apply (.group18 .spec_call_array_proto_push_4_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_array_proto_push_4_nonempty_1_4 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_int) (x3 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_push_4_nonempty_1" [x0.val, x1.val, x2.val, x3.val], .apply (.group18 .spec_call_array_proto_push_4_nonempty_1_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_call_array_proto_push_4_nonempty_2_5 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_int) (x3 : E .t_value) (x4 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_push_4_nonempty_2" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group18 .spec_call_array_proto_push_4_nonempty_2_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_call_array_proto_push_4_nonempty_3_5 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_int) (x3 : E .t_value) (x4 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_push_4_nonempty_3" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group18 .spec_call_array_proto_push_4_nonempty_3_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_call_array_proto_push_5_2 (x0 : E .t_object_loc) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_push_5" [x0.val, x1.val], .apply (.group18 .spec_call_array_proto_push_5_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_array_proto_push_6_2 (x0 : E .t_value) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_push_6" [x0.val, x1.val], .apply (.group18 .spec_call_array_proto_push_6_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_array_proto_to_string_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_to_string" [x0.val], .apply (.group18 .spec_call_array_proto_to_string_1) (.cons x0.property .nil)⟩
def spec_call_array_proto_to_string_1_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_array_proto_to_string_1" [x0.val, x1.val], .apply (.group18 .spec_call_array_proto_to_string_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_default_3 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "spec_call_default" [x0.val, x1.val, x2.val], .apply (.group18 .spec_call_default_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_default_1_1 (x0 : E .t_object_loc) : E .t_ext_expr :=
  ⟨op {} "spec_call_default_1" [x0.val], .apply (.group18 .spec_call_default_1_1) (.cons x0.property .nil)⟩
def spec_call_default_2_1 (x0 : E (.opt .t_funcbody)) : E .t_ext_expr :=
  ⟨op {} "spec_call_default_2" [x0.val], .apply (.group18 .spec_call_default_2_1) (.cons x0.property .nil)⟩
def spec_call_default_3_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_default_3" [x0.val], .apply (.group18 .spec_call_default_3_1) (.cons x0.property .nil)⟩
def spec_call_error_proto_to_string_1_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_error_proto_to_string_1" [x0.val], .apply (.group19 .spec_call_error_proto_to_string_1_1) (.cons x0.property .nil)⟩
def spec_call_error_proto_to_string_2_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_error_proto_to_string_2" [x0.val, x1.val], .apply (.group19 .spec_call_error_proto_to_string_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_error_proto_to_string_3_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_error_proto_to_string_3" [x0.val, x1.val], .apply (.group19 .spec_call_error_proto_to_string_3_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_error_proto_to_string_4_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_error_proto_to_string_4" [x0.val, x1.val, x2.val], .apply (.group19 .spec_call_error_proto_to_string_4_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_error_proto_to_string_5_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_error_proto_to_string_5" [x0.val, x1.val, x2.val], .apply (.group19 .spec_call_error_proto_to_string_5_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_error_proto_to_string_6_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_error_proto_to_string_6" [x0.val, x1.val, x2.val], .apply (.group19 .spec_call_error_proto_to_string_6_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_global_eval_2 (x0 : E .t_bool) (x1 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "spec_call_global_eval" [x0.val, x1.val], .apply (.group19 .spec_call_global_eval_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_global_eval_1_2 (x0 : E .t_bool) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_global_eval_1" [x0.val, x1.val], .apply (.group19 .spec_call_global_eval_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_global_eval_2_1 (x0 : E .t_prog) : E .t_ext_expr :=
  ⟨op {} "spec_call_global_eval_2" [x0.val], .apply (.group19 .spec_call_global_eval_2_1) (.cons x0.property .nil)⟩
def spec_call_global_eval_3_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_global_eval_3" [x0.val], .apply (.group19 .spec_call_global_eval_3_1) (.cons x0.property .nil)⟩
def spec_call_global_is_finite_1_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_global_is_finite_1" [x0.val], .apply (.group19 .spec_call_global_is_finite_1_1) (.cons x0.property .nil)⟩
def spec_call_global_is_nan_1_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_global_is_nan_1" [x0.val], .apply (.group19 .spec_call_global_is_nan_1_1) (.cons x0.property .nil)⟩
def spec_call_object_call_1_2 (x0 : E .t_value) (x1 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_call_1" [x0.val, x1.val], .apply (.group19 .spec_call_object_call_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_create_1_2 (x0 : E .t_value) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_create_1" [x0.val, x1.val], .apply (.group19 .spec_call_object_create_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_create_2_3 (x0 : E .t_out) (x1 : E .t_value) (x2 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_create_2" [x0.val, x1.val, x2.val], .apply (.group19 .spec_call_object_create_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_object_create_3_2 (x0 : E .t_object_loc) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_create_3" [x0.val, x1.val], .apply (.group19 .spec_call_object_create_3_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_define_prop_1_3 (x0 : E .t_value) (x1 : E .t_value) (x2 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_define_prop_1" [x0.val, x1.val, x2.val], .apply (.group19 .spec_call_object_define_prop_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_object_define_prop_2_3 (x0 : E .t_object_loc) (x1 : E .t_out) (x2 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_define_prop_2" [x0.val, x1.val, x2.val], .apply (.group19 .spec_call_object_define_prop_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_object_define_prop_3_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.reply .t_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_define_prop_3" [x0.val, x1.val, x2.val], .apply (.group19 .spec_call_object_define_prop_3_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_object_define_prop_4_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_define_prop_4" [x0.val, x1.val], .apply (.group19 .spec_call_object_define_prop_4_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_define_props_1_2 (x0 : E .t_value) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_define_props_1" [x0.val, x1.val], .apply (.group19 .spec_call_object_define_props_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_define_props_2_2 (x0 : E .t_out) (x1 : E .t_object_loc) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_define_props_2" [x0.val, x1.val], .apply (.group19 .spec_call_object_define_props_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_define_props_3_4 (x0 : E .t_object_loc) (x1 : E .t_object_loc) (x2 : E (.seq .t_string)) (x3 : E (.seq (.pair .t_string .t_descriptor))) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_define_props_3" [x0.val, x1.val, x2.val, x3.val], .apply (.group19 .spec_call_object_define_props_3_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_call_object_define_props_4_6 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_object_loc) (x3 : E .t_string) (x4 : E (.seq .t_string)) (x5 : E (.seq (.pair .t_string .t_descriptor))) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_define_props_4" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group19 .spec_call_object_define_props_4_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_call_object_define_props_5_6 (x0 : E .t_object_loc) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E (.seq .t_string)) (x4 : E (.seq (.pair .t_string .t_descriptor))) (x5 : E (.reply .t_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_define_props_5" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group19 .spec_call_object_define_props_5_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_call_object_define_props_6_2 (x0 : E .t_object_loc) (x1 : E (.seq (.pair .t_string .t_descriptor))) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_define_props_6" [x0.val, x1.val], .apply (.group19 .spec_call_object_define_props_6_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_define_props_7_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E (.seq (.pair .t_string .t_descriptor))) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_define_props_7" [x0.val, x1.val, x2.val], .apply (.group19 .spec_call_object_define_props_7_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_object_freeze_1_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_freeze_1" [x0.val], .apply (.group19 .spec_call_object_freeze_1_1) (.cons x0.property .nil)⟩
def spec_call_object_freeze_2_2 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_freeze_2" [x0.val, x1.val], .apply (.group19 .spec_call_object_freeze_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_freeze_3_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.seq .t_string)) (x3 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_freeze_3" [x0.val, x1.val, x2.val, x3.val], .apply (.group19 .spec_call_object_freeze_3_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_call_object_freeze_4_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.seq .t_string)) (x3 : E .t_full_descriptor) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_freeze_4" [x0.val, x1.val, x2.val, x3.val], .apply (.group19 .spec_call_object_freeze_4_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_call_object_freeze_5_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_freeze_5" [x0.val, x1.val, x2.val], .apply (.group19 .spec_call_object_freeze_5_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_object_get_own_prop_descriptor_1_2 (x0 : E .t_value) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_get_own_prop_descriptor_1" [x0.val, x1.val], .apply (.group20 .spec_call_object_get_own_prop_descriptor_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_get_own_prop_descriptor_2_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_get_own_prop_descriptor_2" [x0.val, x1.val], .apply (.group20 .spec_call_object_get_own_prop_descriptor_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_get_proto_of_1_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_get_proto_of_1" [x0.val], .apply (.group20 .spec_call_object_get_proto_of_1_1) (.cons x0.property .nil)⟩
def spec_call_object_is_extensible_1_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_is_extensible_1" [x0.val], .apply (.group20 .spec_call_object_is_extensible_1_1) (.cons x0.property .nil)⟩
def spec_call_object_is_frozen_1_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_is_frozen_1" [x0.val], .apply (.group20 .spec_call_object_is_frozen_1_1) (.cons x0.property .nil)⟩
def spec_call_object_is_frozen_2_2 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_is_frozen_2" [x0.val, x1.val], .apply (.group20 .spec_call_object_is_frozen_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_is_frozen_3_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_is_frozen_3" [x0.val, x1.val, x2.val], .apply (.group20 .spec_call_object_is_frozen_3_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_object_is_frozen_4_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E .t_full_descriptor) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_is_frozen_4" [x0.val, x1.val, x2.val], .apply (.group20 .spec_call_object_is_frozen_4_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_object_is_frozen_5_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E .t_full_descriptor) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_is_frozen_5" [x0.val, x1.val, x2.val], .apply (.group20 .spec_call_object_is_frozen_5_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_object_is_sealed_1_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_is_sealed_1" [x0.val], .apply (.group20 .spec_call_object_is_sealed_1_1) (.cons x0.property .nil)⟩
def spec_call_object_is_sealed_2_2 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_is_sealed_2" [x0.val, x1.val], .apply (.group20 .spec_call_object_is_sealed_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_is_sealed_3_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_is_sealed_3" [x0.val, x1.val, x2.val], .apply (.group20 .spec_call_object_is_sealed_3_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_object_new_1_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_new_1" [x0.val], .apply (.group20 .spec_call_object_new_1_1) (.cons x0.property .nil)⟩
def spec_call_object_prevent_extensions_1_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_prevent_extensions_1" [x0.val], .apply (.group20 .spec_call_object_prevent_extensions_1_1) (.cons x0.property .nil)⟩
def spec_call_object_proto_has_own_prop_1_2 (x0 : E .t_out) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_proto_has_own_prop_1" [x0.val, x1.val], .apply (.group20 .spec_call_object_proto_has_own_prop_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_proto_has_own_prop_2_2 (x0 : E .t_out) (x1 : E .t_string) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_proto_has_own_prop_2" [x0.val, x1.val], .apply (.group20 .spec_call_object_proto_has_own_prop_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_proto_has_own_prop_3_1 (x0 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_proto_has_own_prop_3" [x0.val], .apply (.group20 .spec_call_object_proto_has_own_prop_3_1) (.cons x0.property .nil)⟩
def spec_call_object_proto_is_prototype_of_2_1_2 (x0 : E .t_value) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_proto_is_prototype_of_2_1" [x0.val, x1.val], .apply (.group20 .spec_call_object_proto_is_prototype_of_2_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_proto_is_prototype_of_2_2_2 (x0 : E .t_out) (x1 : E .t_object_loc) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_proto_is_prototype_of_2_2" [x0.val, x1.val], .apply (.group20 .spec_call_object_proto_is_prototype_of_2_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_proto_is_prototype_of_2_3_2 (x0 : E .t_object_loc) (x1 : E .t_object_loc) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_proto_is_prototype_of_2_3" [x0.val, x1.val], .apply (.group20 .spec_call_object_proto_is_prototype_of_2_3_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_proto_is_prototype_of_2_4_2 (x0 : E .t_object_loc) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_proto_is_prototype_of_2_4" [x0.val, x1.val], .apply (.group20 .spec_call_object_proto_is_prototype_of_2_4_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_proto_prop_is_enumerable_1_2 (x0 : E .t_value) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_proto_prop_is_enumerable_1" [x0.val, x1.val], .apply (.group20 .spec_call_object_proto_prop_is_enumerable_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_proto_prop_is_enumerable_2_2 (x0 : E .t_value) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_proto_prop_is_enumerable_2" [x0.val, x1.val], .apply (.group20 .spec_call_object_proto_prop_is_enumerable_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_proto_prop_is_enumerable_3_2 (x0 : E .t_out) (x1 : E .t_string) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_proto_prop_is_enumerable_3" [x0.val, x1.val], .apply (.group20 .spec_call_object_proto_prop_is_enumerable_3_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_proto_prop_is_enumerable_4_1 (x0 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_proto_prop_is_enumerable_4" [x0.val], .apply (.group20 .spec_call_object_proto_prop_is_enumerable_4_1) (.cons x0.property .nil)⟩
def spec_call_object_proto_to_string_1_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_proto_to_string_1" [x0.val], .apply (.group20 .spec_call_object_proto_to_string_1_1) (.cons x0.property .nil)⟩
def spec_call_object_proto_to_string_2_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_proto_to_string_2" [x0.val], .apply (.group20 .spec_call_object_proto_to_string_2_1) (.cons x0.property .nil)⟩
def spec_call_object_seal_1_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_seal_1" [x0.val], .apply (.group20 .spec_call_object_seal_1_1) (.cons x0.property .nil)⟩
def spec_call_object_seal_2_2 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_seal_2" [x0.val, x1.val], .apply (.group20 .spec_call_object_seal_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_call_object_seal_3_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.seq .t_string)) (x3 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_seal_3" [x0.val, x1.val, x2.val, x3.val], .apply (.group20 .spec_call_object_seal_3_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_call_object_seal_4_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_object_seal_4" [x0.val, x1.val, x2.val], .apply (.group20 .spec_call_object_seal_4_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_prealloc_3 (x0 : E .t_prealloc) (x1 : E .t_value) (x2 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "spec_call_prealloc" [x0.val, x1.val, x2.val], .apply (.group20 .spec_call_prealloc_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_call_string_non_empty_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_call_string_non_empty" [x0.val], .apply (.group21 .spec_call_string_non_empty_1) (.cons x0.property .nil)⟩
def spec_check_object_coercible_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_check_object_coercible" [x0.val], .apply (.group21 .spec_check_object_coercible_1) (.cons x0.property .nil)⟩
def spec_construct_2 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "spec_construct" [x0.val, x1.val], .apply (.group21 .spec_construct_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_construct_1_3 (x0 : E .t_construct) (x1 : E .t_object_loc) (x2 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "spec_construct_1" [x0.val, x1.val, x2.val], .apply (.group21 .spec_construct_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_construct_1_after_bind_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_object_loc) : E .t_ext_expr :=
  ⟨op {} "spec_construct_1_after_bind" [x0.val, x1.val, x2.val], .apply (.group21 .spec_construct_1_after_bind_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_construct_bool_1_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_construct_bool_1" [x0.val], .apply (.group21 .spec_construct_bool_1_1) (.cons x0.property .nil)⟩
def spec_construct_default_2 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "spec_construct_default" [x0.val, x1.val], .apply (.group21 .spec_construct_default_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_construct_default_1_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_construct_default_1" [x0.val, x1.val, x2.val], .apply (.group21 .spec_construct_default_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_construct_default_2_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_construct_default_2" [x0.val, x1.val], .apply (.group21 .spec_construct_default_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_construct_number_1_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_construct_number_1" [x0.val], .apply (.group21 .spec_construct_number_1_1) (.cons x0.property .nil)⟩
def spec_construct_prealloc_2 (x0 : E .t_prealloc) (x1 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "spec_construct_prealloc" [x0.val, x1.val], .apply (.group21 .spec_construct_prealloc_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_construct_string_1_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_construct_string_1" [x0.val], .apply (.group21 .spec_construct_string_1_1) (.cons x0.property .nil)⟩
def spec_construct_string_2_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_construct_string_2" [x0.val], .apply (.group21 .spec_construct_string_2_1) (.cons x0.property .nil)⟩
def spec_convert_twice_2 (x0 : E .t_ext_expr) (x1 : E .t_ext_expr) : E (.request (.pair .t_value .t_value)) :=
  ⟨op {} "spec_convert_twice" [x0.val, x1.val], .apply (.group21 .spec_convert_twice_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_convert_twice_1_2 (x0 : E .t_out) (x1 : E .t_ext_expr) : E (.request (.pair .t_value .t_value)) :=
  ⟨op {} "spec_convert_twice_1" [x0.val, x1.val], .apply (.group21 .spec_convert_twice_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_convert_twice_2_2 (x0 : E .t_value) (x1 : E .t_out) : E (.request (.pair .t_value .t_value)) :=
  ⟨op {} "spec_convert_twice_2" [x0.val, x1.val], .apply (.group21 .spec_convert_twice_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_create_arguments_object_5 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_create_arguments_object" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group21 .spec_create_arguments_object_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_create_arguments_object_1_7 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) (x5 : E .t_object_loc) (x6 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_create_arguments_object_1" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val], .apply (.group21 .spec_create_arguments_object_1_7) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property .nil)))))))⟩
def spec_create_arguments_object_2_4 (x0 : E .t_object_loc) (x1 : E .t_bool) (x2 : E .t_object_loc) (x3 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_create_arguments_object_2" [x0.val, x1.val, x2.val, x3.val], .apply (.group21 .spec_create_arguments_object_2_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_create_arguments_object_3_4 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E .t_attributes) (x3 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_create_arguments_object_3" [x0.val, x1.val, x2.val, x3.val], .apply (.group21 .spec_create_arguments_object_3_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_create_arguments_object_4_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_create_arguments_object_4" [x0.val, x1.val], .apply (.group21 .spec_create_arguments_object_4_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_create_new_function_in_3 (x0 : E .t_execution_ctx) (x1 : E (.seq .t_string)) (x2 : E .t_funcbody) : E .t_ext_expr :=
  ⟨op {} "spec_create_new_function_in" [x0.val, x1.val, x2.val], .apply (.group21 .spec_create_new_function_in_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_creating_function_object_4 (x0 : E (.seq .t_string)) (x1 : E .t_funcbody) (x2 : E (.seq .t_env_loc)) (x3 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_creating_function_object" [x0.val, x1.val, x2.val, x3.val], .apply (.group21 .spec_creating_function_object_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_creating_function_object_1_3 (x0 : E .t_bool) (x1 : E .t_object_loc) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_creating_function_object_1" [x0.val, x1.val, x2.val], .apply (.group21 .spec_creating_function_object_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_creating_function_object_2_3 (x0 : E .t_bool) (x1 : E .t_object_loc) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_creating_function_object_2" [x0.val, x1.val, x2.val], .apply (.group21 .spec_creating_function_object_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_creating_function_object_3_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_creating_function_object_3" [x0.val, x1.val], .apply (.group21 .spec_creating_function_object_3_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_creating_function_object_4_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_creating_function_object_4" [x0.val, x1.val], .apply (.group21 .spec_creating_function_object_4_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_creating_function_object_proto_1 (x0 : E .t_object_loc) : E .t_ext_expr :=
  ⟨op {} "spec_creating_function_object_proto" [x0.val], .apply (.group21 .spec_creating_function_object_proto_1) (.cons x0.property .nil)⟩
def spec_creating_function_object_proto_1_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_creating_function_object_proto_1" [x0.val, x1.val], .apply (.group21 .spec_creating_function_object_proto_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_creating_function_object_proto_2_3 (x0 : E .t_object_loc) (x1 : E .t_object_loc) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_creating_function_object_proto_2" [x0.val, x1.val, x2.val], .apply (.group21 .spec_creating_function_object_proto_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_entering_eval_code_3 (x0 : E .t_bool) (x1 : E .t_funcbody) (x2 : E .t_ext_expr) : E .t_ext_expr :=
  ⟨op {} "spec_entering_eval_code" [x0.val, x1.val, x2.val], .apply (.group21 .spec_entering_eval_code_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_entering_eval_code_1_3 (x0 : E .t_funcbody) (x1 : E .t_ext_expr) (x2 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_entering_eval_code_1" [x0.val, x1.val, x2.val], .apply (.group21 .spec_entering_eval_code_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_entering_eval_code_2_2 (x0 : E .t_out) (x1 : E .t_ext_expr) : E .t_ext_expr :=
  ⟨op {} "spec_entering_eval_code_2" [x0.val, x1.val], .apply (.group22 .spec_entering_eval_code_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_entering_func_code_4 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E (.seq .t_value)) (x3 : E .t_ext_expr) : E .t_ext_expr :=
  ⟨op {} "spec_entering_func_code" [x0.val, x1.val, x2.val, x3.val], .apply (.group22 .spec_entering_func_code_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_entering_func_code_1_6 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_funcbody) (x3 : E .t_value) (x4 : E .t_bool) (x5 : E .t_ext_expr) : E .t_ext_expr :=
  ⟨op {} "spec_entering_func_code_1" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group22 .spec_entering_func_code_1_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_entering_func_code_2_5 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_funcbody) (x3 : E .t_out) (x4 : E .t_ext_expr) : E .t_ext_expr :=
  ⟨op {} "spec_entering_func_code_2" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group22 .spec_entering_func_code_2_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_entering_func_code_3_6 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_bool) (x3 : E .t_funcbody) (x4 : E .t_value) (x5 : E .t_ext_expr) : E .t_ext_expr :=
  ⟨op {} "spec_entering_func_code_3" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group22 .spec_entering_func_code_3_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_entering_func_code_4_2 (x0 : E .t_out) (x1 : E .t_ext_expr) : E .t_ext_expr :=
  ⟨op {} "spec_entering_func_code_4" [x0.val, x1.val], .apply (.group22 .spec_entering_func_code_4_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_env_record_create_immutable_binding_2 (x0 : E .t_env_loc) (x1 : E .t_string) : E .t_ext_expr :=
  ⟨op {} "spec_env_record_create_immutable_binding" [x0.val, x1.val], .apply (.group22 .spec_env_record_create_immutable_binding_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_env_record_create_mutable_binding_3 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E (.opt .t_bool)) : E .t_ext_expr :=
  ⟨op {} "spec_env_record_create_mutable_binding" [x0.val, x1.val, x2.val], .apply (.group22 .spec_env_record_create_mutable_binding_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_env_record_create_mutable_binding_1_4 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_bool) (x3 : E .t_env_record) : E .t_ext_expr :=
  ⟨op {} "spec_env_record_create_mutable_binding_1" [x0.val, x1.val, x2.val, x3.val], .apply (.group22 .spec_env_record_create_mutable_binding_1_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_env_record_create_mutable_binding_2_5 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_bool) (x3 : E .t_object_loc) (x4 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_env_record_create_mutable_binding_2" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group22 .spec_env_record_create_mutable_binding_2_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_env_record_create_mutable_binding_3_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_env_record_create_mutable_binding_3" [x0.val], .apply (.group22 .spec_env_record_create_mutable_binding_3_1) (.cons x0.property .nil)⟩
def spec_env_record_create_set_mutable_binding_5 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E (.opt .t_bool)) (x3 : E .t_value) (x4 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_env_record_create_set_mutable_binding" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group22 .spec_env_record_create_set_mutable_binding_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_env_record_create_set_mutable_binding_1_5 (x0 : E .t_out) (x1 : E .t_env_loc) (x2 : E .t_string) (x3 : E .t_value) (x4 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_env_record_create_set_mutable_binding_1" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group22 .spec_env_record_create_set_mutable_binding_1_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_env_record_delete_binding_2 (x0 : E .t_env_loc) (x1 : E .t_string) : E .t_ext_expr :=
  ⟨op {} "spec_env_record_delete_binding" [x0.val, x1.val], .apply (.group22 .spec_env_record_delete_binding_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_env_record_delete_binding_1_3 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_env_record) : E .t_ext_expr :=
  ⟨op {} "spec_env_record_delete_binding_1" [x0.val, x1.val, x2.val], .apply (.group22 .spec_env_record_delete_binding_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_env_record_get_binding_value_3 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_env_record_get_binding_value" [x0.val, x1.val, x2.val], .apply (.group22 .spec_env_record_get_binding_value_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_env_record_get_binding_value_1_4 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_bool) (x3 : E .t_env_record) : E .t_ext_expr :=
  ⟨op {} "spec_env_record_get_binding_value_1" [x0.val, x1.val, x2.val, x3.val], .apply (.group22 .spec_env_record_get_binding_value_1_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_env_record_get_binding_value_2_4 (x0 : E .t_string) (x1 : E .t_bool) (x2 : E .t_object_loc) (x3 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_env_record_get_binding_value_2" [x0.val, x1.val, x2.val, x3.val], .apply (.group22 .spec_env_record_get_binding_value_2_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_env_record_has_binding_2 (x0 : E .t_env_loc) (x1 : E .t_string) : E .t_ext_expr :=
  ⟨op {} "spec_env_record_has_binding" [x0.val, x1.val], .apply (.group22 .spec_env_record_has_binding_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_env_record_has_binding_1_3 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_env_record) : E .t_ext_expr :=
  ⟨op {} "spec_env_record_has_binding_1" [x0.val, x1.val, x2.val], .apply (.group22 .spec_env_record_has_binding_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_env_record_implicit_this_value_1 (x0 : E .t_env_loc) : E .t_ext_expr :=
  ⟨op {} "spec_env_record_implicit_this_value" [x0.val], .apply (.group22 .spec_env_record_implicit_this_value_1) (.cons x0.property .nil)⟩
def spec_env_record_implicit_this_value_1_2 (x0 : E .t_env_loc) (x1 : E .t_env_record) : E .t_ext_expr :=
  ⟨op {} "spec_env_record_implicit_this_value_1" [x0.val, x1.val], .apply (.group22 .spec_env_record_implicit_this_value_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_env_record_initialize_immutable_binding_3 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_env_record_initialize_immutable_binding" [x0.val, x1.val, x2.val], .apply (.group22 .spec_env_record_initialize_immutable_binding_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_env_record_set_mutable_binding_4 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_value) (x3 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_env_record_set_mutable_binding" [x0.val, x1.val, x2.val, x3.val], .apply (.group22 .spec_env_record_set_mutable_binding_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_env_record_set_mutable_binding_1_5 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_value) (x3 : E .t_bool) (x4 : E .t_env_record) : E .t_ext_expr :=
  ⟨op {} "spec_env_record_set_mutable_binding_1" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group22 .spec_env_record_set_mutable_binding_1_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_equal_2 (x0 : E .t_value) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_equal" [x0.val, x1.val], .apply (.group22 .spec_equal_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_equal_1_4 (x0 : E .t_type) (x1 : E .t_type) (x2 : E .t_value) (x3 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_equal_1" [x0.val, x1.val, x2.val, x3.val], .apply (.group22 .spec_equal_1_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_equal_2_1 (x0 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_equal_2" [x0.val], .apply (.group22 .spec_equal_2_1) (.cons x0.property .nil)⟩
def spec_equal_3_3 (x0 : E .t_value) (x1 : E .t_conv) (x2 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_equal_3" [x0.val, x1.val, x2.val], .apply (.group22 .spec_equal_3_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_equal_4_2 (x0 : E .t_value) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_equal_4" [x0.val, x1.val], .apply (.group22 .spec_equal_4_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_error_1 (x0 : E .t_native_error) : E .t_ext_expr :=
  ⟨op {} "spec_error" [x0.val], .apply (.group22 .spec_error_1) (.cons x0.property .nil)⟩
def spec_error_1_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_error_1" [x0.val], .apply (.group22 .spec_error_1_1) (.cons x0.property .nil)⟩
def spec_error_or_cst_3 (x0 : E .t_bool) (x1 : E .t_native_error) (x2 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_error_or_cst" [x0.val, x1.val, x2.val], .apply (.group23 .spec_error_or_cst_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_error_or_void_2 (x0 : E .t_bool) (x1 : E .t_native_error) : E .t_ext_expr :=
  ⟨op {} "spec_error_or_void" [x0.val, x1.val], .apply (.group23 .spec_error_or_void_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_error_spec_1 {a : Ty} (x0 : E .t_native_error) : E (.request a) :=
  ⟨op {} "spec_error_spec" [x0.val], .apply (.group23 .spec_error_spec_1) (.cons x0.property .nil)⟩
def spec_error_spec_1_1 {a : Ty} (x0 : E .t_out) : E (.request a) :=
  ⟨op {} "spec_error_spec_1" [x0.val], .apply (.group23 .spec_error_spec_1_1) (.cons x0.property .nil)⟩
def spec_expr_get_value_1 (x0 : E .t_expr) : E (.request .t_value) :=
  ⟨op {} "spec_expr_get_value" [x0.val], .apply (.group23 .spec_expr_get_value_1) (.cons x0.property .nil)⟩
def spec_expr_get_value_1_1 (x0 : E .t_out) : E (.request .t_value) :=
  ⟨op {} "spec_expr_get_value_1" [x0.val], .apply (.group23 .spec_expr_get_value_1_1) (.cons x0.property .nil)⟩
def spec_expr_get_value_conv_2 (x0 : E .t_conv) (x1 : E .t_expr) : E (.request .t_value) :=
  ⟨op {} "spec_expr_get_value_conv" [x0.val, x1.val], .apply (.group23 .spec_expr_get_value_conv_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_expr_get_value_conv_1_2 (x0 : E .t_conv) (x1 : E (.reply .t_value)) : E (.request .t_value) :=
  ⟨op {} "spec_expr_get_value_conv_1" [x0.val, x1.val], .apply (.group23 .spec_expr_get_value_conv_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_expr_get_value_conv_2_1 (x0 : E .t_out) : E (.request .t_value) :=
  ⟨op {} "spec_expr_get_value_conv_2" [x0.val], .apply (.group23 .spec_expr_get_value_conv_2_1) (.cons x0.property .nil)⟩
def spec_from_descriptor_1 (x0 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_from_descriptor" [x0.val], .apply (.group23 .spec_from_descriptor_1) (.cons x0.property .nil)⟩
def spec_from_descriptor_1_2 (x0 : E .t_attributes) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_from_descriptor_1" [x0.val, x1.val], .apply (.group23 .spec_from_descriptor_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_from_descriptor_2_3 (x0 : E .t_object_loc) (x1 : E .t_attributes_data) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_from_descriptor_2" [x0.val, x1.val, x2.val], .apply (.group23 .spec_from_descriptor_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_from_descriptor_3_3 (x0 : E .t_object_loc) (x1 : E .t_attributes_accessor) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_from_descriptor_3" [x0.val, x1.val, x2.val], .apply (.group23 .spec_from_descriptor_3_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_from_descriptor_4_3 (x0 : E .t_object_loc) (x1 : E .t_attributes) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_from_descriptor_4" [x0.val, x1.val, x2.val], .apply (.group23 .spec_from_descriptor_4_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_from_descriptor_5_3 (x0 : E .t_object_loc) (x1 : E .t_attributes) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_from_descriptor_5" [x0.val, x1.val, x2.val], .apply (.group23 .spec_from_descriptor_5_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_from_descriptor_6_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_from_descriptor_6" [x0.val, x1.val], .apply (.group23 .spec_from_descriptor_6_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_function_get_1_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_function_get_1" [x0.val, x1.val, x2.val], .apply (.group23 .spec_function_get_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_function_has_instance_1_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_function_has_instance_1" [x0.val, x1.val], .apply (.group23 .spec_function_has_instance_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_function_has_instance_2_2 (x0 : E .t_object_loc) (x1 : E .t_object_loc) : E .t_ext_expr :=
  ⟨op {} "spec_function_has_instance_2" [x0.val, x1.val], .apply (.group23 .spec_function_has_instance_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_function_has_instance_3_2 (x0 : E .t_object_loc) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_function_has_instance_3" [x0.val, x1.val], .apply (.group23 .spec_function_has_instance_3_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_function_has_instance_after_bind_1_2 (x0 : E .t_object_loc) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_function_has_instance_after_bind_1" [x0.val, x1.val], .apply (.group23 .spec_function_has_instance_after_bind_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_function_has_instance_after_bind_2_2 (x0 : E .t_object_loc) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_function_has_instance_after_bind_2" [x0.val, x1.val], .apply (.group23 .spec_function_has_instance_after_bind_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_function_proto_apply_3 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_function_proto_apply" [x0.val, x1.val, x2.val], .apply (.group23 .spec_function_proto_apply_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_function_proto_apply_1_4 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E .t_object_loc) (x3 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_function_proto_apply_1" [x0.val, x1.val, x2.val, x3.val], .apply (.group23 .spec_function_proto_apply_1_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_function_proto_apply_2_4 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E .t_object_loc) (x3 : E (.reply .t_int)) : E .t_ext_expr :=
  ⟨op {} "spec_function_proto_apply_2" [x0.val, x1.val, x2.val, x3.val], .apply (.group23 .spec_function_proto_apply_2_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_function_proto_apply_3_3 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E (.reply (.seq .t_value))) : E .t_ext_expr :=
  ⟨op {} "spec_function_proto_apply_3" [x0.val, x1.val, x2.val], .apply (.group23 .spec_function_proto_apply_3_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_function_proto_apply_get_args_3 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) : E (.request (.seq .t_value)) :=
  ⟨op {} "spec_function_proto_apply_get_args" [x0.val, x1.val, x2.val], .apply (.group23 .spec_function_proto_apply_get_args_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_function_proto_apply_get_args_1_4 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_out) : E (.request (.seq .t_value)) :=
  ⟨op {} "spec_function_proto_apply_get_args_1" [x0.val, x1.val, x2.val, x3.val], .apply (.group23 .spec_function_proto_apply_get_args_1_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_function_proto_apply_get_args_2_4 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_out) : E (.request (.seq .t_value)) :=
  ⟨op {} "spec_function_proto_apply_get_args_2" [x0.val, x1.val, x2.val, x3.val], .apply (.group23 .spec_function_proto_apply_get_args_2_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_function_proto_apply_get_args_3_2 (x0 : E .t_value) (x1 : E (.reply (.seq .t_value))) : E (.request (.seq .t_value)) :=
  ⟨op {} "spec_function_proto_apply_get_args_3" [x0.val, x1.val], .apply (.group23 .spec_function_proto_apply_get_args_3_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_function_proto_bind_1_3 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "spec_function_proto_bind_1" [x0.val, x1.val, x2.val], .apply (.group23 .spec_function_proto_bind_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_function_proto_bind_2_3 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E (.seq .t_value)) : E .t_ext_expr :=
  ⟨op {} "spec_function_proto_bind_2" [x0.val, x1.val, x2.val], .apply (.group23 .spec_function_proto_bind_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_function_proto_bind_3_2 (x0 : E .t_object_loc) (x1 : E (.reply .t_int)) : E .t_ext_expr :=
  ⟨op {} "spec_function_proto_bind_3" [x0.val, x1.val], .apply (.group24 .spec_function_proto_bind_3_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_function_proto_bind_4_2 (x0 : E .t_object_loc) (x1 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "spec_function_proto_bind_4" [x0.val, x1.val], .apply (.group24 .spec_function_proto_bind_4_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_function_proto_bind_5_1 (x0 : E .t_object_loc) : E .t_ext_expr :=
  ⟨op {} "spec_function_proto_bind_5" [x0.val], .apply (.group24 .spec_function_proto_bind_5_1) (.cons x0.property .nil)⟩
def spec_function_proto_bind_6_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_function_proto_bind_6" [x0.val, x1.val], .apply (.group24 .spec_function_proto_bind_6_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_function_proto_bind_7_2 (x0 : E .t_object_loc) (x1 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_function_proto_bind_7" [x0.val, x1.val], .apply (.group24 .spec_function_proto_bind_7_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_function_proto_bind_length_2 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) : E (.request .t_int) :=
  ⟨op {} "spec_function_proto_bind_length" [x0.val, x1.val], .apply (.group24 .spec_function_proto_bind_length_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_function_proto_bind_length_1_2 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) : E (.request .t_int) :=
  ⟨op {} "spec_function_proto_bind_length_1" [x0.val, x1.val], .apply (.group24 .spec_function_proto_bind_length_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_function_proto_bind_length_2_2 (x0 : E (.seq .t_value)) (x1 : E .t_out) : E (.request .t_int) :=
  ⟨op {} "spec_function_proto_bind_length_2" [x0.val, x1.val], .apply (.group24 .spec_function_proto_bind_length_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_function_proto_bind_length_3_2 (x0 : E (.reply .t_int)) (x1 : E (.seq .t_value)) : E (.request .t_int) :=
  ⟨op {} "spec_function_proto_bind_length_3" [x0.val, x1.val], .apply (.group24 .spec_function_proto_bind_length_3_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_get_value_1 (x0 : E .t_resvalue) : E (.request .t_value) :=
  ⟨op {} "spec_get_value" [x0.val], .apply (.group24 .spec_get_value_1) (.cons x0.property .nil)⟩
def spec_get_value_ref_b_1_1 (x0 : E .t_out) : E (.request .t_value) :=
  ⟨op {} "spec_get_value_ref_b_1" [x0.val], .apply (.group24 .spec_get_value_ref_b_1_1) (.cons x0.property .nil)⟩
def spec_get_value_ref_c_1_1 (x0 : E .t_out) : E (.request .t_value) :=
  ⟨op {} "spec_get_value_ref_c_1" [x0.val], .apply (.group24 .spec_get_value_ref_c_1_1) (.cons x0.property .nil)⟩
def spec_lexical_env_get_identifier_ref_3 (x0 : E (.seq .t_env_loc)) (x1 : E .t_string) (x2 : E .t_bool) : E (.request .t_ref) :=
  ⟨op {} "spec_lexical_env_get_identifier_ref" [x0.val, x1.val, x2.val], .apply (.group24 .spec_lexical_env_get_identifier_ref_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_lexical_env_get_identifier_ref_1_4 (x0 : E .t_env_loc) (x1 : E (.seq .t_env_loc)) (x2 : E .t_string) (x3 : E .t_bool) : E (.request .t_ref) :=
  ⟨op {} "spec_lexical_env_get_identifier_ref_1" [x0.val, x1.val, x2.val, x3.val], .apply (.group24 .spec_lexical_env_get_identifier_ref_1_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_lexical_env_get_identifier_ref_2_5 (x0 : E .t_env_loc) (x1 : E (.seq .t_env_loc)) (x2 : E .t_string) (x3 : E .t_bool) (x4 : E .t_out) : E (.request .t_ref) :=
  ⟨op {} "spec_lexical_env_get_identifier_ref_2" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group24 .spec_lexical_env_get_identifier_ref_2_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_list_expr_1 (x0 : E (.seq .t_expr)) : E (.request (.seq .t_value)) :=
  ⟨op {} "spec_list_expr" [x0.val], .apply (.group24 .spec_list_expr_1) (.cons x0.property .nil)⟩
def spec_list_expr_1_2 (x0 : E (.seq .t_value)) (x1 : E (.seq .t_expr)) : E (.request (.seq .t_value)) :=
  ⟨op {} "spec_list_expr_1" [x0.val, x1.val], .apply (.group24 .spec_list_expr_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_list_expr_2_3 (x0 : E (.seq .t_value)) (x1 : E (.reply .t_value)) (x2 : E (.seq .t_expr)) : E (.request (.seq .t_value)) :=
  ⟨op {} "spec_list_expr_2" [x0.val, x1.val, x2.val], .apply (.group24 .spec_list_expr_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_make_arg_getter_2 (x0 : E .t_string) (x1 : E (.seq .t_env_loc)) : E .t_ext_expr :=
  ⟨op {} "spec_make_arg_getter" [x0.val, x1.val], .apply (.group24 .spec_make_arg_getter_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_make_arg_setter_2 (x0 : E .t_string) (x1 : E (.seq .t_env_loc)) : E .t_ext_expr :=
  ⟨op {} "spec_make_arg_setter" [x0.val, x1.val], .apply (.group24 .spec_make_arg_setter_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_object_can_put_2 (x0 : E .t_object_loc) (x1 : E .t_string) : E .t_ext_expr :=
  ⟨op {} "spec_object_can_put" [x0.val, x1.val], .apply (.group24 .spec_object_can_put_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_object_can_put_1_3 (x0 : E .t_builtin_can_put) (x1 : E .t_object_loc) (x2 : E .t_string) : E .t_ext_expr :=
  ⟨op {} "spec_object_can_put_1" [x0.val, x1.val, x2.val], .apply (.group24 .spec_object_can_put_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_object_can_put_2_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_object_can_put_2" [x0.val, x1.val, x2.val], .apply (.group24 .spec_object_can_put_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_object_can_put_4_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_object_can_put_4" [x0.val, x1.val, x2.val], .apply (.group24 .spec_object_can_put_4_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_object_can_put_5_2 (x0 : E .t_object_loc) (x1 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_object_can_put_5" [x0.val, x1.val], .apply (.group24 .spec_object_can_put_5_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_object_can_put_6_2 (x0 : E .t_attributes_data) (x1 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_can_put_6" [x0.val, x1.val], .apply (.group24 .spec_object_can_put_6_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_object_default_value_2 (x0 : E .t_object_loc) (x1 : E (.opt .t_preftype)) : E .t_ext_expr :=
  ⟨op {} "spec_object_default_value" [x0.val, x1.val], .apply (.group24 .spec_object_default_value_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_object_default_value_1_3 (x0 : E .t_builtin_default_value) (x1 : E .t_object_loc) (x2 : E (.opt .t_preftype)) : E .t_ext_expr :=
  ⟨op {} "spec_object_default_value_1" [x0.val, x1.val, x2.val], .apply (.group24 .spec_object_default_value_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_object_default_value_2_3 (x0 : E .t_object_loc) (x1 : E .t_preftype) (x2 : E .t_preftype) : E .t_ext_expr :=
  ⟨op {} "spec_object_default_value_2" [x0.val, x1.val, x2.val], .apply (.group24 .spec_object_default_value_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_object_default_value_3_2 (x0 : E .t_object_loc) (x1 : E .t_preftype) : E .t_ext_expr :=
  ⟨op {} "spec_object_default_value_3" [x0.val, x1.val], .apply (.group24 .spec_object_default_value_3_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_object_default_value_4_0 : E .t_ext_expr :=
  ⟨op {} "spec_object_default_value_4" [], .apply (.group24 .spec_object_default_value_4_0) .nil⟩
def spec_object_default_value_sub_1_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_ext_expr) : E .t_ext_expr :=
  ⟨op {} "spec_object_default_value_sub_1" [x0.val, x1.val, x2.val], .apply (.group24 .spec_object_default_value_sub_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_object_default_value_sub_2_3 (x0 : E .t_object_loc) (x1 : E .t_out) (x2 : E .t_ext_expr) : E .t_ext_expr :=
  ⟨op {} "spec_object_default_value_sub_2" [x0.val, x1.val, x2.val], .apply (.group25 .spec_object_default_value_sub_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_object_default_value_sub_3_2 (x0 : E .t_out) (x1 : E .t_ext_expr) : E .t_ext_expr :=
  ⟨op {} "spec_object_default_value_sub_3" [x0.val, x1.val], .apply (.group25 .spec_object_default_value_sub_3_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_object_define_own_prop_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop" [x0.val, x1.val, x2.val, x3.val], .apply (.group25 .spec_object_define_own_prop_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_object_define_own_prop_1_5 (x0 : E .t_builtin_define_own_prop) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E .t_descriptor) (x4 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_1" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group25 .spec_object_define_own_prop_1_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_object_define_own_prop_2_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_2" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group25 .spec_object_define_own_prop_2_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_object_define_own_prop_3_6 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_full_descriptor) (x5 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_3" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group25 .spec_object_define_own_prop_3_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_object_define_own_prop_4_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_attributes) (x3 : E .t_descriptor) (x4 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_4" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group25 .spec_object_define_own_prop_4_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_object_define_own_prop_5_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_attributes) (x3 : E .t_descriptor) (x4 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_5" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group25 .spec_object_define_own_prop_5_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_object_define_own_prop_6a_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_attributes) (x3 : E .t_descriptor) (x4 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_6a" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group25 .spec_object_define_own_prop_6a_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_object_define_own_prop_6b_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_attributes) (x3 : E .t_descriptor) (x4 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_6b" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group25 .spec_object_define_own_prop_6b_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_object_define_own_prop_6c_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_attributes) (x3 : E .t_descriptor) (x4 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_6c" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group25 .spec_object_define_own_prop_6c_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_object_define_own_prop_array_2_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_2" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group25 .spec_object_define_own_prop_array_2_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_object_define_own_prop_array_2_1_6 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_descriptor) (x5 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_2_1" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group25 .spec_object_define_own_prop_array_2_1_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_object_define_own_prop_array_3_5 (x0 : E .t_object_loc) (x1 : E .t_descriptor) (x2 : E .t_bool) (x3 : E .t_descriptor) (x4 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_3" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group25 .spec_object_define_own_prop_array_3_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_object_define_own_prop_array_3c_7 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E (.reply .t_int)) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_descriptor) (x6 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_3c" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val], .apply (.group25 .spec_object_define_own_prop_array_3c_7) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property .nil)))))))⟩
def spec_object_define_own_prop_array_3d_e_7 (x0 : E .t_object_loc) (x1 : E .t_out) (x2 : E .t_int) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_descriptor) (x6 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_3d_e" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val], .apply (.group25 .spec_object_define_own_prop_array_3d_e_7) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property .nil)))))))⟩
def spec_object_define_own_prop_array_3f_g_6 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_descriptor) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_3f_g" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group25 .spec_object_define_own_prop_array_3f_g_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_object_define_own_prop_array_3h_i_6 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_descriptor) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_3h_i" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group25 .spec_object_define_own_prop_array_3h_i_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_object_define_own_prop_array_3j_7 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_bool) (x6 : E .t_descriptor) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_3j" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val], .apply (.group25 .spec_object_define_own_prop_array_3j_7) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property .nil)))))))⟩
def spec_object_define_own_prop_array_3k_l_8 (x0 : E .t_object_loc) (x1 : E .t_out) (x2 : E .t_int) (x3 : E .t_int) (x4 : E .t_descriptor) (x5 : E .t_bool) (x6 : E .t_bool) (x7 : E .t_descriptor) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_3k_l" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val], .apply (.group25 .spec_object_define_own_prop_array_3k_l_8) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property (.cons x7.property .nil))))))))⟩
def spec_object_define_own_prop_array_3l_6 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_3l" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group25 .spec_object_define_own_prop_array_3l_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_object_define_own_prop_array_3l_ii_6 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_3l_ii" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group25 .spec_object_define_own_prop_array_3l_ii_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_object_define_own_prop_array_3l_ii_1_7 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_bool) (x6 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_3l_ii_1" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val], .apply (.group25 .spec_object_define_own_prop_array_3l_ii_1_7) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property .nil)))))))⟩
def spec_object_define_own_prop_array_3l_ii_2_7 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_bool) (x6 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_3l_ii_2" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val], .apply (.group25 .spec_object_define_own_prop_array_3l_ii_2_7) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property .nil)))))))⟩
def spec_object_define_own_prop_array_3l_iii_1_5 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_3l_iii_1" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group25 .spec_object_define_own_prop_array_3l_iii_1_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_object_define_own_prop_array_3l_iii_2_4 (x0 : E .t_object_loc) (x1 : E .t_descriptor) (x2 : E .t_bool) (x3 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_3l_iii_2" [x0.val, x1.val, x2.val, x3.val], .apply (.group25 .spec_object_define_own_prop_array_3l_iii_2_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_object_define_own_prop_array_3l_iii_3_3 (x0 : E .t_object_loc) (x1 : E .t_descriptor) (x2 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_3l_iii_3" [x0.val, x1.val, x2.val], .apply (.group25 .spec_object_define_own_prop_array_3l_iii_3_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_object_define_own_prop_array_3l_iii_4_3 (x0 : E .t_object_loc) (x1 : E .t_bool) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_3l_iii_4" [x0.val, x1.val, x2.val], .apply (.group25 .spec_object_define_own_prop_array_3l_iii_4_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_object_define_own_prop_array_3m_n_2 (x0 : E .t_object_loc) (x1 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_3m_n" [x0.val, x1.val], .apply (.group25 .spec_object_define_own_prop_array_3m_n_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_object_define_own_prop_array_4a_6 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_descriptor) (x5 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_4a" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group25 .spec_object_define_own_prop_array_4a_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_object_define_own_prop_array_4b_7 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.reply .t_int)) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_descriptor) (x6 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_4b" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val], .apply (.group25 .spec_object_define_own_prop_array_4b_7) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property .nil)))))))⟩
def spec_object_define_own_prop_array_4c_7 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_int) (x5 : E .t_descriptor) (x6 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_4c" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val], .apply (.group25 .spec_object_define_own_prop_array_4c_7) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property .nil)))))))⟩
def spec_object_define_own_prop_array_5_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_5" [x0.val, x1.val, x2.val, x3.val], .apply (.group26 .spec_object_define_own_prop_array_5_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_object_define_own_prop_array_branch_3_4_6 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_descriptor) (x5 : E (.reply .t_int)) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_branch_3_4" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group26 .spec_object_define_own_prop_array_branch_3_4_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_object_define_own_prop_array_branch_4_5_6 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_descriptor) (x5 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_branch_4_5" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group26 .spec_object_define_own_prop_array_branch_4_5_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_object_define_own_prop_array_branch_4_5_a_7 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.reply .t_int)) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_descriptor) (x6 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_branch_4_5_a" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val], .apply (.group26 .spec_object_define_own_prop_array_branch_4_5_a_7) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property .nil)))))))⟩
def spec_object_define_own_prop_array_branch_4_5_b_8 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_int) (x3 : E .t_out) (x4 : E .t_descriptor) (x5 : E .t_bool) (x6 : E .t_descriptor) (x7 : E .t_int) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_array_branch_4_5_b" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val], .apply (.group26 .spec_object_define_own_prop_array_branch_4_5_b_8) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property (.cons x7.property .nil))))))))⟩
def spec_object_define_own_prop_reject_1 (x0 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_reject" [x0.val], .apply (.group26 .spec_object_define_own_prop_reject_1) (.cons x0.property .nil)⟩
def spec_object_define_own_prop_write_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_attributes) (x3 : E .t_descriptor) (x4 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_define_own_prop_write" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group26 .spec_object_define_own_prop_write_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_object_delete_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_delete" [x0.val, x1.val, x2.val], .apply (.group26 .spec_object_delete_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_object_delete_1_4 (x0 : E .t_builtin_delete) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_delete_1" [x0.val, x1.val, x2.val, x3.val], .apply (.group26 .spec_object_delete_1_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_object_delete_2_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_bool) (x3 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_object_delete_2" [x0.val, x1.val, x2.val, x3.val], .apply (.group26 .spec_object_delete_2_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_object_get_2 (x0 : E .t_object_loc) (x1 : E .t_string) : E .t_ext_expr :=
  ⟨op {} "spec_object_get" [x0.val, x1.val], .apply (.group26 .spec_object_get_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_object_get_1_4 (x0 : E .t_builtin_get) (x1 : E .t_value) (x2 : E .t_object_loc) (x3 : E .t_string) : E .t_ext_expr :=
  ⟨op {} "spec_object_get_1" [x0.val, x1.val, x2.val, x3.val], .apply (.group26 .spec_object_get_1_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_object_get_2_2 (x0 : E .t_value) (x1 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_object_get_2" [x0.val, x1.val], .apply (.group26 .spec_object_get_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_object_get_3_2 (x0 : E .t_value) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_object_get_3" [x0.val, x1.val], .apply (.group26 .spec_object_get_3_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_object_get_own_prop_2 (x0 : E .t_object_loc) (x1 : E .t_string) : E (.request .t_full_descriptor) :=
  ⟨op {} "spec_object_get_own_prop" [x0.val, x1.val], .apply (.group26 .spec_object_get_own_prop_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_object_get_own_prop_1_3 (x0 : E .t_builtin_get_own_prop) (x1 : E .t_object_loc) (x2 : E .t_string) : E (.request .t_full_descriptor) :=
  ⟨op {} "spec_object_get_own_prop_1" [x0.val, x1.val, x2.val], .apply (.group26 .spec_object_get_own_prop_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_object_get_own_prop_2_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.opt .t_attributes)) : E (.request .t_full_descriptor) :=
  ⟨op {} "spec_object_get_own_prop_2" [x0.val, x1.val, x2.val], .apply (.group26 .spec_object_get_own_prop_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_object_get_prop_2 (x0 : E .t_object_loc) (x1 : E .t_string) : E (.request .t_full_descriptor) :=
  ⟨op {} "spec_object_get_prop" [x0.val, x1.val], .apply (.group26 .spec_object_get_prop_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_object_get_prop_1_3 (x0 : E .t_builtin_get_prop) (x1 : E .t_object_loc) (x2 : E .t_string) : E (.request .t_full_descriptor) :=
  ⟨op {} "spec_object_get_prop_1" [x0.val, x1.val, x2.val], .apply (.group26 .spec_object_get_prop_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_object_get_prop_2_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.reply .t_full_descriptor)) : E (.request .t_full_descriptor) :=
  ⟨op {} "spec_object_get_prop_2" [x0.val, x1.val, x2.val], .apply (.group26 .spec_object_get_prop_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_object_get_prop_3_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_value) : E (.request .t_full_descriptor) :=
  ⟨op {} "spec_object_get_prop_3" [x0.val, x1.val, x2.val], .apply (.group26 .spec_object_get_prop_3_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_object_has_instance_2 (x0 : E .t_object_loc) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_object_has_instance" [x0.val, x1.val], .apply (.group26 .spec_object_has_instance_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_object_has_instance_1_3 (x0 : E .t_builtin_has_instance) (x1 : E .t_object_loc) (x2 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_object_has_instance_1" [x0.val, x1.val, x2.val], .apply (.group26 .spec_object_has_instance_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_object_has_prop_2 (x0 : E .t_object_loc) (x1 : E .t_string) : E .t_ext_expr :=
  ⟨op {} "spec_object_has_prop" [x0.val, x1.val], .apply (.group26 .spec_object_has_prop_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_object_has_prop_1_3 (x0 : E .t_builtin_has_prop) (x1 : E .t_object_loc) (x2 : E .t_string) : E .t_ext_expr :=
  ⟨op {} "spec_object_has_prop_1" [x0.val, x1.val, x2.val], .apply (.group26 .spec_object_has_prop_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_object_has_prop_2_1 (x0 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_object_has_prop_2" [x0.val], .apply (.group26 .spec_object_has_prop_2_1) (.cons x0.property .nil)⟩
def spec_object_put_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_value) (x3 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_put" [x0.val, x1.val, x2.val, x3.val], .apply (.group26 .spec_object_put_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_object_put_1_6 (x0 : E .t_builtin_put) (x1 : E .t_value) (x2 : E .t_object_loc) (x3 : E .t_string) (x4 : E .t_value) (x5 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_object_put_1" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group26 .spec_object_put_1_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_object_put_2_6 (x0 : E .t_value) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E .t_value) (x4 : E .t_bool) (x5 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_object_put_2" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group26 .spec_object_put_2_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_object_put_3_6 (x0 : E .t_value) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E .t_value) (x4 : E .t_bool) (x5 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_object_put_3" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group26 .spec_object_put_3_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_object_put_4_6 (x0 : E .t_value) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E .t_value) (x4 : E .t_bool) (x5 : E (.reply .t_full_descriptor)) : E .t_ext_expr :=
  ⟨op {} "spec_object_put_4" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group26 .spec_object_put_4_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def spec_object_put_5_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_object_put_5" [x0.val], .apply (.group26 .spec_object_put_5_1) (.cons x0.property .nil)⟩
def spec_prim_new_object_1 (x0 : E .t_prim) : E .t_ext_expr :=
  ⟨op {} "spec_prim_new_object" [x0.val], .apply (.group27 .spec_prim_new_object_1) (.cons x0.property .nil)⟩
def spec_prim_value_get_2 (x0 : E .t_value) (x1 : E .t_string) : E .t_ext_expr :=
  ⟨op {} "spec_prim_value_get" [x0.val, x1.val], .apply (.group27 .spec_prim_value_get_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_prim_value_get_1_3 (x0 : E .t_value) (x1 : E .t_string) (x2 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_prim_value_get_1" [x0.val, x1.val, x2.val], .apply (.group27 .spec_prim_value_get_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_prim_value_put_4 (x0 : E .t_value) (x1 : E .t_string) (x2 : E .t_value) (x3 : E .t_bool) : E .t_ext_expr :=
  ⟨op {} "spec_prim_value_put" [x0.val, x1.val, x2.val, x3.val], .apply (.group27 .spec_prim_value_put_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def spec_prim_value_put_1_5 (x0 : E .t_prim) (x1 : E .t_string) (x2 : E .t_value) (x3 : E .t_bool) (x4 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_prim_value_put_1" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group27 .spec_prim_value_put_1_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def spec_put_value_2 (x0 : E .t_resvalue) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_put_value" [x0.val, x1.val], .apply (.group27 .spec_put_value_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_returns_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_returns" [x0.val], .apply (.group27 .spec_returns_1) (.cons x0.property .nil)⟩
def spec_string_get_own_prop_1_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.reply .t_full_descriptor)) : E (.request .t_full_descriptor) :=
  ⟨op {} "spec_string_get_own_prop_1" [x0.val, x1.val, x2.val], .apply (.group27 .spec_string_get_own_prop_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_string_get_own_prop_2_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.reply .t_int)) : E (.request .t_full_descriptor) :=
  ⟨op {} "spec_string_get_own_prop_2" [x0.val, x1.val, x2.val], .apply (.group27 .spec_string_get_own_prop_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_string_get_own_prop_3_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_out) : E (.request .t_full_descriptor) :=
  ⟨op {} "spec_string_get_own_prop_3" [x0.val, x1.val, x2.val], .apply (.group27 .spec_string_get_own_prop_3_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_string_get_own_prop_4_2 (x0 : E .t_string) (x1 : E .t_string) : E (.request .t_full_descriptor) :=
  ⟨op {} "spec_string_get_own_prop_4" [x0.val, x1.val], .apply (.group27 .spec_string_get_own_prop_4_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_string_get_own_prop_5_2 (x0 : E .t_string) (x1 : E (.reply .t_int)) : E (.request .t_full_descriptor) :=
  ⟨op {} "spec_string_get_own_prop_5" [x0.val, x1.val], .apply (.group27 .spec_string_get_own_prop_5_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_string_get_own_prop_6_3 (x0 : E .t_string) (x1 : E .t_int) (x2 : E .t_int) : E (.request .t_full_descriptor) :=
  ⟨op {} "spec_string_get_own_prop_6" [x0.val, x1.val, x2.val], .apply (.group27 .spec_string_get_own_prop_6_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_to_boolean_0 : E .t_conv :=
  ⟨op {} "spec_to_boolean" [], .apply (.group27 .spec_to_boolean_0) .nil⟩
def spec_to_boolean_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_to_boolean" [x0.val], .apply (.group27 .spec_to_boolean_1) (.cons x0.property .nil)⟩
def spec_to_descriptor_1 (x0 : E .t_value) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor" [x0.val], .apply (.group27 .spec_to_descriptor_1) (.cons x0.property .nil)⟩
def spec_to_descriptor_1a_2 (x0 : E .t_object_loc) (x1 : E .t_descriptor) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor_1a" [x0.val, x1.val], .apply (.group27 .spec_to_descriptor_1a_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_to_descriptor_1b_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor_1b" [x0.val, x1.val, x2.val], .apply (.group27 .spec_to_descriptor_1b_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_to_descriptor_1c_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor_1c" [x0.val, x1.val, x2.val], .apply (.group27 .spec_to_descriptor_1c_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_to_descriptor_2a_2 (x0 : E .t_object_loc) (x1 : E .t_descriptor) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor_2a" [x0.val, x1.val], .apply (.group27 .spec_to_descriptor_2a_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_to_descriptor_2b_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor_2b" [x0.val, x1.val, x2.val], .apply (.group27 .spec_to_descriptor_2b_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_to_descriptor_2c_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor_2c" [x0.val, x1.val, x2.val], .apply (.group27 .spec_to_descriptor_2c_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_to_descriptor_3a_2 (x0 : E .t_object_loc) (x1 : E .t_descriptor) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor_3a" [x0.val, x1.val], .apply (.group27 .spec_to_descriptor_3a_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_to_descriptor_3b_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor_3b" [x0.val, x1.val, x2.val], .apply (.group27 .spec_to_descriptor_3b_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_to_descriptor_3c_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor_3c" [x0.val, x1.val, x2.val], .apply (.group27 .spec_to_descriptor_3c_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_to_descriptor_4a_2 (x0 : E .t_object_loc) (x1 : E .t_descriptor) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor_4a" [x0.val, x1.val], .apply (.group27 .spec_to_descriptor_4a_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_to_descriptor_4b_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor_4b" [x0.val, x1.val, x2.val], .apply (.group27 .spec_to_descriptor_4b_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_to_descriptor_4c_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor_4c" [x0.val, x1.val, x2.val], .apply (.group27 .spec_to_descriptor_4c_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_to_descriptor_5a_2 (x0 : E .t_object_loc) (x1 : E .t_descriptor) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor_5a" [x0.val, x1.val], .apply (.group27 .spec_to_descriptor_5a_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_to_descriptor_5b_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor_5b" [x0.val, x1.val, x2.val], .apply (.group27 .spec_to_descriptor_5b_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_to_descriptor_5c_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor_5c" [x0.val, x1.val, x2.val], .apply (.group27 .spec_to_descriptor_5c_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_to_descriptor_6a_2 (x0 : E .t_object_loc) (x1 : E .t_descriptor) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor_6a" [x0.val, x1.val], .apply (.group27 .spec_to_descriptor_6a_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_to_descriptor_6b_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor_6b" [x0.val, x1.val, x2.val], .apply (.group28 .spec_to_descriptor_6b_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_to_descriptor_6c_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor_6c" [x0.val, x1.val, x2.val], .apply (.group28 .spec_to_descriptor_6c_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def spec_to_descriptor_7_2 (x0 : E .t_object_loc) (x1 : E .t_descriptor) : E (.request .t_descriptor) :=
  ⟨op {} "spec_to_descriptor_7" [x0.val, x1.val], .apply (.group28 .spec_to_descriptor_7_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_to_int32_0 : E .t_specfn :=
  ⟨op {} "spec_to_int32" [], .apply (.group28 .spec_to_int32_0) .nil⟩
def spec_to_int32_1 (x0 : E .t_value) : E (.request .t_int) :=
  ⟨op {} "spec_to_int32" [x0.val], .apply (.group28 .spec_to_int32_1) (.cons x0.property .nil)⟩
def spec_to_int32_1_1 (x0 : E .t_out) : E (.request .t_int) :=
  ⟨op {} "spec_to_int32_1" [x0.val], .apply (.group28 .spec_to_int32_1_1) (.cons x0.property .nil)⟩
def spec_to_integer_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_to_integer" [x0.val], .apply (.group28 .spec_to_integer_1) (.cons x0.property .nil)⟩
def spec_to_integer_1_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_to_integer_1" [x0.val], .apply (.group28 .spec_to_integer_1_1) (.cons x0.property .nil)⟩
def spec_to_number_0 : E .t_conv :=
  ⟨op {} "spec_to_number" [], .apply (.group28 .spec_to_number_0) .nil⟩
def spec_to_number_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_to_number" [x0.val], .apply (.group28 .spec_to_number_1) (.cons x0.property .nil)⟩
def spec_to_number_1_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_to_number_1" [x0.val], .apply (.group28 .spec_to_number_1_1) (.cons x0.property .nil)⟩
def spec_to_object_0 : E .t_conv :=
  ⟨op {} "spec_to_object" [], .apply (.group28 .spec_to_object_0) .nil⟩
def spec_to_object_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_to_object" [x0.val], .apply (.group28 .spec_to_object_1) (.cons x0.property .nil)⟩
def spec_to_primitive_2 (x0 : E .t_value) (x1 : E (.opt .t_preftype)) : E .t_ext_expr :=
  ⟨op {} "spec_to_primitive" [x0.val, x1.val], .apply (.group28 .spec_to_primitive_2) (.cons x0.property (.cons x1.property .nil))⟩
def spec_to_primitive_auto_0 : E .t_conv :=
  ⟨op {} "spec_to_primitive_auto" [], .apply (.group28 .spec_to_primitive_auto_0) .nil⟩
def spec_to_string_1 (x0 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "spec_to_string" [x0.val], .apply (.group28 .spec_to_string_1) (.cons x0.property .nil)⟩
def spec_to_string_1_1 (x0 : E .t_out) : E .t_ext_expr :=
  ⟨op {} "spec_to_string_1" [x0.val], .apply (.group28 .spec_to_string_1_1) (.cons x0.property .nil)⟩
def spec_to_uint32_0 : E .t_specfn :=
  ⟨op {} "spec_to_uint32" [], .apply (.group28 .spec_to_uint32_0) .nil⟩
def spec_to_uint32_1 (x0 : E .t_value) : E (.request .t_int) :=
  ⟨op {} "spec_to_uint32" [x0.val], .apply (.group28 .spec_to_uint32_1) (.cons x0.property .nil)⟩
def spec_to_uint32_1_1 (x0 : E .t_out) : E (.request .t_int) :=
  ⟨op {} "spec_to_uint32_1" [x0.val], .apply (.group28 .spec_to_uint32_1_1) (.cons x0.property .nil)⟩
def stat_block_1 (x0 : E (.seq .t_stat)) : E .t_stat :=
  ⟨op {} "stat_block" [x0.val], .apply (.group28 .stat_block_1) (.cons x0.property .nil)⟩
def stat_block_1_2 (x0 : E .t_out) (x1 : E .t_stat) : E .t_ext_stat :=
  ⟨op {} "stat_block_1" [x0.val, x1.val], .apply (.group28 .stat_block_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def stat_block_2_2 (x0 : E .t_resvalue) (x1 : E .t_out) : E .t_ext_stat :=
  ⟨op {} "stat_block_2" [x0.val, x1.val], .apply (.group28 .stat_block_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def stat_break_1 (x0 : E .t_label) : E .t_stat :=
  ⟨op {} "stat_break" [x0.val], .apply (.group28 .stat_break_1) (.cons x0.property .nil)⟩
def stat_continue_1 (x0 : E .t_label) : E .t_stat :=
  ⟨op {} "stat_continue" [x0.val], .apply (.group28 .stat_continue_1) (.cons x0.property .nil)⟩
def stat_debugger_0 : E .t_stat :=
  ⟨op {} "stat_debugger" [], .apply (.group28 .stat_debugger_0) .nil⟩
def stat_do_while_3 (x0 : E (.seq .t_label)) (x1 : E .t_stat) (x2 : E .t_expr) : E .t_stat :=
  ⟨op {} "stat_do_while" [x0.val, x1.val, x2.val], .apply (.group28 .stat_do_while_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def stat_do_while_1_4 (x0 : E (.seq .t_label)) (x1 : E .t_stat) (x2 : E .t_expr) (x3 : E .t_resvalue) : E .t_ext_stat :=
  ⟨op {} "stat_do_while_1" [x0.val, x1.val, x2.val, x3.val], .apply (.group28 .stat_do_while_1_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def stat_do_while_2_5 (x0 : E (.seq .t_label)) (x1 : E .t_stat) (x2 : E .t_expr) (x3 : E .t_resvalue) (x4 : E .t_out) : E .t_ext_stat :=
  ⟨op {} "stat_do_while_2" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group28 .stat_do_while_2_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def stat_do_while_3_5 (x0 : E (.seq .t_label)) (x1 : E .t_stat) (x2 : E .t_expr) (x3 : E .t_resvalue) (x4 : E .t_res) : E .t_ext_stat :=
  ⟨op {} "stat_do_while_3" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group28 .stat_do_while_3_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def stat_do_while_4_5 (x0 : E (.seq .t_label)) (x1 : E .t_stat) (x2 : E .t_expr) (x3 : E .t_resvalue) (x4 : E .t_res) : E .t_ext_stat :=
  ⟨op {} "stat_do_while_4" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group28 .stat_do_while_4_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def stat_do_while_5_5 (x0 : E (.seq .t_label)) (x1 : E .t_stat) (x2 : E .t_expr) (x3 : E .t_resvalue) (x4 : E .t_res) : E .t_ext_stat :=
  ⟨op {} "stat_do_while_5" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group28 .stat_do_while_5_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def stat_do_while_6_4 (x0 : E (.seq .t_label)) (x1 : E .t_stat) (x2 : E .t_expr) (x3 : E .t_resvalue) : E .t_ext_stat :=
  ⟨op {} "stat_do_while_6" [x0.val, x1.val, x2.val, x3.val], .apply (.group29 .stat_do_while_6_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def stat_do_while_7_5 (x0 : E (.seq .t_label)) (x1 : E .t_stat) (x2 : E .t_expr) (x3 : E .t_resvalue) (x4 : E (.reply .t_value)) : E .t_ext_stat :=
  ⟨op {} "stat_do_while_7" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group29 .stat_do_while_7_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def stat_expr_1 (x0 : E .t_expr) : E .t_stat :=
  ⟨op {} "stat_expr" [x0.val], .apply (.group29 .stat_expr_1) (.cons x0.property .nil)⟩
def stat_expr_1_1 (x0 : E (.reply .t_value)) : E .t_ext_stat :=
  ⟨op {} "stat_expr_1" [x0.val], .apply (.group29 .stat_expr_1_1) (.cons x0.property .nil)⟩
def stat_for_5 (x0 : E (.seq .t_label)) (x1 : E (.opt .t_expr)) (x2 : E (.opt .t_expr)) (x3 : E (.opt .t_expr)) (x4 : E .t_stat) : E .t_stat :=
  ⟨op {} "stat_for" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group29 .stat_for_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def stat_for_1_5 (x0 : E (.seq .t_label)) (x1 : E (.reply .t_value)) (x2 : E (.opt .t_expr)) (x3 : E (.opt .t_expr)) (x4 : E .t_stat) : E .t_ext_stat :=
  ⟨op {} "stat_for_1" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group29 .stat_for_1_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def stat_for_2_5 (x0 : E (.seq .t_label)) (x1 : E .t_resvalue) (x2 : E (.opt .t_expr)) (x3 : E (.opt .t_expr)) (x4 : E .t_stat) : E .t_ext_stat :=
  ⟨op {} "stat_for_2" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group29 .stat_for_2_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def stat_for_3_6 (x0 : E (.seq .t_label)) (x1 : E .t_resvalue) (x2 : E .t_expr) (x3 : E (.reply .t_value)) (x4 : E (.opt .t_expr)) (x5 : E .t_stat) : E .t_ext_stat :=
  ⟨op {} "stat_for_3" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group29 .stat_for_3_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def stat_for_4_5 (x0 : E (.seq .t_label)) (x1 : E .t_resvalue) (x2 : E (.opt .t_expr)) (x3 : E (.opt .t_expr)) (x4 : E .t_stat) : E .t_ext_stat :=
  ⟨op {} "stat_for_4" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group29 .stat_for_4_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def stat_for_5_6 (x0 : E (.seq .t_label)) (x1 : E .t_resvalue) (x2 : E (.opt .t_expr)) (x3 : E .t_out) (x4 : E (.opt .t_expr)) (x5 : E .t_stat) : E .t_ext_stat :=
  ⟨op {} "stat_for_5" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group29 .stat_for_5_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def stat_for_6_6 (x0 : E (.seq .t_label)) (x1 : E .t_resvalue) (x2 : E (.opt .t_expr)) (x3 : E (.opt .t_expr)) (x4 : E .t_stat) (x5 : E .t_res) : E .t_ext_stat :=
  ⟨op {} "stat_for_6" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group29 .stat_for_6_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def stat_for_7_6 (x0 : E (.seq .t_label)) (x1 : E .t_resvalue) (x2 : E (.opt .t_expr)) (x3 : E (.opt .t_expr)) (x4 : E .t_stat) (x5 : E .t_res) : E .t_ext_stat :=
  ⟨op {} "stat_for_7" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group29 .stat_for_7_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def stat_for_8_5 (x0 : E (.seq .t_label)) (x1 : E .t_resvalue) (x2 : E (.opt .t_expr)) (x3 : E (.opt .t_expr)) (x4 : E .t_stat) : E .t_ext_stat :=
  ⟨op {} "stat_for_8" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group29 .stat_for_8_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def stat_for_9_6 (x0 : E (.seq .t_label)) (x1 : E .t_resvalue) (x2 : E (.opt .t_expr)) (x3 : E .t_expr) (x4 : E (.reply .t_value)) (x5 : E .t_stat) : E .t_ext_stat :=
  ⟨op {} "stat_for_9" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group29 .stat_for_9_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def stat_for_var_5 (x0 : E (.seq .t_label)) (x1 : E (.seq (.pair .t_string (.opt .t_expr)))) (x2 : E (.opt .t_expr)) (x3 : E (.opt .t_expr)) (x4 : E .t_stat) : E .t_stat :=
  ⟨op {} "stat_for_var" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group29 .stat_for_var_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def stat_for_var_1_5 (x0 : E .t_out) (x1 : E (.seq .t_label)) (x2 : E (.opt .t_expr)) (x3 : E (.opt .t_expr)) (x4 : E .t_stat) : E .t_ext_stat :=
  ⟨op {} "stat_for_var_1" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group29 .stat_for_var_1_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def stat_if_3 (x0 : E .t_expr) (x1 : E .t_stat) (x2 : E (.opt .t_stat)) : E .t_stat :=
  ⟨op {} "stat_if" [x0.val, x1.val, x2.val], .apply (.group29 .stat_if_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def stat_if_1_3 (x0 : E (.reply .t_value)) (x1 : E .t_stat) (x2 : E (.opt .t_stat)) : E .t_ext_stat :=
  ⟨op {} "stat_if_1" [x0.val, x1.val, x2.val], .apply (.group29 .stat_if_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def stat_label_2 (x0 : E .t_string) (x1 : E .t_stat) : E .t_stat :=
  ⟨op {} "stat_label" [x0.val, x1.val], .apply (.group29 .stat_label_2) (.cons x0.property (.cons x1.property .nil))⟩
def stat_label_1_2 (x0 : E .t_label) (x1 : E .t_out) : E .t_ext_stat :=
  ⟨op {} "stat_label_1" [x0.val, x1.val], .apply (.group29 .stat_label_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def stat_return_1 (x0 : E (.opt .t_expr)) : E .t_stat :=
  ⟨op {} "stat_return" [x0.val], .apply (.group29 .stat_return_1) (.cons x0.property .nil)⟩
def stat_return_1_1 (x0 : E (.reply .t_value)) : E .t_ext_stat :=
  ⟨op {} "stat_return_1" [x0.val], .apply (.group29 .stat_return_1_1) (.cons x0.property .nil)⟩
def stat_switch_3 (x0 : E (.seq .t_label)) (x1 : E .t_expr) (x2 : E .t_switchbody) : E .t_stat :=
  ⟨op {} "stat_switch" [x0.val, x1.val, x2.val], .apply (.group29 .stat_switch_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def stat_switch_1_3 (x0 : E (.reply .t_value)) (x1 : E (.seq .t_label)) (x2 : E .t_switchbody) : E .t_ext_stat :=
  ⟨op {} "stat_switch_1" [x0.val, x1.val, x2.val], .apply (.group29 .stat_switch_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def stat_switch_2_2 (x0 : E .t_out) (x1 : E (.seq .t_label)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_2" [x0.val, x1.val], .apply (.group29 .stat_switch_2_2) (.cons x0.property (.cons x1.property .nil))⟩
def stat_switch_default_5_4 (x0 : E .t_value) (x1 : E .t_resvalue) (x2 : E (.seq .t_stat)) (x3 : E (.seq .t_switchclause)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_default_5" [x0.val, x1.val, x2.val, x3.val], .apply (.group29 .stat_switch_default_5_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def stat_switch_default_6_2 (x0 : E .t_out) (x1 : E (.seq .t_switchclause)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_default_6" [x0.val, x1.val], .apply (.group29 .stat_switch_default_6_2) (.cons x0.property (.cons x1.property .nil))⟩
def stat_switch_default_7_2 (x0 : E .t_resvalue) (x1 : E (.seq .t_switchclause)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_default_7" [x0.val, x1.val], .apply (.group29 .stat_switch_default_7_2) (.cons x0.property (.cons x1.property .nil))⟩
def stat_switch_default_8_3 (x0 : E .t_resvalue) (x1 : E .t_out) (x2 : E (.seq .t_switchclause)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_default_8" [x0.val, x1.val, x2.val], .apply (.group29 .stat_switch_default_8_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def stat_switch_default_A_1_6 (x0 : E .t_bool) (x1 : E .t_value) (x2 : E .t_resvalue) (x3 : E (.seq .t_switchclause)) (x4 : E (.seq .t_stat)) (x5 : E (.seq .t_switchclause)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_default_A_1" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group29 .stat_switch_default_A_1_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def stat_switch_default_A_2_7 (x0 : E (.reply .t_value)) (x1 : E .t_value) (x2 : E .t_resvalue) (x3 : E (.seq .t_stat)) (x4 : E (.seq .t_switchclause)) (x5 : E (.seq .t_stat)) (x6 : E (.seq .t_switchclause)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_default_A_2" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val], .apply (.group29 .stat_switch_default_A_2_7) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property .nil)))))))⟩
def stat_switch_default_A_3_7 (x0 : E .t_bool) (x1 : E .t_value) (x2 : E .t_resvalue) (x3 : E (.seq .t_stat)) (x4 : E (.seq .t_switchclause)) (x5 : E (.seq .t_stat)) (x6 : E (.seq .t_switchclause)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_default_A_3" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val], .apply (.group29 .stat_switch_default_A_3_7) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property (.cons x6.property .nil)))))))⟩
def stat_switch_default_A_4_6 (x0 : E .t_resvalue) (x1 : E .t_value) (x2 : E (.seq .t_stat)) (x3 : E (.seq .t_switchclause)) (x4 : E (.seq .t_stat)) (x5 : E (.seq .t_switchclause)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_default_A_4" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group30 .stat_switch_default_A_4_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def stat_switch_default_A_5_6 (x0 : E .t_resvalue) (x1 : E .t_out) (x2 : E .t_value) (x3 : E (.seq .t_switchclause)) (x4 : E (.seq .t_stat)) (x5 : E (.seq .t_switchclause)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_default_A_5" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group30 .stat_switch_default_A_5_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def stat_switch_default_B_1_4 (x0 : E .t_value) (x1 : E .t_resvalue) (x2 : E (.seq .t_stat)) (x3 : E (.seq .t_switchclause)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_default_B_1" [x0.val, x1.val, x2.val, x3.val], .apply (.group30 .stat_switch_default_B_1_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def stat_switch_default_B_2_6 (x0 : E (.reply .t_value)) (x1 : E .t_value) (x2 : E .t_resvalue) (x3 : E (.seq .t_stat)) (x4 : E (.seq .t_stat)) (x5 : E (.seq .t_switchclause)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_default_B_2" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group30 .stat_switch_default_B_2_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def stat_switch_default_B_3_6 (x0 : E .t_bool) (x1 : E .t_value) (x2 : E .t_resvalue) (x3 : E (.seq .t_stat)) (x4 : E (.seq .t_stat)) (x5 : E (.seq .t_switchclause)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_default_B_3" [x0.val, x1.val, x2.val, x3.val, x4.val, x5.val], .apply (.group30 .stat_switch_default_B_3_6) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property (.cons x5.property .nil))))))⟩
def stat_switch_default_B_4_3 (x0 : E .t_out) (x1 : E (.seq .t_stat)) (x2 : E (.seq .t_switchclause)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_default_B_4" [x0.val, x1.val, x2.val], .apply (.group30 .stat_switch_default_B_4_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def stat_switch_nodefault_1_3 (x0 : E .t_value) (x1 : E .t_resvalue) (x2 : E (.seq .t_switchclause)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_nodefault_1" [x0.val, x1.val, x2.val], .apply (.group30 .stat_switch_nodefault_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def stat_switch_nodefault_2_5 (x0 : E (.reply .t_value)) (x1 : E .t_value) (x2 : E .t_resvalue) (x3 : E (.seq .t_stat)) (x4 : E (.seq .t_switchclause)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_nodefault_2" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group30 .stat_switch_nodefault_2_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def stat_switch_nodefault_3_5 (x0 : E .t_bool) (x1 : E .t_value) (x2 : E .t_resvalue) (x3 : E (.seq .t_stat)) (x4 : E (.seq .t_switchclause)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_nodefault_3" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group30 .stat_switch_nodefault_3_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def stat_switch_nodefault_4_2 (x0 : E .t_out) (x1 : E (.seq .t_switchclause)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_nodefault_4" [x0.val, x1.val], .apply (.group30 .stat_switch_nodefault_4_2) (.cons x0.property (.cons x1.property .nil))⟩
def stat_switch_nodefault_5_2 (x0 : E .t_resvalue) (x1 : E (.seq .t_switchclause)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_nodefault_5" [x0.val, x1.val], .apply (.group30 .stat_switch_nodefault_5_2) (.cons x0.property (.cons x1.property .nil))⟩
def stat_switch_nodefault_6_3 (x0 : E .t_resvalue) (x1 : E .t_out) (x2 : E (.seq .t_switchclause)) : E .t_ext_stat :=
  ⟨op {} "stat_switch_nodefault_6" [x0.val, x1.val, x2.val], .apply (.group30 .stat_switch_nodefault_6_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def stat_throw_1 (x0 : E .t_expr) : E .t_stat :=
  ⟨op {} "stat_throw" [x0.val], .apply (.group30 .stat_throw_1) (.cons x0.property .nil)⟩
def stat_throw_1_1 (x0 : E (.reply .t_value)) : E .t_ext_stat :=
  ⟨op {} "stat_throw_1" [x0.val], .apply (.group30 .stat_throw_1_1) (.cons x0.property .nil)⟩
def stat_try_3 (x0 : E .t_stat) (x1 : E (.opt (.pair .t_string .t_stat))) (x2 : E (.opt .t_stat)) : E .t_stat :=
  ⟨op {} "stat_try" [x0.val, x1.val, x2.val], .apply (.group30 .stat_try_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def stat_try_1_3 (x0 : E .t_out) (x1 : E (.opt (.pair .t_string .t_stat))) (x2 : E (.opt .t_stat)) : E .t_ext_stat :=
  ⟨op {} "stat_try_1" [x0.val, x1.val, x2.val], .apply (.group30 .stat_try_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def stat_try_2_4 (x0 : E .t_out) (x1 : E (.seq .t_env_loc)) (x2 : E .t_stat) (x3 : E (.opt .t_stat)) : E .t_ext_stat :=
  ⟨op {} "stat_try_2" [x0.val, x1.val, x2.val, x3.val], .apply (.group30 .stat_try_2_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def stat_try_3_2 (x0 : E .t_out) (x1 : E (.opt .t_stat)) : E .t_ext_stat :=
  ⟨op {} "stat_try_3" [x0.val, x1.val], .apply (.group30 .stat_try_3_2) (.cons x0.property (.cons x1.property .nil))⟩
def stat_try_4_2 (x0 : E .t_res) (x1 : E (.opt .t_stat)) : E .t_ext_stat :=
  ⟨op {} "stat_try_4" [x0.val, x1.val], .apply (.group30 .stat_try_4_2) (.cons x0.property (.cons x1.property .nil))⟩
def stat_try_5_2 (x0 : E .t_res) (x1 : E .t_out) : E .t_ext_stat :=
  ⟨op {} "stat_try_5" [x0.val, x1.val], .apply (.group30 .stat_try_5_2) (.cons x0.property (.cons x1.property .nil))⟩
def stat_var_decl_1 (x0 : E (.seq (.pair .t_string (.opt .t_expr)))) : E .t_stat :=
  ⟨op {} "stat_var_decl" [x0.val], .apply (.group30 .stat_var_decl_1) (.cons x0.property .nil)⟩
def stat_var_decl_1_2 (x0 : E .t_out) (x1 : E (.seq (.pair .t_string (.opt .t_expr)))) : E .t_ext_stat :=
  ⟨op {} "stat_var_decl_1" [x0.val, x1.val], .apply (.group30 .stat_var_decl_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def stat_var_decl_item_1 (x0 : E (.pair .t_string (.opt .t_expr))) : E .t_ext_stat :=
  ⟨op {} "stat_var_decl_item" [x0.val], .apply (.group30 .stat_var_decl_item_1) (.cons x0.property .nil)⟩
def stat_var_decl_item_1_3 (x0 : E .t_string) (x1 : E (.reply .t_ref)) (x2 : E .t_expr) : E .t_ext_stat :=
  ⟨op {} "stat_var_decl_item_1" [x0.val, x1.val, x2.val], .apply (.group30 .stat_var_decl_item_1_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def stat_var_decl_item_2_3 (x0 : E .t_string) (x1 : E .t_ref) (x2 : E (.reply .t_value)) : E .t_ext_stat :=
  ⟨op {} "stat_var_decl_item_2" [x0.val, x1.val, x2.val], .apply (.group30 .stat_var_decl_item_2_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def stat_var_decl_item_3_2 (x0 : E .t_string) (x1 : E .t_out) : E .t_ext_stat :=
  ⟨op {} "stat_var_decl_item_3" [x0.val, x1.val], .apply (.group30 .stat_var_decl_item_3_2) (.cons x0.property (.cons x1.property .nil))⟩
def stat_while_3 (x0 : E (.seq .t_label)) (x1 : E .t_expr) (x2 : E .t_stat) : E .t_stat :=
  ⟨op {} "stat_while" [x0.val, x1.val, x2.val], .apply (.group30 .stat_while_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def stat_while_1_4 (x0 : E (.seq .t_label)) (x1 : E .t_expr) (x2 : E .t_stat) (x3 : E .t_resvalue) : E .t_ext_stat :=
  ⟨op {} "stat_while_1" [x0.val, x1.val, x2.val, x3.val], .apply (.group30 .stat_while_1_4) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property .nil))))⟩
def stat_while_2_5 (x0 : E (.seq .t_label)) (x1 : E .t_expr) (x2 : E .t_stat) (x3 : E .t_resvalue) (x4 : E (.reply .t_value)) : E .t_ext_stat :=
  ⟨op {} "stat_while_2" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group30 .stat_while_2_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def stat_while_3_5 (x0 : E (.seq .t_label)) (x1 : E .t_expr) (x2 : E .t_stat) (x3 : E .t_resvalue) (x4 : E .t_out) : E .t_ext_stat :=
  ⟨op {} "stat_while_3" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group30 .stat_while_3_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def stat_while_4_5 (x0 : E (.seq .t_label)) (x1 : E .t_expr) (x2 : E .t_stat) (x3 : E .t_resvalue) (x4 : E .t_res) : E .t_ext_stat :=
  ⟨op {} "stat_while_4" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group30 .stat_while_4_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def stat_while_5_5 (x0 : E (.seq .t_label)) (x1 : E .t_expr) (x2 : E .t_stat) (x3 : E .t_resvalue) (x4 : E .t_res) : E .t_ext_stat :=
  ⟨op {} "stat_while_5" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group30 .stat_while_5_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def stat_while_6_5 (x0 : E (.seq .t_label)) (x1 : E .t_expr) (x2 : E .t_stat) (x3 : E .t_resvalue) (x4 : E .t_res) : E .t_ext_stat :=
  ⟨op {} "stat_while_6" [x0.val, x1.val, x2.val, x3.val, x4.val], .apply (.group31 .stat_while_6_5) (.cons x0.property (.cons x1.property (.cons x2.property (.cons x3.property (.cons x4.property .nil)))))⟩
def stat_with_2 (x0 : E .t_expr) (x1 : E .t_stat) : E .t_stat :=
  ⟨op {} "stat_with" [x0.val, x1.val], .apply (.group31 .stat_with_2) (.cons x0.property (.cons x1.property .nil))⟩
def stat_with_1_2 (x0 : E .t_stat) (x1 : E (.reply .t_value)) : E .t_ext_stat :=
  ⟨op {} "stat_with_1" [x0.val, x1.val], .apply (.group31 .stat_with_1_2) (.cons x0.property (.cons x1.property .nil))⟩
def switchbody_nodefault_1 (x0 : E (.seq .t_switchclause)) : E .t_switchbody :=
  ⟨op {} "switchbody_nodefault" [x0.val], .apply (.group31 .switchbody_nodefault_1) (.cons x0.property .nil)⟩
def switchbody_withdefault_3 (x0 : E (.seq .t_switchclause)) (x1 : E (.seq .t_stat)) (x2 : E (.seq .t_switchclause)) : E .t_switchbody :=
  ⟨op {} "switchbody_withdefault" [x0.val, x1.val, x2.val], .apply (.group31 .switchbody_withdefault_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def switchclause_intro_2 (x0 : E .t_expr) (x1 : E (.seq .t_stat)) : E .t_switchclause :=
  ⟨op {} "switchclause_intro" [x0.val, x1.val], .apply (.group31 .switchclause_intro_2) (.cons x0.property (.cons x1.property .nil))⟩
def type_bool_0 : E .t_type :=
  ⟨op {} "type_bool" [], .apply (.group31 .type_bool_0) .nil⟩
def type_null_0 : E .t_type :=
  ⟨op {} "type_null" [], .apply (.group31 .type_null_0) .nil⟩
def type_number_0 : E .t_type :=
  ⟨op {} "type_number" [], .apply (.group31 .type_number_0) .nil⟩
def type_object_0 : E .t_type :=
  ⟨op {} "type_object" [], .apply (.group31 .type_object_0) .nil⟩
def type_string_0 : E .t_type :=
  ⟨op {} "type_string" [], .apply (.group31 .type_string_0) .nil⟩
def type_undef_0 : E .t_type :=
  ⟨op {} "type_undef" [], .apply (.group31 .type_undef_0) .nil⟩
def unary_op_add_0 : E .t_unary_op :=
  ⟨op {} "unary_op_add" [], .apply (.group31 .unary_op_add_0) .nil⟩
def unary_op_bitwise_not_0 : E .t_unary_op :=
  ⟨op {} "unary_op_bitwise_not" [], .apply (.group31 .unary_op_bitwise_not_0) .nil⟩
def unary_op_delete_0 : E .t_unary_op :=
  ⟨op {} "unary_op_delete" [], .apply (.group31 .unary_op_delete_0) .nil⟩
def unary_op_neg_0 : E .t_unary_op :=
  ⟨op {} "unary_op_neg" [], .apply (.group31 .unary_op_neg_0) .nil⟩
def unary_op_not_0 : E .t_unary_op :=
  ⟨op {} "unary_op_not" [], .apply (.group31 .unary_op_not_0) .nil⟩
def unary_op_typeof_0 : E .t_unary_op :=
  ⟨op {} "unary_op_typeof" [], .apply (.group31 .unary_op_typeof_0) .nil⟩
def unary_op_void_0 : E .t_unary_op :=
  ⟨op {} "unary_op_void" [], .apply (.group31 .unary_op_void_0) .nil⟩
def value_object_1 (x0 : E .t_object_loc) : E .t_value :=
  ⟨op {} "value_object" [x0.val], .apply (.group31 .value_object_1) (.cons x0.property .nil)⟩
def value_prim_1 (x0 : E .t_prim) : E .t_value :=
  ⟨op {} "value_prim" [x0.val], .apply (.group31 .value_prim_1) (.cons x0.property .nil)⟩
def apply_2 (x0 : E .t_unary) (x1 : E .t_number) : E .t_number :=
  ⟨op {} "apply" [x0.val, x1.val], .apply (.group31 .apply_2) (.cons x0.property (.cons x1.property .nil))⟩
def apply_3 (x0 : E .t_math) (x1 : E .t_number) (x2 : E .t_number) : E .t_number :=
  ⟨op {} "apply" [x0.val, x1.val, x2.val], .apply (.group31 .apply_3) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def alt0 (x0 : E .t_conv) (x1 : E .t_value) : E .t_ext_expr :=
  ⟨op {} "apply" [x0.val, x1.val], .apply (.group31 .alt0) (.cons x0.property (.cons x1.property .nil))⟩
def alt1 (x0 : E .t_specfn) (x1 : E .t_value) : E (.request .t_int) :=
  ⟨op {} "apply" [x0.val, x1.val], .apply (.group31 .alt1) (.cons x0.property (.cons x1.property .nil))⟩
def alt2 (x0 : E .t_bits) (x1 : E .t_int) (x2 : E .t_int) : E .t_int :=
  ⟨op {} "apply" [x0.val, x1.val, x2.val], .apply (.group31 .alt2) (.cons x0.property (.cons x1.property (.cons x2.property .nil)))⟩
def alt3 (x0 : E .t_string) (x1 : E .t_string) : E .t_string :=
  ⟨op {} "++" [x0.val, x1.val], .apply (.group31 .alt3) (.cons x0.property (.cons x1.property .nil))⟩
end F
instance : Coe (E .t_expr) (E .t_ext_expr) := ⟨fun a => ⟨a.val, .basicExpr a.property⟩⟩
instance : Coe (E .t_stat) (E .t_ext_stat) := ⟨fun a => ⟨a.val, .basicStat a.property⟩⟩
instance : Coe (E .t_prog) (E .t_ext_prog) := ⟨fun a => ⟨a.val, .basicProg a.property⟩⟩
instance : Coe (E .t_prealloc) (E .t_object_loc) := ⟨fun a => ⟨a.val, .builtin a.property⟩⟩
instance : Coe (E .t_bool) (E .t_prim) := ⟨F.prim_bool_1⟩
instance : Coe (E .t_string) (E .t_prim) := ⟨F.prim_string_1⟩
instance : Coe (E .t_number) (E .t_prim) := ⟨F.prim_number_1⟩
instance : Coe (E .t_prim) (E .t_value) := ⟨F.value_prim_1⟩
instance : Coe (E .t_object_loc) (E .t_value) := ⟨F.value_object_1⟩
instance : Coe (E .t_value) (E .t_resvalue) := ⟨F.resvalue_value_1⟩
instance : Coe (E .t_ref) (E .t_resvalue) := ⟨F.resvalue_ref_1⟩
instance : Coe (E .t_resvalue) (E .t_res) := ⟨F.res_normal_1⟩
instance : Coe (E .t_attributes_data) (E .t_attributes) := ⟨F.attributes_data_of_1⟩
instance : Coe (E .t_attributes_accessor) (E .t_attributes) := ⟨F.attributes_accessor_of_1⟩
instance : Coe (E .t_attributes) (E .t_full_descriptor) := ⟨F.full_descriptor_some_1⟩
instance : Coe (E .t_attributes) (E .t_descriptor) := ⟨F.descriptor_of_attributes_1⟩
instance : Coe (E .t_decl_env_record) (E .t_env_record) := ⟨F.env_record_decl_1⟩
instance : Coe (E .t_int) (E .t_number) := ⟨F.JsNumber_of_int_1⟩
instance : Coe (E .t_string) (E .t_label) := ⟨F.label_string_1⟩
instance : Coe (E .t_expr) (E .t_stat) := ⟨F.stat_expr_1⟩
def abnormal (r : Ty) (o : E .t_out) : E (.reply r) :=
  ⟨.node "specret_out" [o.val],.abnormal r o.property⟩
def holds (x : E .t_bool) : Prop := x.val = yes
def parses (cfg : Input) (x : E .t_string) (b : E .t_bool) (p : E .t_prog) : Prop :=
  parseEntry cfg x.val b.val = some (some p.val)

inductive Judgment where
  | javascript (program : E .t_prog) (out : E .t_out)
  | prog (state : E .t_state) (ctx : E .t_execution_ctx) (code : E .t_ext_prog) (out : E .t_out)
  | stat (state : E .t_state) (ctx : E .t_execution_ctx) (code : E .t_ext_stat) (out : E .t_out)
  | expr (state : E .t_state) (ctx : E .t_execution_ctx) (code : E .t_ext_expr) (out : E .t_out)
  | spec {r : Ty} (state : E .t_state) (ctx : E .t_execution_ctx) (code : E (.request r)) (answer : E (.reply r))

def erase : Judgment → Goal T
  | .javascript p o => .javascript p.val o.val
  | .prog s c p o => .prog s.val c.val p.val o.val
  | .stat s c p o => .stat s.val c.val p.val o.val
  | .expr s c p o => .expr s.val c.val p.val o.val
  | .spec s c p o => .spec s.val c.val p.val o.val

end JsProof.JSCert.Typed

