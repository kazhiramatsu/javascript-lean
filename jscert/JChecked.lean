import JProofControl
import JProofNumbers
import JProofSyntaxOps
import JProofFields
import JProofStore
import JBoundary
import JStatic
namespace JsProof.JSCert.Typed.Total
open Concrete
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
open Objects Values
namespace Checked
def sym36 (x0 : Clean .t_int) : Clean .t_int :=
  ⟨@F.sym36 x0.val, (@total_sym36 x0.val x0.property).2⟩
def abs_1 (x0 : Clean .t_int) (u0 : Int) (e0 : x0.val.val = .z u0) : Clean .t_int :=
  ⟨@F.abs_1 x0.val, (@total_abs_1 x0.val x0.property u0 e0).2⟩
def JsNumber_modulo_32_1 (x0 : Clean .t_int) (u0 : Int) (e0 : x0.val.val = .z u0) : Clean .t_int :=
  ⟨@F.JsNumber_modulo_32_1 x0.val, (@total_JsNumber_modulo_32_1 x0.val x0.property u0 e0).2⟩
def JsNumber_int32_bitwise_not_1 (x0 : Clean .t_int) (u0 : Int) (e0 : x0.val.val = .z u0) : Clean .t_int :=
  ⟨@F.JsNumber_int32_bitwise_not_1 x0.val, (@total_JsNumber_int32_bitwise_not_1 x0.val x0.property u0 e0).2⟩
def sym37 (x0 : Clean .t_string) : Clean .t_string :=
  ⟨@F.sym37 x0.val, (@total_sym37 x0.val x0.property).2⟩
def sym38 {a : Ty} (x0 : Clean (.seq a)) (x1 : Clean a) : Clean (.seq a) :=
  ⟨@F.sym38 a x0.val x1.val, (@total_sym38 a x0.val x1.val x0.property x1.property).2⟩
def sym39 (x0 : Clean .t_bool) (x1 : Clean .t_bool) : Clean .t_bool :=
  ⟨@F.sym39 x0.val x1.val, (@total_sym39 x0.val x1.val x0.property x1.property).2⟩
def sym1019 (x0 : Clean .t_bool) (x1 : Clean .t_bool) : Clean .t_bool :=
  ⟨@F.sym1019 x0.val x1.val, (@total_sym1019 x0.val x1.val x0.property x1.property).2⟩
def sym40 (x0 : Clean .t_int) (x1 : Clean .t_int) (u0 : Int) (e0 : x0.val.val = .z u0) (u1 : Int) (e1 : x1.val.val = .z u1) : Clean .t_int :=
  ⟨@F.sym40 x0.val x1.val, (@total_sym40 x0.val x1.val x0.property x1.property u0 e0 u1 e1).2⟩
def sym43 (x0 : Clean .t_int) (x1 : Clean .t_int) (u0 : Int) (e0 : x0.val.val = .z u0) (u1 : Int) (e1 : x1.val.val = .z u1) : Clean .t_int :=
  ⟨@F.sym43 x0.val x1.val, (@total_sym43 x0.val x1.val x0.property x1.property u0 e0 u1 e1).2⟩
def sym41 {a : Ty} (x0 : Clean (.seq a)) (x1 : Clean (.seq a)) (u0 : List T) (e0 : x0.val.val = ls u0) (u1 : List T) (e1 : x1.val.val = ls u1) : Clean (.seq a) :=
  ⟨@F.sym41 a x0.val x1.val, (@total_sym41 a x0.val x1.val x0.property x1.property u0 e0 u1 e1).2⟩
def LibList_append_2 {a : Ty} (x0 : Clean (.seq a)) (x1 : Clean (.seq a)) (u0 : List T) (e0 : x0.val.val = ls u0) (u1 : List T) (e1 : x1.val.val = ls u1) : Clean (.seq a) :=
  ⟨@F.LibList_append_2 a x0.val x1.val, (@total_LibList_append_2 a x0.val x1.val x0.property x1.property u0 e0 u1 e1).2⟩
def sym42 {a b : Ty} (x0 : Clean a) (x1 : Clean b) : Clean (.pair a b) :=
  ⟨@F.sym42 a b x0.val x1.val, (@total_sym42 a b x0.val x1.val x0.property x1.property).2⟩
def sym44 : Clean .t_int :=
  ⟨@F.sym44, (@total_sym44).2⟩
def sym45 : Clean .t_int :=
  ⟨@F.sym45, (@total_sym45).2⟩
def sym46 : Clean .t_int :=
  ⟨@F.sym46, (@total_sym46).2⟩
def sym48 (x0 : Clean .t_int) (x1 : Clean .t_int) (u0 : Int) (e0 : x0.val.val = .z u0) (u1 : Int) (e1 : x1.val.val = .z u1) : Clean .t_bool :=
  ⟨@F.sym48 x0.val x1.val, (@total_sym48 x0.val x1.val x0.property x1.property u0 e0 u1 e1).2⟩
def sym49 (x0 : Clean .t_int) (x1 : Clean .t_int) (u0 : Int) (e0 : x0.val.val = .z u0) (u1 : Int) (e1 : x1.val.val = .z u1) : Clean .t_bool :=
  ⟨@F.sym49 x0.val x1.val, (@total_sym49 x0.val x1.val x0.property x1.property u0 e0 u1 e1).2⟩
def sym50 (x0 : Clean .t_int) (x1 : Clean .t_int) (u0 : Int) (e0 : x0.val.val = .z u0) (u1 : Int) (e1 : x1.val.val = .z u1) : Clean .t_bool :=
  ⟨@F.sym50 x0.val x1.val, (@total_sym50 x0.val x1.val x0.property x1.property u0 e0 u1 e1).2⟩
def sym51 (x0 : Clean .t_int) (x1 : Clean .t_int) (u0 : Int) (e0 : x0.val.val = .z u0) (u1 : Int) (e1 : x1.val.val = .z u1) : Clean .t_bool :=
  ⟨@F.sym51 x0.val x1.val, (@total_sym51 x0.val x1.val x0.property x1.property u0 e0 u1 e1).2⟩
def Forall_2 {a : Ty} (x0 : Clean (.predicate a)) (x1 : Clean (.seq a)) (p : T) (e0 : x0.val.val = .node "eqSection" [p]) : Clean .t_bool :=
  ⟨@F.Forall_2 a x0.val x1.val, (@total_Forall_2 a x0.val x1.val x0.property x1.property p e0).2⟩
def JsNumber_add_0 : Clean .t_math :=
  ⟨@F.JsNumber_add_0, (@total_JsNumber_add_0).2⟩
def JsNumber_infinity_0 : Clean .t_number :=
  ⟨@F.JsNumber_infinity_0, (@total_JsNumber_infinity_0).2⟩
def JsNumber_nan_0 : Clean .t_number :=
  ⟨@F.JsNumber_nan_0, (@total_JsNumber_nan_0).2⟩
def JsNumber_neg_infinity_0 : Clean .t_number :=
  ⟨@F.JsNumber_neg_infinity_0, (@total_JsNumber_neg_infinity_0).2⟩
def JsNumber_zero_0 : Clean .t_number :=
  ⟨@F.JsNumber_zero_0, (@total_JsNumber_zero_0).2⟩
def JsNumber_neg_1 (x0 : Clean .t_number) (u0 : Number) (e0 : x0.val.val = num u0) : Clean .t_number :=
  ⟨@F.JsNumber_neg_1 x0.val, (@total_JsNumber_neg_1 x0.val x0.property u0 e0).2⟩
def convert_number_to_integer_1 (x0 : Clean .t_number) (u0 : Number) (e0 : x0.val.val = num u0) : Clean .t_number :=
  ⟨@F.convert_number_to_integer_1 x0.val, (@total_convert_number_to_integer_1 x0.val x0.property u0 e0).2⟩
def JsNumber_of_int_1 (x0 : Clean .t_int) (u0 : Int) (e0 : x0.val.val = .z u0) : Clean .t_number :=
  ⟨@F.JsNumber_of_int_1 x0.val, (@total_JsNumber_of_int_1 x0.val x0.property u0 e0).2⟩
def JsNumber_to_int32_1 (x0 : Clean .t_number) (u0 : Number) (e0 : x0.val.val = num u0) : Clean .t_int :=
  ⟨@F.JsNumber_to_int32_1 x0.val, (@total_JsNumber_to_int32_1 x0.val x0.property u0 e0).2⟩
def JsNumber_to_uint32_1 (x0 : Clean .t_number) (u0 : Number) (e0 : x0.val.val = num u0) : Clean .t_int :=
  ⟨@F.JsNumber_to_uint32_1 x0.val, (@total_JsNumber_to_uint32_1 x0.val x0.property u0 e0).2⟩
def JsNumber_to_string_1 (x0 : Clean .t_number) (u0 : Number) (e0 : x0.val.val = num u0) : Clean .t_string :=
  ⟨@F.JsNumber_to_string_1 x0.val, (@total_JsNumber_to_string_1 x0.val x0.property u0 e0).2⟩
def Mem_2 {a : Ty} (x0 : Clean a) (x1 : Clean (.seq a)) : Clean .t_bool :=
  ⟨@F.Mem_2 a x0.val x1.val, (@total_Mem_2 a x0.val x1.val x0.property x1.property).2⟩
def None_0 {a : Ty} : Clean (.opt a) :=
  ⟨@F.None_0 a, (@total_None_0 a).2⟩
def Some_1 {a : Ty} (x0 : Clean a) : Clean (.opt a) :=
  ⟨@F.Some_1 a x0.val, (@total_Some_1 a x0.val x0.property).2⟩
def String_append_2 (x0 : Clean .t_string) (x1 : Clean .t_string) (u0 : List Nat) (e0 : x0.val.val = units u0) (u1 : List Nat) (e1 : x1.val.val = units u1) : Clean .t_string :=
  ⟨@F.String_append_2 x0.val x1.val, (@total_String_append_2 x0.val x1.val x0.property x1.property u0 e0 u1 e1).2⟩
def string_concat_2 (x0 : Clean .t_string) (x1 : Clean .t_string) (u0 : List Nat) (e0 : x0.val.val = units u0) (u1 : List Nat) (e1 : x1.val.val = units u1) : Clean .t_string :=
  ⟨@F.string_concat_2 x0.val x1.val, (@total_string_concat_2 x0.val x1.val x0.property x1.property u0 e0 u1 e1).2⟩
def String_length_1 (x0 : Clean .t_string) (u0 : List Nat) (e0 : x0.val.val = units u0) : Clean .t_int :=
  ⟨@F.String_length_1 x0.val, (@total_String_length_1 x0.val x0.property u0 e0).2⟩
def ZNth_3 {a : Ty} (x0 : Clean .t_int) (x1 : Clean (.seq a)) (x2 : Clean a) (u0 : Int) (e0 : x0.val.val = .z u0) : Clean .t_bool :=
  ⟨@F.ZNth_3 a x0.val x1.val x2.val, (@total_ZNth_3 a x0.val x1.val x2.val x0.property x1.property x2.property u0 e0).2⟩
def abort_1 (x0 : Clean .t_out) : Clean .t_bool :=
  ⟨@F.abort_1 x0.val, (@total_abort_1 x0.val x0.property).2⟩
def abrupt_res_1 (x0 : Clean .t_res) : Clean .t_bool :=
  ⟨@F.abrupt_res_1 x0.val, (@total_abrupt_res_1 x0.val x0.property).2⟩
def add_infos_prog_2 (x0 : Clean .t_bool) (x1 : Clean .t_prog) : Clean .t_prog :=
  ⟨@F.add_infos_prog_2 x0.val x1.val, (@total_add_infos_prog_2 x0.val x1.val x0.property x1.property).2⟩
def arguments_first_and_rest_2 (x0 : Clean (.seq .t_value)) (x1 : Clean (.pair .t_value (.seq .t_value))) : Clean .t_bool :=
  ⟨@F.arguments_first_and_rest_2 x0.val x1.val, (@total_arguments_first_and_rest_2 x0.val x1.val x0.property x1.property).2⟩
def arguments_from_2 (x0 : Clean (.seq .t_value)) (x1 : Clean (.seq .t_value)) : Clean .t_bool :=
  ⟨@F.arguments_from_2 x0.val x1.val, (@total_arguments_from_2 x0.val x1.val x0.property x1.property).2⟩
def attributes_accessor_get_1 (x0 : Clean .t_attributes_accessor) (g0 s0 : Option Nat) (b0 c0 : Bool) (e0 : x0.val.val = .attr (.accessor g0 s0 b0 c0)) : Clean .t_value :=
  ⟨@F.attributes_accessor_get_1 x0.val, (@total_attributes_accessor_get_1 x0.val x0.property g0 s0 b0 c0 e0).2⟩
def attributes_accessor_set_1 (x0 : Clean .t_attributes_accessor) (g0 s0 : Option Nat) (b0 c0 : Bool) (e0 : x0.val.val = .attr (.accessor g0 s0 b0 c0)) : Clean .t_value :=
  ⟨@F.attributes_accessor_set_1 x0.val, (@total_attributes_accessor_set_1 x0.val x0.property g0 s0 b0 c0 e0).2⟩
def attributes_accessor_intro_4 (x0 : Clean .t_value) (x1 : Clean .t_value) (x2 : Clean .t_bool) (x3 : Clean .t_bool) (g s : Option Nat) (gok : x0.val.val.acc? = some g) (sok : x1.val.val.acc? = some s) : Clean .t_attributes_accessor :=
  ⟨@F.attributes_accessor_intro_4 x0.val x1.val x2.val x3.val, (@total_attributes_accessor_intro_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property g s gok sok).2⟩
def attributes_accessor_of_attributes_data_1 (x0 : Clean .t_attributes_data) (v0 : Objects.Value) (w0 b0 c0 : Bool) (e0 : x0.val.val = .attr (.data v0 w0 b0 c0)) : Clean .t_attributes_accessor :=
  ⟨@F.attributes_accessor_of_attributes_data_1 x0.val, (@total_attributes_accessor_of_attributes_data_1 x0.val x0.property v0 w0 b0 c0 e0).2⟩
def attributes_accessor_of_descriptor_1 (x0 : Clean .t_descriptor) (u0 : Objects.Properties.Fields) (e0 : x0.val.val = .fields u0) : Clean .t_attributes_accessor :=
  ⟨@F.attributes_accessor_of_descriptor_1 x0.val, (@total_attributes_accessor_of_descriptor_1 x0.val x0.property u0 e0).2⟩
def attributes_change_accessor_on_non_configurable_2 (x0 : Clean .t_attributes_accessor) (x1 : Clean .t_descriptor) (g0 s0 : Option Nat) (b0 c0 : Bool) (e0 : x0.val.val = .attr (.accessor g0 s0 b0 c0)) (u1 : Objects.Properties.Fields) (e1 : x1.val.val = .fields u1) : Clean .t_bool :=
  ⟨@F.attributes_change_accessor_on_non_configurable_2 x0.val x1.val, (@total_attributes_change_accessor_on_non_configurable_2 x0.val x1.val x0.property x1.property g0 s0 b0 c0 e0 u1 e1).2⟩
def attributes_change_data_on_non_configurable_2 (x0 : Clean .t_attributes_data) (x1 : Clean .t_descriptor) (v0 : Objects.Value) (w0 b0 c0 : Bool) (e0 : x0.val.val = .attr (.data v0 w0 b0 c0)) (u1 : Objects.Properties.Fields) (e1 : x1.val.val = .fields u1) : Clean .t_bool :=
  ⟨@F.attributes_change_data_on_non_configurable_2 x0.val x1.val, (@total_attributes_change_data_on_non_configurable_2 x0.val x1.val x0.property x1.property v0 w0 b0 c0 e0 u1 e1).2⟩
def attributes_change_enumerable_on_non_configurable_2 (x0 : Clean .t_attributes) (x1 : Clean .t_descriptor) (u0 : Objects.Descriptor) (e0 : x0.val.val = .attr u0) (u1 : Objects.Properties.Fields) (e1 : x1.val.val = .fields u1) : Clean .t_bool :=
  ⟨@F.attributes_change_enumerable_on_non_configurable_2 x0.val x1.val, (@total_attributes_change_enumerable_on_non_configurable_2 x0.val x1.val x0.property x1.property u0 e0 u1 e1).2⟩
def attributes_configurable_1 (x0 : Clean .t_attributes) (u0 : Objects.Descriptor) (e0 : x0.val.val = .attr u0) : Clean .t_bool :=
  ⟨@F.attributes_configurable_1 x0.val, (@total_attributes_configurable_1 x0.val x0.property u0 e0).2⟩
def attributes_enumerable_1 (x0 : Clean .t_attributes) (u0 : Objects.Descriptor) (e0 : x0.val.val = .attr u0) : Clean .t_bool :=
  ⟨@F.attributes_enumerable_1 x0.val, (@total_attributes_enumerable_1 x0.val x0.property u0 e0).2⟩
def attributes_is_data_1 (x0 : Clean .t_attributes) (u0 : Objects.Descriptor) (e0 : x0.val.val = .attr u0) : Clean .t_bool :=
  ⟨@F.attributes_is_data_1 x0.val, (@total_attributes_is_data_1 x0.val x0.property u0 e0).2⟩
def attributes_writable_1 (x0 : Clean .t_attributes) (u0 : Objects.Descriptor) (e0 : x0.val.val = .attr u0) : Clean .t_bool :=
  ⟨@F.attributes_writable_1 x0.val, (@total_attributes_writable_1 x0.val x0.property u0 e0).2⟩
def attributes_data_intro_4 (x0 : Clean .t_value) (x1 : Clean .t_bool) (x2 : Clean .t_bool) (x3 : Clean .t_bool) (u0 : Objects.Value) (e0 : x0.val.val = .val u0) : Clean .t_attributes_data :=
  ⟨@F.attributes_data_intro_4 x0.val x1.val x2.val x3.val, (@total_attributes_data_intro_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property u0 e0).2⟩
def attributes_data_intro_all_true_1 (x0 : Clean .t_value) (u0 : Objects.Value) (e0 : x0.val.val = .val u0) : Clean .t_attributes_data :=
  ⟨@F.attributes_data_intro_all_true_1 x0.val, (@total_attributes_data_intro_all_true_1 x0.val x0.property u0 e0).2⟩
def attributes_data_intro_constant_1 (x0 : Clean .t_value) (u0 : Objects.Value) (e0 : x0.val.val = .val u0) : Clean .t_attributes_data :=
  ⟨@F.attributes_data_intro_constant_1 x0.val, (@total_attributes_data_intro_constant_1 x0.val x0.property u0 e0).2⟩
def attributes_data_of_attributes_accessor_1 (x0 : Clean .t_attributes_accessor) (g0 s0 : Option Nat) (b0 c0 : Bool) (e0 : x0.val.val = .attr (.accessor g0 s0 b0 c0)) : Clean .t_attributes_data :=
  ⟨@F.attributes_data_of_attributes_accessor_1 x0.val, (@total_attributes_data_of_attributes_accessor_1 x0.val x0.property g0 s0 b0 c0 e0).2⟩
def attributes_data_of_descriptor_1 (x0 : Clean .t_descriptor) (u0 : Objects.Properties.Fields) (e0 : x0.val.val = .fields u0) : Clean .t_attributes_data :=
  ⟨@F.attributes_data_of_descriptor_1 x0.val, (@total_attributes_data_of_descriptor_1 x0.val x0.property u0 e0).2⟩
def attributes_data_value_1 (x0 : Clean .t_attributes_data) (v0 : Objects.Value) (w0 b0 c0 : Bool) (e0 : x0.val.val = .attr (.data v0 w0 b0 c0)) : Clean .t_value :=
  ⟨@F.attributes_data_value_1 x0.val, (@total_attributes_data_value_1 x0.val x0.property v0 w0 b0 c0 e0).2⟩
def attributes_data_with_value_2 (x0 : Clean .t_attributes_data) (x1 : Clean .t_value) (v0 : Objects.Value) (w0 b0 c0 : Bool) (e0 : x0.val.val = .attr (.data v0 w0 b0 c0)) (u1 : Objects.Value) (e1 : x1.val.val = .val u1) : Clean .t_attributes_data :=
  ⟨@F.attributes_data_with_value_2 x0.val x1.val, (@total_attributes_data_with_value_2 x0.val x1.val x0.property x1.property v0 w0 b0 c0 e0 u1 e1).2⟩
def attributes_data_with_writable_2 (x0 : Clean .t_attributes_data) (x1 : Clean .t_bool) (v0 : Objects.Value) (w0 b0 c0 : Bool) (e0 : x0.val.val = .attr (.data v0 w0 b0 c0)) : Clean .t_attributes_data :=
  ⟨@F.attributes_data_with_writable_2 x0.val x1.val, (@total_attributes_data_with_writable_2 x0.val x1.val x0.property x1.property v0 w0 b0 c0 e0).2⟩
def attributes_data_writable_1 (x0 : Clean .t_attributes_data) (v0 : Objects.Value) (w0 b0 c0 : Bool) (e0 : x0.val.val = .attr (.data v0 w0 b0 c0)) : Clean .t_bool :=
  ⟨@F.attributes_data_writable_1 x0.val, (@total_attributes_data_writable_1 x0.val x0.property v0 w0 b0 c0 e0).2⟩
def attributes_update_2 (x0 : Clean .t_attributes) (x1 : Clean .t_descriptor) (u0 : Objects.Descriptor) (e0 : x0.val.val = .attr u0) (u1 : Objects.Properties.Fields) (e1 : x1.val.val = .fields u1) : Clean .t_attributes :=
  ⟨@F.attributes_update_2 x0.val x1.val, (@total_attributes_update_2 x0.val x1.val x0.property x1.property u0 e0 u1 e1).2⟩
def attributes_with_configurable_2 (x0 : Clean .t_attributes) (x1 : Clean .t_bool) (u0 : Objects.Descriptor) (e0 : x0.val.val = .attr u0) : Clean .t_attributes :=
  ⟨@F.attributes_with_configurable_2 x0.val x1.val, (@total_attributes_with_configurable_2 x0.val x1.val x0.property x1.property u0 e0).2⟩
def bitwise_op_2 (x0 : Clean .t_binary_op) (x1 : Clean .t_bits) : Clean .t_bool :=
  ⟨@F.bitwise_op_2 x0.val x1.val, (@total_bitwise_op_2 x0.val x1.val x0.property x1.property).2⟩
def callable_3 (x0 : Clean .t_state) (x1 : Clean .t_value) (x2 : Clean (.opt .t_call)) : Clean .t_bool :=
  ⟨@F.callable_3 x0.val x1.val x2.val, (@total_callable_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def convert_bool_to_string_1 (x0 : Clean .t_bool) (u0 : Bool) (e0 : x0.val.val = flag u0) : Clean .t_string :=
  ⟨@F.convert_bool_to_string_1 x0.val, (@total_convert_bool_to_string_1 x0.val x0.property u0 e0).2⟩
def convert_literal_to_prim_1 (x0 : Clean .t_literal) (payload : ¬ (x0.val.val.tag == "literal_null") = true → 0 < x0.val.val.args.length) : Clean .t_prim :=
  ⟨@F.convert_literal_to_prim_1 x0.val, (@total_convert_literal_to_prim_1 x0.val x0.property payload).2⟩
def convert_prim_to_number_1 (x0 : Clean .t_prim) (u0 : Datum) (e0 : x0.val.val = .val (.primitive u0)) : Clean .t_number :=
  ⟨@F.convert_prim_to_number_1 x0.val, (@total_convert_prim_to_number_1 x0.val x0.property u0 e0).2⟩
def convert_prim_to_string_1 (x0 : Clean .t_prim) (u0 : Datum) (e0 : x0.val.val = .val (.primitive u0)) : Clean .t_string :=
  ⟨@F.convert_prim_to_string_1 x0.val, (@total_convert_prim_to_string_1 x0.val x0.property u0 e0).2⟩
def convert_value_to_boolean_1 (x0 : Clean .t_value) (u0 : Objects.Value) (e0 : x0.val.val = .val u0) (js : ∀ i, u0 ≠ .symbol i) : Clean .t_bool :=
  ⟨@F.convert_value_to_boolean_1 x0.val, (@total_convert_value_to_boolean_1 x0.val x0.property u0 e0 js).2⟩
def decl_env_record_binds_4 (x0 : Clean .t_decl_env_record) (x1 : Clean .t_string) (x2 : Clean .t_mutability) (x3 : Clean .t_value) : Clean .t_bool :=
  ⟨@F.decl_env_record_binds_4 x0.val x1.val x2.val x3.val, (@total_decl_env_record_binds_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def decl_env_record_indom_2 (x0 : Clean .t_decl_env_record) (x1 : Clean .t_string) : Clean .t_bool :=
  ⟨@F.decl_env_record_indom_2 x0.val x1.val, (@total_decl_env_record_indom_2 x0.val x1.val x0.property x1.property).2⟩
def decl_env_record_rem_2 (x0 : Clean .t_decl_env_record) (x1 : Clean .t_string) : Clean .t_decl_env_record :=
  ⟨@F.decl_env_record_rem_2 x0.val x1.val, (@total_decl_env_record_rem_2 x0.val x1.val x0.property x1.property).2⟩
def descriptor_contains_2 (x0 : Clean .t_descriptor) (x1 : Clean .t_descriptor) (u0 : Objects.Properties.Fields) (e0 : x0.val.val = .fields u0) (u1 : Objects.Properties.Fields) (e1 : x1.val.val = .fields u1) : Clean .t_bool :=
  ⟨@F.descriptor_contains_2 x0.val x1.val, (@total_descriptor_contains_2 x0.val x1.val x0.property x1.property u0 e0 u1 e1).2⟩
def descriptor_inconsistent_1 (x0 : Clean .t_descriptor) (u0 : Objects.Properties.Fields) (e0 : x0.val.val = .fields u0) : Clean .t_bool :=
  ⟨@F.descriptor_inconsistent_1 x0.val, (@total_descriptor_inconsistent_1 x0.val x0.property u0 e0).2⟩
def descriptor_is_accessor_1 (x0 : Clean .t_descriptor) (u0 : Objects.Properties.Fields) (e0 : x0.val.val = .fields u0) : Clean .t_bool :=
  ⟨@F.descriptor_is_accessor_1 x0.val, (@total_descriptor_is_accessor_1 x0.val x0.property u0 e0).2⟩
def descriptor_is_data_1 (x0 : Clean .t_descriptor) (u0 : Objects.Properties.Fields) (e0 : x0.val.val = .fields u0) : Clean .t_bool :=
  ⟨@F.descriptor_is_data_1 x0.val, (@total_descriptor_is_data_1 x0.val x0.property u0 e0).2⟩
def descriptor_is_generic_1 (x0 : Clean .t_descriptor) (u0 : Objects.Properties.Fields) (e0 : x0.val.val = .fields u0) : Clean .t_bool :=
  ⟨@F.descriptor_is_generic_1 x0.val, (@total_descriptor_is_generic_1 x0.val x0.property u0 e0).2⟩
def descriptor_intro_6 (x0 : Clean (.opt .t_value)) (x1 : Clean (.opt .t_bool)) (x2 : Clean (.opt .t_value)) (x3 : Clean (.opt .t_value)) (x4 : Clean (.opt .t_bool)) (x5 : Clean (.opt .t_bool)) (y0 : Option Objects.Value) (r0 : readOpt T.value? x0.val.val = some y0) (y1 : Option Bool) (r1 : readOpt T.bool? x1.val.val = some y1) (y2 : Option (Option Nat)) (r2 : readOpt T.acc? x2.val.val = some y2) (y3 : Option (Option Nat)) (r3 : readOpt T.acc? x3.val.val = some y3) (y4 : Option Bool) (r4 : readOpt T.bool? x4.val.val = some y4) (y5 : Option Bool) (r5 : readOpt T.bool? x5.val.val = some y5) : Clean .t_descriptor :=
  ⟨@F.descriptor_intro_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_descriptor_intro_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property y0 r0 y1 r1 y2 r2 y3 r3 y4 r4 y5 r5).2⟩
def descriptor_intro_data_4 (x0 : Clean .t_value) (x1 : Clean .t_bool) (x2 : Clean .t_bool) (x3 : Clean .t_bool) (u0 : Objects.Value) (e0 : x0.val.val = .val u0) : Clean .t_descriptor :=
  ⟨@F.descriptor_intro_data_4 x0.val x1.val x2.val x3.val, (@total_descriptor_intro_data_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property u0 e0).2⟩
def descriptor_intro_empty_0 : Clean .t_descriptor :=
  ⟨@F.descriptor_intro_empty_0, (@total_descriptor_intro_empty_0).2⟩
def descriptor_of_attributes_1 (x0 : Clean .t_attributes) (u0 : Objects.Descriptor) (e0 : x0.val.val = .attr u0) : Clean .t_descriptor :=
  ⟨@F.descriptor_of_attributes_1 x0.val, (@total_descriptor_of_attributes_1 x0.val x0.property u0 e0).2⟩
def descriptor_value_1 (x0 : Clean .t_descriptor) (u0 : Objects.Properties.Fields) (e0 : x0.val.val = .fields u0) : Clean (.opt .t_value) :=
  ⟨@F.descriptor_value_1 x0.val, (@total_descriptor_value_1 x0.val x0.property u0 e0).2⟩
def descriptor_writable_1 (x0 : Clean .t_descriptor) (u0 : Objects.Properties.Fields) (e0 : x0.val.val = .fields u0) : Clean (.opt .t_bool) :=
  ⟨@F.descriptor_writable_1 x0.val, (@total_descriptor_writable_1 x0.val x0.property u0 e0).2⟩
def descriptor_with_configurable_2 (x0 : Clean .t_descriptor) (x1 : Clean (.opt .t_bool)) (u0 : Objects.Properties.Fields) (e0 : x0.val.val = .fields u0) (y1 : Option Bool) (r1 : readOpt T.bool? x1.val.val = some y1) : Clean .t_descriptor :=
  ⟨@F.descriptor_with_configurable_2 x0.val x1.val, (@total_descriptor_with_configurable_2 x0.val x1.val x0.property x1.property u0 e0 y1 r1).2⟩
def descriptor_with_enumerable_2 (x0 : Clean .t_descriptor) (x1 : Clean (.opt .t_bool)) (u0 : Objects.Properties.Fields) (e0 : x0.val.val = .fields u0) (y1 : Option Bool) (r1 : readOpt T.bool? x1.val.val = some y1) : Clean .t_descriptor :=
  ⟨@F.descriptor_with_enumerable_2 x0.val x1.val, (@total_descriptor_with_enumerable_2 x0.val x1.val x0.property x1.property u0 e0 y1 r1).2⟩
def descriptor_with_writable_2 (x0 : Clean .t_descriptor) (x1 : Clean (.opt .t_bool)) (u0 : Objects.Properties.Fields) (e0 : x0.val.val = .fields u0) (y1 : Option Bool) (r1 : readOpt T.bool? x1.val.val = some y1) : Clean .t_descriptor :=
  ⟨@F.descriptor_with_writable_2 x0.val x1.val, (@total_descriptor_with_writable_2 x0.val x1.val x0.property x1.property u0 e0 y1 r1).2⟩
def descriptor_with_get_2 (x0 : Clean .t_descriptor) (x1 : Clean (.opt .t_value)) (u0 : Objects.Properties.Fields) (e0 : x0.val.val = .fields u0) (y1 : Option (Option Nat)) (r1 : readOpt T.acc? x1.val.val = some y1) : Clean .t_descriptor :=
  ⟨@F.descriptor_with_get_2 x0.val x1.val, (@total_descriptor_with_get_2 x0.val x1.val x0.property x1.property u0 e0 y1 r1).2⟩
def descriptor_with_set_2 (x0 : Clean .t_descriptor) (x1 : Clean (.opt .t_value)) (u0 : Objects.Properties.Fields) (e0 : x0.val.val = .fields u0) (y1 : Option (Option Nat)) (r1 : readOpt T.acc? x1.val.val = some y1) : Clean .t_descriptor :=
  ⟨@F.descriptor_with_set_2 x0.val x1.val, (@total_descriptor_with_set_2 x0.val x1.val x0.property x1.property u0 e0 y1 r1).2⟩
def descriptor_with_value_2 (x0 : Clean .t_descriptor) (x1 : Clean (.opt .t_value)) (u0 : Objects.Properties.Fields) (e0 : x0.val.val = .fields u0) (y1 : Option Objects.Value) (r1 : readOpt T.value? x1.val.val = some y1) : Clean .t_descriptor :=
  ⟨@F.descriptor_with_value_2 x0.val x1.val, (@total_descriptor_with_value_2 x0.val x1.val x0.property x1.property u0 e0 y1 r1).2⟩
def dret_2 (x0 : Clean .t_state) (x1 : Clean .t_full_descriptor) : Clean (.reply .t_full_descriptor) :=
  ⟨@F.dret_2 x0.val x1.val, (@total_dret_2 x0.val x1.val x0.property x1.property).2⟩
def env_loc_global_env_record_0 : Clean .t_env_loc :=
  ⟨@F.env_loc_global_env_record_0, (@total_env_loc_global_env_record_0).2⟩
def env_record_binds_3 (x0 : Clean .t_state) (x1 : Clean .t_env_loc) (x2 : Clean .t_env_record) : Clean .t_bool :=
  ⟨@F.env_record_binds_3 x0.val x1.val x2.val, (@total_env_record_binds_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def env_record_write_3 (x0 : Clean .t_state) (x1 : Clean .t_env_loc) (x2 : Clean .t_env_record) (len : 1 < x0.val.val.args.length) : Clean .t_state :=
  ⟨@F.env_record_write_3 x0.val x1.val x2.val, (@total_env_record_write_3 x0.val x1.val x2.val x0.property x1.property x2.property len).2⟩
def env_record_write_decl_env_5 (x0 : Clean .t_state) (x1 : Clean .t_env_loc) (x2 : Clean .t_string) (x3 : Clean .t_mutability) (x4 : Clean .t_value) (len : 1 < x0.val.val.args.length) (mapped : Mapped (x0.val.val.atN 1)) (decl : (getKey (x0.val.val.atN 1) x1.val.val).tag = "env_record_decl" → 0 < (getKey (x0.val.val.atN 1) x1.val.val).args.length) : Clean .t_state :=
  ⟨@F.env_record_write_decl_env_5 x0.val x1.val x2.val x3.val x4.val, (@total_env_record_write_decl_env_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property len mapped decl).2⟩
def eqSection_1 {a : Ty} (x0 : Clean a) : Clean (.predicate a) :=
  ⟨@F.eqSection_1 a x0.val, (@total_eqSection_1 a x0.val x0.property).2⟩
def equality_test_for_same_type_3 (x0 : Clean .t_type) (x1 : Clean .t_value) (x2 : Clean .t_value) : Clean .t_bool :=
  ⟨@F.equality_test_for_same_type_3 x0.val x1.val x2.val, (@total_equality_test_for_same_type_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def execution_ctx_initial_1 (x0 : Clean .t_bool) : Clean .t_execution_ctx :=
  ⟨@F.execution_ctx_initial_1 x0.val, (@total_execution_ctx_initial_1 x0.val x0.property).2⟩
def execution_ctx_intro_same_3 (x0 : Clean (.seq .t_env_loc)) (x1 : Clean .t_value) (x2 : Clean .t_bool) : Clean .t_execution_ctx :=
  ⟨@F.execution_ctx_intro_same_3 x0.val x1.val x2.val, (@total_execution_ctx_intro_same_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def execution_ctx_lexical_env_1 (x0 : Clean .t_execution_ctx) (len0 : 0 < x0.val.val.args.length) : Clean (.seq .t_env_loc) :=
  ⟨@F.execution_ctx_lexical_env_1 x0.val, (@total_execution_ctx_lexical_env_1 x0.val x0.property len0).2⟩
def execution_ctx_variable_env_1 (x0 : Clean .t_execution_ctx) (len0 : 1 < x0.val.val.args.length) : Clean (.seq .t_env_loc) :=
  ⟨@F.execution_ctx_variable_env_1 x0.val, (@total_execution_ctx_variable_env_1 x0.val x0.property len0).2⟩
def execution_ctx_strict_1 (x0 : Clean .t_execution_ctx) (len0 : 3 < x0.val.val.args.length) : Clean .t_bool :=
  ⟨@F.execution_ctx_strict_1 x0.val, (@total_execution_ctx_strict_1 x0.val x0.property len0).2⟩
def execution_ctx_this_binding_1 (x0 : Clean .t_execution_ctx) (len0 : 2 < x0.val.val.args.length) : Clean .t_value :=
  ⟨@F.execution_ctx_this_binding_1 x0.val, (@total_execution_ctx_this_binding_1 x0.val x0.property len0).2⟩
def execution_ctx_with_lex_2 (x0 : Clean .t_execution_ctx) (x1 : Clean (.seq .t_env_loc)) : Clean .t_execution_ctx :=
  ⟨@F.execution_ctx_with_lex_2 x0.val x1.val, (@total_execution_ctx_with_lex_2 x0.val x1.val x0.property x1.property).2⟩
def execution_ctx_with_lex_same_2 (x0 : Clean .t_execution_ctx) (x1 : Clean (.seq .t_env_loc)) : Clean .t_execution_ctx :=
  ⟨@F.execution_ctx_with_lex_same_2 x0.val x1.val, (@total_execution_ctx_with_lex_same_2 x0.val x1.val x0.property x1.property).2⟩
def false_0 : Clean .t_bool :=
  ⟨@F.false_0, (@total_false_0).2⟩
def true_0 : Clean .t_bool :=
  ⟨@F.true_0, (@total_true_0).2⟩
def strictness_false_0 : Clean .t_bool :=
  ⟨@F.strictness_false_0, (@total_strictness_false_0).2⟩
def strictness_true_0 : Clean .t_bool :=
  ⟨@F.strictness_true_0, (@total_strictness_true_0).2⟩
def throw_true_0 : Clean .t_bool :=
  ⟨@F.throw_true_0, (@total_throw_true_0).2⟩
def throw_false_0 : Clean .t_bool :=
  ⟨@F.throw_false_0, (@total_throw_false_0).2⟩
def throw_irrelevant_0 : Clean .t_bool :=
  ⟨@F.throw_irrelevant_0, (@total_throw_irrelevant_0).2⟩
def provide_this_true_0 : Clean .t_bool :=
  ⟨@F.provide_this_true_0, (@total_provide_this_true_0).2⟩
def funcbody_empty_1 (x0 : Clean .t_funcbody) : Clean .t_bool :=
  ⟨@F.funcbody_empty_1 x0.val, (@total_funcbody_empty_1 x0.val x0.property).2⟩
def funcbody_is_strict_1 (x0 : Clean .t_funcbody) (nested : 0 < (x0.val.val.atN 0).args.length) (len0 : 0 < x0.val.val.args.length) : Clean .t_bool :=
  ⟨@F.funcbody_is_strict_1 x0.val, (@total_funcbody_is_strict_1 x0.val x0.property nested len0).2⟩
def funcbody_prog_1 (x0 : Clean .t_funcbody) (len0 : 0 < x0.val.val.args.length) : Clean .t_prog :=
  ⟨@F.funcbody_prog_1 x0.val, (@total_funcbody_prog_1 x0.val x0.property len0).2⟩
def funcdecl_body_1 (x0 : Clean .t_funcdecl) (len0 : 2 < x0.val.val.args.length) : Clean .t_funcbody :=
  ⟨@F.funcdecl_body_1 x0.val, (@total_funcdecl_body_1 x0.val x0.property len0).2⟩
def funcdecl_name_1 (x0 : Clean .t_funcdecl) (len0 : 0 < x0.val.val.args.length) : Clean .t_string :=
  ⟨@F.funcdecl_name_1 x0.val, (@total_funcdecl_name_1 x0.val x0.property len0).2⟩
def funcdecl_parameters_1 (x0 : Clean .t_funcdecl) (len0 : 1 < x0.val.val.args.length) : Clean (.seq .t_string) :=
  ⟨@F.funcdecl_parameters_1 x0.val, (@total_funcdecl_parameters_1 x0.val x0.property len0).2⟩
def implementation_prealloc_1 (x0 : Clean .t_prealloc) : Clean .t_bool :=
  ⟨@F.implementation_prealloc_1 x0.val, (@total_implementation_prealloc_1 x0.val x0.property).2⟩
def inequality_op_3 (x0 : Clean .t_binary_op) (x1 : Clean .t_bool) (x2 : Clean .t_bool) : Clean .t_bool :=
  ⟨@F.inequality_op_3 x0.val x1.val x2.val, (@total_inequality_op_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def inequality_test_primitive_2 (x0 : Clean .t_prim) (x1 : Clean .t_prim) (u0 : Datum) (e0 : x0.val.val = .val (.primitive u0)) (u1 : Datum) (e1 : x1.val.val = .val (.primitive u1)) : Clean .t_prim :=
  ⟨@F.inequality_test_primitive_2 x0.val x1.val, (@total_inequality_test_primitive_2 x0.val x1.val x0.property x1.property u0 e0 u1 e1).2⟩
def is_callable_2 (x0 : Clean .t_state) (x1 : Clean .t_value) : Clean .t_bool :=
  ⟨@F.is_callable_2 x0.val x1.val, (@total_is_callable_2 x0.val x1.val x0.property x1.property).2⟩
def is_syntactic_eval_1 (x0 : Clean .t_expr) : Clean .t_bool :=
  ⟨@F.is_syntactic_eval_1 x0.val, (@total_is_syntactic_eval_1 x0.val x0.property).2⟩
def lazy_op_2 (x0 : Clean .t_binary_op) (x1 : Clean .t_bool) : Clean .t_bool :=
  ⟨@F.lazy_op_2 x0.val x1.val, (@total_lazy_op_2 x0.val x1.val x0.property x1.property).2⟩
def length_1 {a : Ty} (x0 : Clean (.seq a)) : Clean .t_int :=
  ⟨@F.length_1 a x0.val, (@total_length_1 a x0.val x0.property).2⟩
def lexical_env_alloc_decl_2 (x0 : Clean .t_state) (x1 : Clean (.seq .t_env_loc)) (len : 2 < x0.val.val.args.length) (i : Int) (next : x0.val.val.atN 2 = .z i) : Clean (.pair (.seq .t_env_loc) .t_state) :=
  ⟨@F.lexical_env_alloc_decl_2 x0.val x1.val, (@total_lexical_env_alloc_decl_2 x0.val x1.val x0.property x1.property len i next).2⟩
def lexical_env_alloc_object_4 (x0 : Clean .t_state) (x1 : Clean (.seq .t_env_loc)) (x2 : Clean .t_object_loc) (x3 : Clean .t_bool) (len : 2 < x0.val.val.args.length) (i : Int) (next : x0.val.val.atN 2 = .z i) : Clean (.pair (.seq .t_env_loc) .t_state) :=
  ⟨@F.lexical_env_alloc_object_4 x0.val x1.val x2.val x3.val, (@total_lexical_env_alloc_object_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property len i next).2⟩
def method_of_preftype_1 (x0 : Clean .t_preftype) : Clean .t_string :=
  ⟨@F.method_of_preftype_1 x0.val, (@total_method_of_preftype_1 x0.val x0.property).2⟩
def mutability_is_mutable_1 (x0 : Clean .t_mutability) : Clean .t_bool :=
  ⟨@F.mutability_is_mutable_1 x0.val, (@total_mutability_is_mutable_1 x0.val x0.property).2⟩
def mutability_of_bool_1 (x0 : Clean .t_bool) : Clean .t_mutability :=
  ⟨@F.mutability_of_bool_1 x0.val, (@total_mutability_of_bool_1 x0.val x0.property).2⟩
def neg_1 (x0 : Clean .t_bool) : Clean .t_bool :=
  ⟨@F.neg_1 x0.val, (@total_neg_1 x0.val x0.property).2⟩
def negb_1 (x0 : Clean .t_bool) : Clean .t_bool :=
  ⟨@F.negb_1 x0.val, (@total_negb_1 x0.val x0.property).2⟩
def nil_0 {a : Ty} : Clean (.seq a) :=
  ⟨@F.nil_0 a, (@total_nil_0 a).2⟩
def null_0 : Clean .t_prim :=
  ⟨@F.null_0, (@total_null_0).2⟩
def undef_0 : Clean .t_prim :=
  ⟨@F.undef_0, (@total_undef_0).2⟩
def object_alloc_2 (x0 : Clean .t_state) (x1 : Clean .t_object) (objs env : T) (i : Int) (e0 : x0.val.val = .node "state" [objs,env,.z i]) : Clean (.pair .t_object_loc .t_state) :=
  ⟨@F.object_alloc_2 x0.val x1.val, (@total_object_alloc_2 x0.val x1.val x0.property x1.property objs env i e0).2⟩
def object_binds_3 (x0 : Clean .t_state) (x1 : Clean .t_object_loc) (x2 : Clean .t_object) : Clean .t_bool :=
  ⟨@F.object_binds_3 x0.val x1.val x2.val, (@total_object_binds_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def object_class_3 (x0 : Clean .t_state) (x1 : Clean .t_object_loc) (x2 : Clean .t_string) : Clean .t_bool :=
  ⟨@F.object_class_3 x0.val x1.val x2.val, (@total_object_class_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def object_extensible_3 (x0 : Clean .t_state) (x1 : Clean .t_object_loc) (x2 : Clean .t_bool) : Clean .t_bool :=
  ⟨@F.object_extensible_3 x0.val x1.val x2.val, (@total_object_extensible_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def object_for_args_object_6 (x0 : Clean .t_object) (x1 : Clean .t_object_loc) (x2 : Clean .t_builtin_get) (x3 : Clean .t_builtin_get_own_prop) (x4 : Clean .t_builtin_define_own_prop) (x5 : Clean .t_builtin_delete) (obj : IsObj x0.val.val) : Clean .t_object :=
  ⟨@F.object_for_args_object_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_object_for_args_object_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property obj).2⟩
def object_for_array_2 (x0 : Clean .t_object) (x1 : Clean .t_builtin_define_own_prop) (obj : IsObj x0.val.val) : Clean .t_object :=
  ⟨@F.object_for_array_2 x0.val x1.val, (@total_object_for_array_2 x0.val x1.val x0.property x1.property obj).2⟩
def object_heap_set_extensible_4 (x0 : Clean .t_bool) (x1 : Clean .t_state) (x2 : Clean .t_object_loc) (x3 : Clean .t_state) : Clean .t_bool :=
  ⟨@F.object_heap_set_extensible_4 x0.val x1.val x2.val x3.val, (@total_object_heap_set_extensible_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def object_method_4 {a : Ty} (x0 : Clean (.slot a)) (x1 : Clean .t_state) (x2 : Clean .t_object_loc) (x3 : Clean a) : Clean .t_bool :=
  ⟨@F.object_method_4 a x0.val x1.val x2.val x3.val, (@total_object_method_4 a x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def object_new_2 (x0 : Clean .t_value) (x1 : Clean .t_string) : Clean .t_object :=
  ⟨@F.object_new_2 x0.val x1.val, (@total_object_new_2 x0.val x1.val x0.property x1.property).2⟩
def object_prim_value_3 (x0 : Clean .t_state) (x1 : Clean .t_object_loc) (x2 : Clean .t_value) : Clean .t_bool :=
  ⟨@F.object_prim_value_3 x0.val x1.val x2.val, (@total_object_prim_value_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def object_proto_3 (x0 : Clean .t_state) (x1 : Clean .t_object_loc) (x2 : Clean .t_value) : Clean .t_bool :=
  ⟨@F.object_proto_3 x0.val x1.val x2.val, (@total_object_proto_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def object_properties_enumerable_keys_as_list_3 (x0 : Clean .t_state) (x1 : Clean .t_object_loc) (x2 : Clean (.seq .t_string)) : Clean .t_bool :=
  ⟨@F.object_properties_enumerable_keys_as_list_3 x0.val x1.val x2.val, (@total_object_properties_enumerable_keys_as_list_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def object_properties_keys_as_list_3 (x0 : Clean .t_state) (x1 : Clean .t_object_loc) (x2 : Clean (.seq .t_string)) : Clean .t_bool :=
  ⟨@F.object_properties_keys_as_list_3 x0.val x1.val x2.val, (@total_object_properties_keys_as_list_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def object_property_4 (x0 : Clean .t_state) (x1 : Clean .t_object_loc) (x2 : Clean .t_string) (x3 : Clean (.opt .t_attributes)) (u2 : List Nat) (e2 : x2.val.val = units u2) : Clean .t_bool :=
  ⟨@F.object_property_4 x0.val x1.val x2.val x3.val, (@total_object_property_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property u2 e2).2⟩
def object_rem_property_4 (x0 : Clean .t_state) (x1 : Clean .t_object_loc) (x2 : Clean .t_string) (x3 : Clean .t_state) (u2 : List Nat) (e2 : x2.val.val = units u2) : Clean .t_bool :=
  ⟨@F.object_rem_property_4 x0.val x1.val x2.val x3.val, (@total_object_rem_property_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property u2 e2).2⟩
def object_set_class_2 (x0 : Clean .t_object) (x1 : Clean .t_string) : Clean .t_object :=
  ⟨@F.object_set_class_2 x0.val x1.val, (@total_object_set_class_2 x0.val x1.val x0.property x1.property).2⟩
def object_set_extensible_2 (x0 : Clean .t_object) (x1 : Clean .t_bool) (obj : IsObj x0.val.val) : Clean .t_object :=
  ⟨@F.object_set_extensible_2 x0.val x1.val, (@total_object_set_extensible_2 x0.val x1.val x0.property x1.property obj).2⟩
def object_with_extension_2 (x0 : Clean .t_object) (x1 : Clean .t_bool) (obj : IsObj x0.val.val) : Clean .t_object :=
  ⟨@F.object_with_extension_2 x0.val x1.val, (@total_object_with_extension_2 x0.val x1.val x0.property x1.property obj).2⟩
def object_set_property_5 (x0 : Clean .t_state) (x1 : Clean .t_object_loc) (x2 : Clean .t_string) (x3 : Clean .t_attributes) (x4 : Clean .t_state) (u2 : List Nat) (e2 : x2.val.val = units u2) (u3 : Objects.Descriptor) (e3 : x3.val.val = .attr u3) : Clean .t_bool :=
  ⟨@F.object_set_property_5 x0.val x1.val x2.val x3.val x4.val, (@total_object_set_property_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property u2 e2 u3 e3).2⟩
def object_set_proto_2 (x0 : Clean .t_object) (x1 : Clean .t_value) (obj : IsObj x0.val.val) : Clean .t_object :=
  ⟨@F.object_set_proto_2 x0.val x1.val, (@total_object_set_proto_2 x0.val x1.val x0.property x1.property obj).2⟩
def object_with_primitive_value_2 (x0 : Clean .t_object) (x1 : Clean .t_value) (obj : IsObj x0.val.val) : Clean .t_object :=
  ⟨@F.object_with_primitive_value_2 x0.val x1.val, (@total_object_with_primitive_value_2 x0.val x1.val x0.property x1.property obj).2⟩
def object_with_details_8 (x0 : Clean .t_object) (x1 : Clean (.opt (.seq .t_env_loc))) (x2 : Clean (.opt (.seq .t_string))) (x3 : Clean (.opt .t_funcbody)) (x4 : Clean (.opt .t_object_loc)) (x5 : Clean (.opt .t_value)) (x6 : Clean (.opt (.seq .t_value))) (x7 : Clean (.opt .t_object_loc)) (obj : IsObj x0.val.val) : Clean .t_object :=
  ⟨@F.object_with_details_8 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val, (@total_object_with_details_8 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property x7.property obj).2⟩
def object_with_get_2 (x0 : Clean .t_object) (x1 : Clean .t_builtin_get) (obj : IsObj x0.val.val) : Clean .t_object :=
  ⟨@F.object_with_get_2 x0.val x1.val, (@total_object_with_get_2 x0.val x1.val x0.property x1.property obj).2⟩
def object_with_get_own_property_2 (x0 : Clean .t_object) (x1 : Clean .t_builtin_get_own_prop) (obj : IsObj x0.val.val) : Clean .t_object :=
  ⟨@F.object_with_get_own_property_2 x0.val x1.val, (@total_object_with_get_own_property_2 x0.val x1.val x0.property x1.property obj).2⟩
def object_with_invokation_4 (x0 : Clean .t_object) (x1 : Clean (.opt .t_construct)) (x2 : Clean (.opt .t_call)) (x3 : Clean (.opt .t_builtin_has_instance)) (obj : IsObj x0.val.val) : Clean .t_object :=
  ⟨@F.object_with_invokation_4 x0.val x1.val x2.val x3.val, (@total_object_with_invokation_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property obj).2⟩
def object_write_3 (x0 : Clean .t_state) (x1 : Clean .t_object_loc) (x2 : Clean .t_object) (len : 0 < x0.val.val.args.length) : Clean .t_state :=
  ⟨@F.object_write_3 x0.val x1.val x2.val, (@total_object_write_3 x0.val x1.val x2.val x0.property x1.property x2.property len).2⟩
def other_preftypes_1 (x0 : Clean .t_preftype) : Clean .t_preftype :=
  ⟨@F.other_preftypes_1 x0.val, (@total_other_preftypes_1 x0.val x0.property).2⟩
def out_void_1 (x0 : Clean .t_state) : Clean .t_out :=
  ⟨@F.out_void_1 x0.val, (@total_out_void_1 x0.val x0.property).2⟩
def parse_3 (x0 : Clean .t_string) (x1 : Clean .t_bool) (x2 : Clean .t_prog) : Clean .t_bool :=
  ⟨@F.parse_3 x0.val x1.val x2.val, (@total_parse_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def prepost_op_3 (x0 : Clean .t_unary_op) (x1 : Clean .t_unary) (x2 : Clean .t_bool) : Clean .t_bool :=
  ⟨@F.prepost_op_3 x0.val x1.val x2.val, (@total_prepost_op_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def prepost_unary_op_1 (x0 : Clean .t_unary_op) : Clean .t_bool :=
  ⟨@F.prepost_unary_op_1 x0.val, (@total_prepost_unary_op_1 x0.val x0.property).2⟩
def regular_unary_op_1 (x0 : Clean .t_unary_op) : Clean .t_bool :=
  ⟨@F.regular_unary_op_1 x0.val, (@total_regular_unary_op_1 x0.val x0.property).2⟩
def prog_funcdecl_1 (x0 : Clean .t_prog) (len : 1 < x0.val.val.args.length) : Clean (.seq .t_funcdecl) :=
  ⟨@F.prog_funcdecl_1 x0.val, (@total_prog_funcdecl_1 x0.val x0.property len).2⟩
def prog_intro_strictness_1 (x0 : Clean .t_prog) (len0 : 0 < x0.val.val.args.length) : Clean .t_bool :=
  ⟨@F.prog_intro_strictness_1 x0.val, (@total_prog_intro_strictness_1 x0.val x0.property len0).2⟩
def prog_vardecl_1 (x0 : Clean .t_prog) (shape : VarShape x0.val.val) : Clean (.seq .t_string) :=
  ⟨@F.prog_vardecl_1 x0.val, (@total_prog_vardecl_1 x0.val x0.property shape).2⟩
def puremath_op_2 (x0 : Clean .t_binary_op) (x1 : Clean .t_math) : Clean .t_bool :=
  ⟨@F.puremath_op_2 x0.val x1.val, (@total_puremath_op_2 x0.val x1.val x0.property x1.property).2⟩
def ref_base_1 (x0 : Clean .t_ref) (len0 : 0 < x0.val.val.args.length) : Clean .t_ref_base_type :=
  ⟨@F.ref_base_1 x0.val, (@total_ref_base_1 x0.val x0.property len0).2⟩
def ref_create_env_loc_3 (x0 : Clean .t_env_loc) (x1 : Clean .t_string) (x2 : Clean .t_bool) : Clean .t_ref :=
  ⟨@F.ref_create_env_loc_3 x0.val x1.val x2.val, (@total_ref_create_env_loc_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def ref_create_value_3 (x0 : Clean .t_value) (x1 : Clean .t_string) (x2 : Clean .t_bool) : Clean .t_ref :=
  ⟨@F.ref_create_value_3 x0.val x1.val x2.val, (@total_ref_create_value_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def ref_has_primitive_base_1 (x0 : Clean .t_ref) : Clean .t_bool :=
  ⟨@F.ref_has_primitive_base_1 x0.val, (@total_ref_has_primitive_base_1 x0.val x0.property).2⟩
def ref_is_property_1 (x0 : Clean .t_ref) : Clean .t_bool :=
  ⟨@F.ref_is_property_1 x0.val, (@total_ref_is_property_1 x0.val x0.property).2⟩
def ref_is_unresolvable_1 (x0 : Clean .t_ref) : Clean .t_bool :=
  ⟨@F.ref_is_unresolvable_1 x0.val, (@total_ref_is_unresolvable_1 x0.val x0.property).2⟩
def ref_strict_1 (x0 : Clean .t_ref) (len0 : 2 < x0.val.val.args.length) : Clean .t_bool :=
  ⟨@F.ref_strict_1 x0.val, (@total_ref_strict_1 x0.val x0.property len0).2⟩
def ref_is_env_record_2 (x0 : Clean .t_ref) (x1 : Clean .t_env_loc) : Clean .t_bool :=
  ⟨@F.ref_is_env_record_2 x0.val x1.val, (@total_ref_is_env_record_2 x0.val x1.val x0.property x1.property).2⟩
def ref_is_value_2 (x0 : Clean .t_ref) (x1 : Clean .t_value) : Clean .t_bool :=
  ⟨@F.ref_is_value_2 x0.val x1.val, (@total_ref_is_value_2 x0.val x1.val x0.property x1.property).2⟩
def ref_name_1 (x0 : Clean .t_ref) (len0 : 1 < x0.val.val.args.length) : Clean .t_string :=
  ⟨@F.ref_name_1 x0.val, (@total_ref_name_1 x0.val x0.property len0).2⟩
def regular_binary_op_1 (x0 : Clean .t_binary_op) : Clean .t_bool :=
  ⟨@F.regular_binary_op_1 x0.val, (@total_regular_binary_op_1 x0.val x0.property).2⟩
def res_break_1 (x0 : Clean .t_label) : Clean .t_res :=
  ⟨@F.res_break_1 x0.val, (@total_res_break_1 x0.val x0.property).2⟩
def res_continue_1 (x0 : Clean .t_label) : Clean .t_res :=
  ⟨@F.res_continue_1 x0.val, (@total_res_continue_1 x0.val x0.property).2⟩
def res_empty_0 : Clean .t_res :=
  ⟨@F.res_empty_0, (@total_res_empty_0).2⟩
def res_intro_3 (x0 : Clean .t_restype) (x1 : Clean .t_resvalue) (x2 : Clean .t_label) : Clean .t_res :=
  ⟨@F.res_intro_3 x0.val x1.val x2.val, (@total_res_intro_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def res_label_in_2 (x0 : Clean .t_res) (x1 : Clean (.seq .t_label)) : Clean .t_bool :=
  ⟨@F.res_label_in_2 x0.val x1.val, (@total_res_label_in_2 x0.val x1.val x0.property x1.property).2⟩
def res_normal_1 (x0 : Clean .t_resvalue) : Clean .t_res :=
  ⟨@F.res_normal_1 x0.val, (@total_res_normal_1 x0.val x0.property).2⟩
def res_overwrite_value_if_empty_2 (x0 : Clean .t_resvalue) (x1 : Clean .t_res) : Clean .t_res :=
  ⟨@F.res_overwrite_value_if_empty_2 x0.val x1.val, (@total_res_overwrite_value_if_empty_2 x0.val x1.val x0.property x1.property).2⟩
def res_return_1 (x0 : Clean .t_resvalue) : Clean .t_res :=
  ⟨@F.res_return_1 x0.val, (@total_res_return_1 x0.val x0.property).2⟩
def res_throw_1 (x0 : Clean .t_resvalue) : Clean .t_res :=
  ⟨@F.res_throw_1 x0.val, (@total_res_throw_1 x0.val x0.property).2⟩
def res_type_1 (x0 : Clean .t_res) (len0 : 0 < x0.val.val.args.length) : Clean .t_restype :=
  ⟨@F.res_type_1 x0.val, (@total_res_type_1 x0.val x0.property len0).2⟩
def res_value_1 (x0 : Clean .t_res) (len0 : 1 < x0.val.val.args.length) : Clean .t_resvalue :=
  ⟨@F.res_value_1 x0.val, (@total_res_value_1 x0.val x0.property len0).2⟩
def resvalue_is_ref_1 (x0 : Clean .t_resvalue) : Clean .t_bool :=
  ⟨@F.resvalue_is_ref_1 x0.val, (@total_resvalue_is_ref_1 x0.val x0.property).2⟩
def ret_2 {a : Ty} (x0 : Clean .t_state) (x1 : Clean a) : Clean (.reply a) :=
  ⟨@F.ret_2 a x0.val x1.val, (@total_ret_2 a x0.val x1.val x0.property x1.property).2⟩
def specret_val_2 {a : Ty} (x0 : Clean .t_state) (x1 : Clean a) : Clean (.reply a) :=
  ⟨@F.specret_val_2 a x0.val x1.val, (@total_specret_val_2 a x0.val x1.val x0.property x1.property).2⟩
def shift_op_3 (x0 : Clean .t_binary_op) (x1 : Clean .t_bool) (x2 : Clean .t_bits) : Clean .t_bool :=
  ⟨@F.shift_op_3 x0.val x1.val x2.val, (@total_shift_op_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_function_get_error_case_3 (x0 : Clean .t_state) (x1 : Clean .t_string) (x2 : Clean .t_value) : Clean .t_bool :=
  ⟨@F.spec_function_get_error_case_3 x0.val x1.val x2.val, (@total_spec_function_get_error_case_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_identifier_resolution_2 (x0 : Clean .t_execution_ctx) (x1 : Clean .t_string) (len : 3 < x0.val.val.args.length) : Clean (.request .t_ref) :=
  ⟨@F.spec_identifier_resolution_2 x0.val x1.val, (@total_spec_identifier_resolution_2 x0.val x1.val x0.property x1.property len).2⟩
def spec_to_primitive_auto_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_to_primitive_auto_1 x0.val, (@total_spec_to_primitive_auto_1 x0.val x0.property).2⟩
def state_initial_0 : Clean .t_state :=
  ⟨@F.state_initial_0, (@total_state_initial_0).2⟩
def strict_equality_test_2 (x0 : Clean .t_value) (x1 : Clean .t_value) : Clean .t_bool :=
  ⟨@F.strict_equality_test_2 x0.val x1.val, (@total_strict_equality_test_2 x0.val x1.val x0.property x1.property).2⟩
def string_of_propname_1 (x0 : Clean .t_propname) (d : Datum) (prop : x0.val.val.atN 0 = .val (.primitive d)) : Clean .t_string :=
  ⟨@F.string_of_propname_1 x0.val, (@total_string_of_propname_1 x0.val x0.property d prop).2⟩
def string_sub_3 (x0 : Clean .t_string) (x1 : Clean .t_int) (x2 : Clean .t_int) (u0 : List Nat) (e0 : x0.val.val = units u0) (u1 : Int) (e1 : x1.val.val = .z u1) (u2 : Int) (e2 : x2.val.val = .z u2) : Clean .t_string :=
  ⟨@F.string_sub_3 x0.val x1.val x2.val, (@total_string_sub_3 x0.val x1.val x2.val x0.property x1.property x2.property u0 e0 u1 e1 u2 e2).2⟩
def type_of_1 (x0 : Clean .t_value) : Clean .t_type :=
  ⟨@F.type_of_1 x0.val, (@total_type_of_1 x0.val x0.property).2⟩
def typeof_value_2 (x0 : Clean .t_state) (x1 : Clean .t_value) : Clean .t_string :=
  ⟨@F.typeof_value_2 x0.val x1.val, (@total_typeof_value_2 x0.val x1.val x0.property x1.property).2⟩
def unsome_default_2 {a : Ty} (x0 : Clean a) (x1 : Clean (.opt a)) (presentArg : ¬ (x1.val.val == absent) = true → 0 < x1.val.val.args.length) : Clean a :=
  ⟨@F.unsome_default_2 a x0.val x1.val, (@total_unsome_default_2 a x0.val x1.val x0.property x1.property presentArg).2⟩
def value_viewable_as_4 (x0 : Clean .t_string) (x1 : Clean .t_state) (x2 : Clean .t_value) (x3 : Clean .t_prim) : Clean .t_bool :=
  ⟨@F.value_viewable_as_4 x0.val x1.val x2.val x3.val, (@total_value_viewable_as_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def vret_2 (x0 : Clean .t_state) (x1 : Clean .t_value) : Clean (.reply .t_value) :=
  ⟨@F.vret_2 x0.val x1.val, (@total_vret_2 x0.val x1.val x0.property x1.property).2⟩
def sym47 {a : Ty} (x0 : Clean a) (x1 : Clean (.seq a)) : Clean (.seq a) :=
  ⟨@F.sym47 a x0.val x1.val, (@total_sym47 a x0.val x1.val x0.property x1.property).2⟩
def abort_intercepted_expr_1 (x0 : Clean .t_ext_expr) : Clean .t_bool :=
  ⟨@F.abort_intercepted_expr_1 x0.val, (@total_abort_intercepted_expr_1 x0.val x0.property).2⟩
def out_of_ext_expr_1 (x0 : Clean .t_ext_expr) (pos : Positions x0.val.val) : Clean (.opt .t_out) :=
  ⟨@F.out_of_ext_expr_1 x0.val, (@total_out_of_ext_expr_1 x0.val x0.property pos).2⟩
def abort_intercepted_stat_1 (x0 : Clean .t_ext_stat) : Clean .t_bool :=
  ⟨@F.abort_intercepted_stat_1 x0.val, (@total_abort_intercepted_stat_1 x0.val x0.property).2⟩
def out_of_ext_stat_1 (x0 : Clean .t_ext_stat) (pos : Positions x0.val.val) : Clean (.opt .t_out) :=
  ⟨@F.out_of_ext_stat_1 x0.val, (@total_out_of_ext_stat_1 x0.val x0.property pos).2⟩
def abort_intercepted_prog_1 (x0 : Clean .t_ext_prog) : Clean .t_bool :=
  ⟨@F.abort_intercepted_prog_1 x0.val, (@total_abort_intercepted_prog_1 x0.val x0.property).2⟩
def out_of_ext_prog_1 (x0 : Clean .t_ext_prog) (pos : Positions x0.val.val) : Clean (.opt .t_out) :=
  ⟨@F.out_of_ext_prog_1 x0.val, (@total_out_of_ext_prog_1 x0.val x0.property pos).2⟩
def abort_intercepted_spec_1 {a : Ty} (x0 : Clean (.request a)) : Clean .t_bool :=
  ⟨@F.abort_intercepted_spec_1 a x0.val, (@total_abort_intercepted_spec_1 a x0.val x0.property).2⟩
def out_of_ext_spec_1 {a : Ty} (x0 : Clean (.request a)) (pos : Positions x0.val.val) : Clean (.opt .t_out) :=
  ⟨@F.out_of_ext_spec_1 a x0.val, (@total_out_of_ext_spec_1 a x0.val x0.property pos).2⟩
def object_proto__1 (x0 : Clean .t_object) (obj : IsObj x0.val.val) (mapped : Mapped (x0.val.val.atN 2)) : Clean .t_value :=
  ⟨@F.object_proto__1 x0.val, (@total_object_proto__1 x0.val x0.property obj mapped).2⟩
def object_class__0 : Clean (.slot .t_string) :=
  ⟨@F.object_class__0, (@total_object_class__0).2⟩
def object_class__1 (x0 : Clean .t_object) (obj : IsObj x0.val.val) (mapped : Mapped (x0.val.val.atN 2)) : Clean .t_string :=
  ⟨@F.object_class__1 x0.val, (@total_object_class__1 x0.val x0.property obj mapped).2⟩
def object_extensible__1 (x0 : Clean .t_object) (obj : IsObj x0.val.val) (mapped : Mapped (x0.val.val.atN 2)) : Clean .t_bool :=
  ⟨@F.object_extensible__1 x0.val, (@total_object_extensible__1 x0.val x0.property obj mapped).2⟩
def object_prim_value__1 (x0 : Clean .t_object) (obj : IsObj x0.val.val) (mapped : Mapped (x0.val.val.atN 2)) : Clean (.opt .t_value) :=
  ⟨@F.object_prim_value__1 x0.val, (@total_object_prim_value__1 x0.val x0.property obj mapped).2⟩
def object_get__0 : Clean (.slot .t_builtin_get) :=
  ⟨@F.object_get__0, (@total_object_get__0).2⟩
def object_get_own_prop__0 : Clean (.slot .t_builtin_get_own_prop) :=
  ⟨@F.object_get_own_prop__0, (@total_object_get_own_prop__0).2⟩
def object_get_own_prop__1 (x0 : Clean .t_object) (obj : IsObj x0.val.val) (mapped : Mapped (x0.val.val.atN 2)) : Clean .t_builtin_get_own_prop :=
  ⟨@F.object_get_own_prop__1 x0.val, (@total_object_get_own_prop__1 x0.val x0.property obj mapped).2⟩
def object_get_prop__0 : Clean (.slot .t_builtin_get_prop) :=
  ⟨@F.object_get_prop__0, (@total_object_get_prop__0).2⟩
def object_put__0 : Clean (.slot .t_builtin_put) :=
  ⟨@F.object_put__0, (@total_object_put__0).2⟩
def object_can_put__0 : Clean (.slot .t_builtin_can_put) :=
  ⟨@F.object_can_put__0, (@total_object_can_put__0).2⟩
def object_has_prop__0 : Clean (.slot .t_builtin_has_prop) :=
  ⟨@F.object_has_prop__0, (@total_object_has_prop__0).2⟩
def object_delete__0 : Clean (.slot .t_builtin_delete) :=
  ⟨@F.object_delete__0, (@total_object_delete__0).2⟩
def object_default_value__0 : Clean (.slot .t_builtin_default_value) :=
  ⟨@F.object_default_value__0, (@total_object_default_value__0).2⟩
def object_define_own_prop__0 : Clean (.slot .t_builtin_define_own_prop) :=
  ⟨@F.object_define_own_prop__0, (@total_object_define_own_prop__0).2⟩
def object_construct__0 : Clean (.slot (.opt .t_construct)) :=
  ⟨@F.object_construct__0, (@total_object_construct__0).2⟩
def object_call__0 : Clean (.slot (.opt .t_call)) :=
  ⟨@F.object_call__0, (@total_object_call__0).2⟩
def object_has_instance__0 : Clean (.slot (.opt .t_builtin_has_instance)) :=
  ⟨@F.object_has_instance__0, (@total_object_has_instance__0).2⟩
def object_scope__0 : Clean (.slot (.opt (.seq .t_env_loc))) :=
  ⟨@F.object_scope__0, (@total_object_scope__0).2⟩
def object_formal_parameters__0 : Clean (.slot (.opt (.seq .t_string))) :=
  ⟨@F.object_formal_parameters__0, (@total_object_formal_parameters__0).2⟩
def object_code__0 : Clean (.slot (.opt .t_funcbody)) :=
  ⟨@F.object_code__0, (@total_object_code__0).2⟩
def object_target_function__0 : Clean (.slot (.opt .t_object_loc)) :=
  ⟨@F.object_target_function__0, (@total_object_target_function__0).2⟩
def object_bound_this__0 : Clean (.slot (.opt .t_value)) :=
  ⟨@F.object_bound_this__0, (@total_object_bound_this__0).2⟩
def object_bound_args__0 : Clean (.slot (.opt (.seq .t_value))) :=
  ⟨@F.object_bound_args__0, (@total_object_bound_args__0).2⟩
def object_parameter_map__0 : Clean (.slot (.opt .t_object_loc)) :=
  ⟨@F.object_parameter_map__0, (@total_object_parameter_map__0).2⟩
def lit0 : Clean .t_string :=
  ⟨@F.lit0, (@total_lit0).2⟩
def lit1 : Clean .t_string :=
  ⟨@F.lit1, (@total_lit1).2⟩
def lit2 : Clean .t_string :=
  ⟨@F.lit2, (@total_lit2).2⟩
def lit3 : Clean .t_string :=
  ⟨@F.lit3, (@total_lit3).2⟩
def lit4 : Clean .t_string :=
  ⟨@F.lit4, (@total_lit4).2⟩
def lit5 : Clean .t_string :=
  ⟨@F.lit5, (@total_lit5).2⟩
def lit6 : Clean .t_string :=
  ⟨@F.lit6, (@total_lit6).2⟩
def lit7 : Clean .t_string :=
  ⟨@F.lit7, (@total_lit7).2⟩
def lit8 : Clean .t_string :=
  ⟨@F.lit8, (@total_lit8).2⟩
def lit9 : Clean .t_string :=
  ⟨@F.lit9, (@total_lit9).2⟩
def lit10 : Clean .t_string :=
  ⟨@F.lit10, (@total_lit10).2⟩
def lit11 : Clean .t_string :=
  ⟨@F.lit11, (@total_lit11).2⟩
def lit12 : Clean .t_string :=
  ⟨@F.lit12, (@total_lit12).2⟩
def lit13 : Clean .t_string :=
  ⟨@F.lit13, (@total_lit13).2⟩
def lit14 : Clean .t_string :=
  ⟨@F.lit14, (@total_lit14).2⟩
def lit15 : Clean .t_string :=
  ⟨@F.lit15, (@total_lit15).2⟩
def lit16 : Clean .t_string :=
  ⟨@F.lit16, (@total_lit16).2⟩
def lit17 : Clean .t_string :=
  ⟨@F.lit17, (@total_lit17).2⟩
def lit18 : Clean .t_string :=
  ⟨@F.lit18, (@total_lit18).2⟩
def lit19 : Clean .t_string :=
  ⟨@F.lit19, (@total_lit19).2⟩
def lit20 : Clean .t_string :=
  ⟨@F.lit20, (@total_lit20).2⟩
def lit21 : Clean .t_string :=
  ⟨@F.lit21, (@total_lit21).2⟩
def lit22 : Clean .t_string :=
  ⟨@F.lit22, (@total_lit22).2⟩
def lit23 : Clean .t_string :=
  ⟨@F.lit23, (@total_lit23).2⟩
def lit24 : Clean .t_string :=
  ⟨@F.lit24, (@total_lit24).2⟩
def lit25 : Clean .t_string :=
  ⟨@F.lit25, (@total_lit25).2⟩
def lit26 : Clean .t_string :=
  ⟨@F.lit26, (@total_lit26).2⟩
def lit27 : Clean .t_string :=
  ⟨@F.lit27, (@total_lit27).2⟩
def lit28 : Clean .t_string :=
  ⟨@F.lit28, (@total_lit28).2⟩
def lit29 : Clean .t_string :=
  ⟨@F.lit29, (@total_lit29).2⟩
def lit30 : Clean .t_string :=
  ⟨@F.lit30, (@total_lit30).2⟩
def lit31 : Clean .t_string :=
  ⟨@F.lit31, (@total_lit31).2⟩
def lit32 : Clean .t_string :=
  ⟨@F.lit32, (@total_lit32).2⟩
def lit33 : Clean .t_string :=
  ⟨@F.lit33, (@total_lit33).2⟩
def lit34 : Clean .t_string :=
  ⟨@F.lit34, (@total_lit34).2⟩
def lit35 : Clean .t_string :=
  ⟨@F.lit35, (@total_lit35).2⟩
def attributes_accessor_of_1 (x0 : Clean .t_attributes_accessor) : Clean .t_attributes :=
  ⟨@F.attributes_accessor_of_1 x0.val, (@total_attributes_accessor_of_1 x0.val x0.property).2⟩
def attributes_data_of_1 (x0 : Clean .t_attributes_data) : Clean .t_attributes :=
  ⟨@F.attributes_data_of_1 x0.val, (@total_attributes_data_of_1 x0.val x0.property).2⟩
def binary_op_add_0 : Clean .t_binary_op :=
  ⟨@F.binary_op_add_0, (@total_binary_op_add_0).2⟩
def binary_op_coma_0 : Clean .t_binary_op :=
  ⟨@F.binary_op_coma_0, (@total_binary_op_coma_0).2⟩
def binary_op_disequal_0 : Clean .t_binary_op :=
  ⟨@F.binary_op_disequal_0, (@total_binary_op_disequal_0).2⟩
def binary_op_equal_0 : Clean .t_binary_op :=
  ⟨@F.binary_op_equal_0, (@total_binary_op_equal_0).2⟩
def binary_op_in_0 : Clean .t_binary_op :=
  ⟨@F.binary_op_in_0, (@total_binary_op_in_0).2⟩
def binary_op_instanceof_0 : Clean .t_binary_op :=
  ⟨@F.binary_op_instanceof_0, (@total_binary_op_instanceof_0).2⟩
def binary_op_strict_disequal_0 : Clean .t_binary_op :=
  ⟨@F.binary_op_strict_disequal_0, (@total_binary_op_strict_disequal_0).2⟩
def binary_op_strict_equal_0 : Clean .t_binary_op :=
  ⟨@F.binary_op_strict_equal_0, (@total_binary_op_strict_equal_0).2⟩
def builtin_can_put_default_0 : Clean .t_builtin_can_put :=
  ⟨@F.builtin_can_put_default_0, (@total_builtin_can_put_default_0).2⟩
def builtin_default_value_default_0 : Clean .t_builtin_default_value :=
  ⟨@F.builtin_default_value_default_0, (@total_builtin_default_value_default_0).2⟩
def builtin_define_own_prop_args_obj_0 : Clean .t_builtin_define_own_prop :=
  ⟨@F.builtin_define_own_prop_args_obj_0, (@total_builtin_define_own_prop_args_obj_0).2⟩
def builtin_define_own_prop_array_0 : Clean .t_builtin_define_own_prop :=
  ⟨@F.builtin_define_own_prop_array_0, (@total_builtin_define_own_prop_array_0).2⟩
def builtin_define_own_prop_default_0 : Clean .t_builtin_define_own_prop :=
  ⟨@F.builtin_define_own_prop_default_0, (@total_builtin_define_own_prop_default_0).2⟩
def builtin_delete_args_obj_0 : Clean .t_builtin_delete :=
  ⟨@F.builtin_delete_args_obj_0, (@total_builtin_delete_args_obj_0).2⟩
def builtin_delete_default_0 : Clean .t_builtin_delete :=
  ⟨@F.builtin_delete_default_0, (@total_builtin_delete_default_0).2⟩
def builtin_get_args_obj_0 : Clean .t_builtin_get :=
  ⟨@F.builtin_get_args_obj_0, (@total_builtin_get_args_obj_0).2⟩
def builtin_get_default_0 : Clean .t_builtin_get :=
  ⟨@F.builtin_get_default_0, (@total_builtin_get_default_0).2⟩
def builtin_get_function_0 : Clean .t_builtin_get :=
  ⟨@F.builtin_get_function_0, (@total_builtin_get_function_0).2⟩
def builtin_get_own_prop_args_obj_0 : Clean .t_builtin_get_own_prop :=
  ⟨@F.builtin_get_own_prop_args_obj_0, (@total_builtin_get_own_prop_args_obj_0).2⟩
def builtin_get_own_prop_default_0 : Clean .t_builtin_get_own_prop :=
  ⟨@F.builtin_get_own_prop_default_0, (@total_builtin_get_own_prop_default_0).2⟩
def builtin_get_own_prop_string_0 : Clean .t_builtin_get_own_prop :=
  ⟨@F.builtin_get_own_prop_string_0, (@total_builtin_get_own_prop_string_0).2⟩
def builtin_get_prop_default_0 : Clean .t_builtin_get_prop :=
  ⟨@F.builtin_get_prop_default_0, (@total_builtin_get_prop_default_0).2⟩
def builtin_has_instance_after_bind_0 : Clean .t_builtin_has_instance :=
  ⟨@F.builtin_has_instance_after_bind_0, (@total_builtin_has_instance_after_bind_0).2⟩
def builtin_has_instance_function_0 : Clean .t_builtin_has_instance :=
  ⟨@F.builtin_has_instance_function_0, (@total_builtin_has_instance_function_0).2⟩
def builtin_has_prop_default_0 : Clean .t_builtin_has_prop :=
  ⟨@F.builtin_has_prop_default_0, (@total_builtin_has_prop_default_0).2⟩
def builtin_put_default_0 : Clean .t_builtin_put :=
  ⟨@F.builtin_put_default_0, (@total_builtin_put_default_0).2⟩
def call_after_bind_0 : Clean .t_call :=
  ⟨@F.call_after_bind_0, (@total_call_after_bind_0).2⟩
def call_default_0 : Clean .t_call :=
  ⟨@F.call_default_0, (@total_call_default_0).2⟩
def call_prealloc_1 (x0 : Clean .t_prealloc) : Clean .t_call :=
  ⟨@F.call_prealloc_1 x0.val, (@total_call_prealloc_1 x0.val x0.property).2⟩
def codetype_eval_0 : Clean .t_codetype :=
  ⟨@F.codetype_eval_0, (@total_codetype_eval_0).2⟩
def codetype_func_0 : Clean .t_codetype :=
  ⟨@F.codetype_func_0, (@total_codetype_func_0).2⟩
def codetype_global_0 : Clean .t_codetype :=
  ⟨@F.codetype_global_0, (@total_codetype_global_0).2⟩
def construct_after_bind_0 : Clean .t_construct :=
  ⟨@F.construct_after_bind_0, (@total_construct_after_bind_0).2⟩
def construct_default_0 : Clean .t_construct :=
  ⟨@F.construct_default_0, (@total_construct_default_0).2⟩
def construct_prealloc_1 (x0 : Clean .t_prealloc) : Clean .t_construct :=
  ⟨@F.construct_prealloc_1 x0.val, (@total_construct_prealloc_1 x0.val x0.property).2⟩
def element_func_decl_3 (x0 : Clean .t_string) (x1 : Clean (.seq .t_string)) (x2 : Clean .t_funcbody) : Clean .t_element :=
  ⟨@F.element_func_decl_3 x0.val x1.val x2.val, (@total_element_func_decl_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def element_stat_1 (x0 : Clean .t_stat) : Clean .t_element :=
  ⟨@F.element_stat_1 x0.val, (@total_element_stat_1 x0.val x0.property).2⟩
def env_record_decl_1 (x0 : Clean .t_decl_env_record) : Clean .t_env_record :=
  ⟨@F.env_record_decl_1 x0.val, (@total_env_record_decl_1 x0.val x0.property).2⟩
def env_record_object_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_bool) : Clean .t_env_record :=
  ⟨@F.env_record_object_2 x0.val x1.val, (@total_env_record_object_2 x0.val x1.val x0.property x1.property).2⟩
def expr_access_2 (x0 : Clean .t_expr) (x1 : Clean .t_expr) : Clean .t_expr :=
  ⟨@F.expr_access_2 x0.val x1.val, (@total_expr_access_2 x0.val x1.val x0.property x1.property).2⟩
def expr_access_1_2 (x0 : Clean (.reply .t_value)) (x1 : Clean .t_expr) : Clean .t_ext_expr :=
  ⟨@F.expr_access_1_2 x0.val x1.val, (@total_expr_access_1_2 x0.val x1.val x0.property x1.property).2⟩
def expr_access_2_2 (x0 : Clean .t_value) (x1 : Clean (.reply .t_value)) : Clean .t_ext_expr :=
  ⟨@F.expr_access_2_2 x0.val x1.val, (@total_expr_access_2_2 x0.val x1.val x0.property x1.property).2⟩
def expr_access_3_3 (x0 : Clean .t_value) (x1 : Clean .t_out) (x2 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.expr_access_3_3 x0.val x1.val x2.val, (@total_expr_access_3_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_access_4_2 (x0 : Clean .t_value) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_access_4_2 x0.val x1.val, (@total_expr_access_4_2 x0.val x1.val x0.property x1.property).2⟩
def expr_array_1 (x0 : Clean (.seq (.opt .t_expr))) : Clean .t_expr :=
  ⟨@F.expr_array_1 x0.val, (@total_expr_array_1 x0.val x0.property).2⟩
def expr_array_0_2 (x0 : Clean .t_out) (x1 : Clean (.seq (.opt .t_expr))) : Clean .t_ext_expr :=
  ⟨@F.expr_array_0_2 x0.val x1.val, (@total_expr_array_0_2 x0.val x1.val x0.property x1.property).2⟩
def expr_array_1_2 (x0 : Clean .t_object_loc) (x1 : Clean (.seq (.opt .t_expr))) : Clean .t_ext_expr :=
  ⟨@F.expr_array_1_2 x0.val x1.val, (@total_expr_array_1_2 x0.val x1.val x0.property x1.property).2⟩
def expr_array_2_3 (x0 : Clean .t_object_loc) (x1 : Clean (.seq (.opt .t_expr))) (x2 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.expr_array_2_3 x0.val x1.val x2.val, (@total_expr_array_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_array_3_3 (x0 : Clean .t_object_loc) (x1 : Clean (.seq (.opt .t_expr))) (x2 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.expr_array_3_3 x0.val x1.val x2.val, (@total_expr_array_3_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_array_3_1_4 (x0 : Clean .t_object_loc) (x1 : Clean (.reply .t_value)) (x2 : Clean (.seq (.opt .t_expr))) (x3 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.expr_array_3_1_4 x0.val x1.val x2.val x3.val, (@total_expr_array_3_1_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def expr_array_3_2_5 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) (x2 : Clean .t_out) (x3 : Clean (.seq (.opt .t_expr))) (x4 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.expr_array_3_2_5 x0.val x1.val x2.val x3.val x4.val, (@total_expr_array_3_2_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def expr_array_3_3_5 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) (x2 : Clean (.reply .t_int)) (x3 : Clean (.seq (.opt .t_expr))) (x4 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.expr_array_3_3_5 x0.val x1.val x2.val x3.val x4.val, (@total_expr_array_3_3_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def expr_array_3_4_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) (x2 : Clean .t_out) (x3 : Clean (.seq (.opt .t_expr))) : Clean .t_ext_expr :=
  ⟨@F.expr_array_3_4_4 x0.val x1.val x2.val x3.val, (@total_expr_array_3_4_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def expr_array_3_5_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) (x2 : Clean (.seq (.opt .t_expr))) : Clean .t_ext_expr :=
  ⟨@F.expr_array_3_5_3 x0.val x1.val x2.val, (@total_expr_array_3_5_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_array_add_length_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_array_add_length_3 x0.val x1.val x2.val, (@total_expr_array_add_length_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_array_add_length_0_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.expr_array_add_length_0_2 x0.val x1.val, (@total_expr_array_add_length_0_2 x0.val x1.val x0.property x1.property).2⟩
def expr_array_add_length_1_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_array_add_length_1_3 x0.val x1.val x2.val, (@total_expr_array_add_length_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_array_add_length_2_3 (x0 : Clean .t_object_loc) (x1 : Clean (.reply .t_int)) (x2 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.expr_array_add_length_2_3 x0.val x1.val x2.val, (@total_expr_array_add_length_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_array_add_length_3_2 (x0 : Clean .t_object_loc) (x1 : Clean (.reply .t_int)) : Clean .t_ext_expr :=
  ⟨@F.expr_array_add_length_3_2 x0.val x1.val, (@total_expr_array_add_length_3_2 x0.val x1.val x0.property x1.property).2⟩
def expr_array_add_length_4_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_array_add_length_4_2 x0.val x1.val, (@total_expr_array_add_length_4_2 x0.val x1.val x0.property x1.property).2⟩
def expr_assign_3 (x0 : Clean .t_expr) (x1 : Clean (.opt .t_binary_op)) (x2 : Clean .t_expr) : Clean .t_expr :=
  ⟨@F.expr_assign_3 x0.val x1.val x2.val, (@total_expr_assign_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_assign_1_3 (x0 : Clean .t_out) (x1 : Clean (.opt .t_binary_op)) (x2 : Clean .t_expr) : Clean .t_ext_expr :=
  ⟨@F.expr_assign_1_3 x0.val x1.val x2.val, (@total_expr_assign_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_assign_2_4 (x0 : Clean .t_res) (x1 : Clean (.reply .t_value)) (x2 : Clean .t_binary_op) (x3 : Clean .t_expr) : Clean .t_ext_expr :=
  ⟨@F.expr_assign_2_4 x0.val x1.val x2.val x3.val, (@total_expr_assign_2_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def expr_assign_3_4 (x0 : Clean .t_res) (x1 : Clean .t_value) (x2 : Clean .t_binary_op) (x3 : Clean (.reply .t_value)) : Clean .t_ext_expr :=
  ⟨@F.expr_assign_3_4 x0.val x1.val x2.val x3.val, (@total_expr_assign_3_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def expr_assign_3'_2 (x0 : Clean .t_res) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_assign_3'_2 x0.val x1.val, (@total_expr_assign_3'_2 x0.val x1.val x0.property x1.property).2⟩
def expr_assign_4_2 (x0 : Clean .t_res) (x1 : Clean (.reply .t_value)) : Clean .t_ext_expr :=
  ⟨@F.expr_assign_4_2 x0.val x1.val, (@total_expr_assign_4_2 x0.val x1.val x0.property x1.property).2⟩
def expr_assign_5_2 (x0 : Clean .t_value) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_assign_5_2 x0.val x1.val, (@total_expr_assign_5_2 x0.val x1.val x0.property x1.property).2⟩
def expr_binary_op_3 (x0 : Clean .t_expr) (x1 : Clean .t_binary_op) (x2 : Clean .t_expr) : Clean .t_expr :=
  ⟨@F.expr_binary_op_3 x0.val x1.val x2.val, (@total_expr_binary_op_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_binary_op_1_3 (x0 : Clean .t_binary_op) (x1 : Clean (.reply .t_value)) (x2 : Clean .t_expr) : Clean .t_ext_expr :=
  ⟨@F.expr_binary_op_1_3 x0.val x1.val x2.val, (@total_expr_binary_op_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_binary_op_2_3 (x0 : Clean .t_binary_op) (x1 : Clean .t_value) (x2 : Clean (.reply .t_value)) : Clean .t_ext_expr :=
  ⟨@F.expr_binary_op_2_3 x0.val x1.val x2.val, (@total_expr_binary_op_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_binary_op_3_3 (x0 : Clean .t_binary_op) (x1 : Clean .t_value) (x2 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.expr_binary_op_3_3 x0.val x1.val x2.val, (@total_expr_binary_op_3_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_binary_op_add_1_1 (x0 : Clean (.reply (.pair .t_value .t_value))) : Clean .t_ext_expr :=
  ⟨@F.expr_binary_op_add_1_1 x0.val, (@total_expr_binary_op_add_1_1 x0.val x0.property).2⟩
def expr_binary_op_add_string_1_1 (x0 : Clean (.reply (.pair .t_value .t_value))) : Clean .t_ext_expr :=
  ⟨@F.expr_binary_op_add_string_1_1 x0.val, (@total_expr_binary_op_add_string_1_1 x0.val x0.property).2⟩
def expr_binary_op_disequal_1_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_binary_op_disequal_1_1 x0.val, (@total_expr_binary_op_disequal_1_1 x0.val x0.property).2⟩
def expr_binary_op_in_1_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_binary_op_in_1_2 x0.val x1.val, (@total_expr_binary_op_in_1_2 x0.val x1.val x0.property x1.property).2⟩
def expr_bitwise_op_1_3 (x0 : Clean .t_bits) (x1 : Clean (.reply .t_int)) (x2 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.expr_bitwise_op_1_3 x0.val x1.val x2.val, (@total_expr_bitwise_op_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_bitwise_op_2_3 (x0 : Clean .t_bits) (x1 : Clean .t_int) (x2 : Clean (.reply .t_int)) : Clean .t_ext_expr :=
  ⟨@F.expr_bitwise_op_2_3 x0.val x1.val x2.val, (@total_expr_bitwise_op_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_call_2 (x0 : Clean .t_expr) (x1 : Clean (.seq .t_expr)) : Clean .t_expr :=
  ⟨@F.expr_call_2 x0.val x1.val, (@total_expr_call_2 x0.val x1.val x0.property x1.property).2⟩
def expr_call_1_3 (x0 : Clean .t_out) (x1 : Clean .t_bool) (x2 : Clean (.seq .t_expr)) : Clean .t_ext_expr :=
  ⟨@F.expr_call_1_3 x0.val x1.val x2.val, (@total_expr_call_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_call_2_4 (x0 : Clean .t_res) (x1 : Clean .t_bool) (x2 : Clean (.seq .t_expr)) (x3 : Clean (.reply .t_value)) : Clean .t_ext_expr :=
  ⟨@F.expr_call_2_4 x0.val x1.val x2.val x3.val, (@total_expr_call_2_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def expr_call_3_4 (x0 : Clean .t_res) (x1 : Clean .t_value) (x2 : Clean .t_bool) (x3 : Clean (.reply (.seq .t_value))) : Clean .t_ext_expr :=
  ⟨@F.expr_call_3_4 x0.val x1.val x2.val x3.val, (@total_expr_call_3_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def expr_call_4_4 (x0 : Clean .t_res) (x1 : Clean .t_object_loc) (x2 : Clean .t_bool) (x3 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.expr_call_4_4 x0.val x1.val x2.val x3.val, (@total_expr_call_4_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def expr_call_5_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_bool) (x2 : Clean (.seq .t_value)) (x3 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_call_5_4 x0.val x1.val x2.val x3.val, (@total_expr_call_5_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def expr_conditional_3 (x0 : Clean .t_expr) (x1 : Clean .t_expr) (x2 : Clean .t_expr) : Clean .t_expr :=
  ⟨@F.expr_conditional_3 x0.val x1.val x2.val, (@total_expr_conditional_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_conditional_1_3 (x0 : Clean (.reply .t_value)) (x1 : Clean .t_expr) (x2 : Clean .t_expr) : Clean .t_ext_expr :=
  ⟨@F.expr_conditional_1_3 x0.val x1.val x2.val, (@total_expr_conditional_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_conditional_2_1 (x0 : Clean (.reply .t_value)) : Clean .t_ext_expr :=
  ⟨@F.expr_conditional_2_1 x0.val, (@total_expr_conditional_2_1 x0.val x0.property).2⟩
def expr_delete_1_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_delete_1_1 x0.val, (@total_expr_delete_1_1 x0.val x0.property).2⟩
def expr_delete_2_1 (x0 : Clean .t_ref) : Clean .t_ext_expr :=
  ⟨@F.expr_delete_2_1 x0.val, (@total_expr_delete_2_1 x0.val x0.property).2⟩
def expr_delete_3_2 (x0 : Clean .t_ref) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_delete_3_2 x0.val x1.val, (@total_expr_delete_3_2 x0.val x1.val x0.property x1.property).2⟩
def expr_delete_4_2 (x0 : Clean .t_ref) (x1 : Clean .t_env_loc) : Clean .t_ext_expr :=
  ⟨@F.expr_delete_4_2 x0.val x1.val, (@total_expr_delete_4_2 x0.val x1.val x0.property x1.property).2⟩
def expr_function_3 (x0 : Clean (.opt .t_string)) (x1 : Clean (.seq .t_string)) (x2 : Clean .t_funcbody) : Clean .t_expr :=
  ⟨@F.expr_function_3 x0.val x1.val x2.val, (@total_expr_function_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_function_1_6 (x0 : Clean .t_string) (x1 : Clean (.seq .t_string)) (x2 : Clean .t_funcbody) (x3 : Clean .t_env_loc) (x4 : Clean (.seq .t_env_loc)) (x5 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_function_1_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_expr_function_1_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def expr_function_2_3 (x0 : Clean .t_string) (x1 : Clean .t_env_loc) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_function_2_3 x0.val x1.val x2.val, (@total_expr_function_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_function_3_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_function_3_2 x0.val x1.val, (@total_expr_function_3_2 x0.val x1.val x0.property x1.property).2⟩
def expr_identifier_1 (x0 : Clean .t_string) : Clean .t_expr :=
  ⟨@F.expr_identifier_1 x0.val, (@total_expr_identifier_1 x0.val x0.property).2⟩
def expr_identifier_1_1 (x0 : Clean (.reply .t_ref)) : Clean .t_ext_expr :=
  ⟨@F.expr_identifier_1_1 x0.val, (@total_expr_identifier_1_1 x0.val x0.property).2⟩
def expr_inequality_op_1_4 (x0 : Clean .t_bool) (x1 : Clean .t_bool) (x2 : Clean .t_value) (x3 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.expr_inequality_op_1_4 x0.val x1.val x2.val x3.val, (@total_expr_inequality_op_1_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def expr_inequality_op_2_3 (x0 : Clean .t_bool) (x1 : Clean .t_bool) (x2 : Clean (.reply (.pair .t_value .t_value))) : Clean .t_ext_expr :=
  ⟨@F.expr_inequality_op_2_3 x0.val x1.val x2.val, (@total_expr_inequality_op_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_lazy_op_1_3 (x0 : Clean .t_bool) (x1 : Clean (.reply .t_value)) (x2 : Clean .t_expr) : Clean .t_ext_expr :=
  ⟨@F.expr_lazy_op_1_3 x0.val x1.val x2.val, (@total_expr_lazy_op_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_lazy_op_2_4 (x0 : Clean .t_bool) (x1 : Clean .t_value) (x2 : Clean .t_out) (x3 : Clean .t_expr) : Clean .t_ext_expr :=
  ⟨@F.expr_lazy_op_2_4 x0.val x1.val x2.val x3.val, (@total_expr_lazy_op_2_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def expr_lazy_op_2_1_1 (x0 : Clean (.reply .t_value)) : Clean .t_ext_expr :=
  ⟨@F.expr_lazy_op_2_1_1 x0.val, (@total_expr_lazy_op_2_1_1 x0.val x0.property).2⟩
def expr_literal_1 (x0 : Clean .t_literal) : Clean .t_expr :=
  ⟨@F.expr_literal_1 x0.val, (@total_expr_literal_1 x0.val x0.property).2⟩
def expr_member_2 (x0 : Clean .t_expr) (x1 : Clean .t_string) : Clean .t_expr :=
  ⟨@F.expr_member_2 x0.val x1.val, (@total_expr_member_2 x0.val x1.val x0.property x1.property).2⟩
def expr_new_2 (x0 : Clean .t_expr) (x1 : Clean (.seq .t_expr)) : Clean .t_expr :=
  ⟨@F.expr_new_2 x0.val x1.val, (@total_expr_new_2 x0.val x1.val x0.property x1.property).2⟩
def expr_new_1_2 (x0 : Clean (.reply .t_value)) (x1 : Clean (.seq .t_expr)) : Clean .t_ext_expr :=
  ⟨@F.expr_new_1_2 x0.val x1.val, (@total_expr_new_1_2 x0.val x1.val x0.property x1.property).2⟩
def expr_new_2_2 (x0 : Clean .t_value) (x1 : Clean (.reply (.seq .t_value))) : Clean .t_ext_expr :=
  ⟨@F.expr_new_2_2 x0.val x1.val, (@total_expr_new_2_2 x0.val x1.val x0.property x1.property).2⟩
def expr_object_1 (x0 : Clean (.seq (.pair .t_propname .t_propbody))) : Clean .t_expr :=
  ⟨@F.expr_object_1 x0.val, (@total_expr_object_1 x0.val x0.property).2⟩
def expr_object_0_2 (x0 : Clean .t_out) (x1 : Clean (.seq (.pair .t_propname .t_propbody))) : Clean .t_ext_expr :=
  ⟨@F.expr_object_0_2 x0.val x1.val, (@total_expr_object_0_2 x0.val x1.val x0.property x1.property).2⟩
def expr_object_1_2 (x0 : Clean .t_object_loc) (x1 : Clean (.seq (.pair .t_propname .t_propbody))) : Clean .t_ext_expr :=
  ⟨@F.expr_object_1_2 x0.val x1.val, (@total_expr_object_1_2 x0.val x1.val x0.property x1.property).2⟩
def expr_object_2_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_propbody) (x3 : Clean (.seq (.pair .t_propname .t_propbody))) : Clean .t_ext_expr :=
  ⟨@F.expr_object_2_4 x0.val x1.val x2.val x3.val, (@total_expr_object_2_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def expr_object_3_get_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_out) (x3 : Clean (.seq (.pair .t_propname .t_propbody))) : Clean .t_ext_expr :=
  ⟨@F.expr_object_3_get_4 x0.val x1.val x2.val x3.val, (@total_expr_object_3_get_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def expr_object_3_set_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_out) (x3 : Clean (.seq (.pair .t_propname .t_propbody))) : Clean .t_ext_expr :=
  ⟨@F.expr_object_3_set_4 x0.val x1.val x2.val x3.val, (@total_expr_object_3_set_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def expr_object_3_val_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean (.reply .t_value)) (x3 : Clean (.seq (.pair .t_propname .t_propbody))) : Clean .t_ext_expr :=
  ⟨@F.expr_object_3_val_4 x0.val x1.val x2.val x3.val, (@total_expr_object_3_val_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def expr_object_4_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_descriptor) (x3 : Clean (.seq (.pair .t_propname .t_propbody))) : Clean .t_ext_expr :=
  ⟨@F.expr_object_4_4 x0.val x1.val x2.val x3.val, (@total_expr_object_4_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def expr_object_5_3 (x0 : Clean .t_object_loc) (x1 : Clean (.seq (.pair .t_propname .t_propbody))) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_object_5_3 x0.val x1.val x2.val, (@total_expr_object_5_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_prepost_1_2 (x0 : Clean .t_unary_op) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_prepost_1_2 x0.val x1.val, (@total_expr_prepost_1_2 x0.val x1.val x0.property x1.property).2⟩
def expr_prepost_2_3 (x0 : Clean .t_unary_op) (x1 : Clean .t_res) (x2 : Clean (.reply .t_value)) : Clean .t_ext_expr :=
  ⟨@F.expr_prepost_2_3 x0.val x1.val x2.val, (@total_expr_prepost_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_prepost_3_3 (x0 : Clean .t_unary_op) (x1 : Clean .t_res) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_prepost_3_3 x0.val x1.val x2.val, (@total_expr_prepost_3_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_prepost_4_2 (x0 : Clean .t_value) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_prepost_4_2 x0.val x1.val, (@total_expr_prepost_4_2 x0.val x1.val x0.property x1.property).2⟩
def expr_puremath_op_1_2 (x0 : Clean .t_math) (x1 : Clean (.reply (.pair .t_value .t_value))) : Clean .t_ext_expr :=
  ⟨@F.expr_puremath_op_1_2 x0.val x1.val, (@total_expr_puremath_op_1_2 x0.val x1.val x0.property x1.property).2⟩
def expr_shift_op_1_3 (x0 : Clean .t_bits) (x1 : Clean (.reply .t_int)) (x2 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.expr_shift_op_1_3 x0.val x1.val x2.val, (@total_expr_shift_op_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_shift_op_2_3 (x0 : Clean .t_bits) (x1 : Clean .t_int) (x2 : Clean (.reply .t_int)) : Clean .t_ext_expr :=
  ⟨@F.expr_shift_op_2_3 x0.val x1.val x2.val, (@total_expr_shift_op_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def expr_this_0 : Clean .t_expr :=
  ⟨@F.expr_this_0, (@total_expr_this_0).2⟩
def expr_typeof_1_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_typeof_1_1 x0.val, (@total_expr_typeof_1_1 x0.val x0.property).2⟩
def expr_typeof_2_1 (x0 : Clean (.reply .t_value)) : Clean .t_ext_expr :=
  ⟨@F.expr_typeof_2_1 x0.val, (@total_expr_typeof_2_1 x0.val x0.property).2⟩
def expr_unary_op_2 (x0 : Clean .t_unary_op) (x1 : Clean .t_expr) : Clean .t_expr :=
  ⟨@F.expr_unary_op_2 x0.val x1.val, (@total_expr_unary_op_2 x0.val x1.val x0.property x1.property).2⟩
def expr_unary_op_1_2 (x0 : Clean .t_unary_op) (x1 : Clean (.reply .t_value)) : Clean .t_ext_expr :=
  ⟨@F.expr_unary_op_1_2 x0.val x1.val, (@total_expr_unary_op_1_2 x0.val x1.val x0.property x1.property).2⟩
def expr_unary_op_2_2 (x0 : Clean .t_unary_op) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.expr_unary_op_2_2 x0.val x1.val, (@total_expr_unary_op_2_2 x0.val x1.val x0.property x1.property).2⟩
def expr_unary_op_bitwise_not_1_1 (x0 : Clean (.reply .t_int)) : Clean .t_ext_expr :=
  ⟨@F.expr_unary_op_bitwise_not_1_1 x0.val, (@total_expr_unary_op_bitwise_not_1_1 x0.val x0.property).2⟩
def expr_unary_op_neg_1_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_unary_op_neg_1_1 x0.val, (@total_expr_unary_op_neg_1_1 x0.val x0.property).2⟩
def expr_unary_op_not_1_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.expr_unary_op_not_1_1 x0.val, (@total_expr_unary_op_not_1_1 x0.val x0.property).2⟩
def full_descriptor_some_1 (x0 : Clean .t_attributes) : Clean .t_full_descriptor :=
  ⟨@F.full_descriptor_some_1 x0.val, (@total_full_descriptor_some_1 x0.val x0.property).2⟩
def full_descriptor_undef_0 : Clean .t_full_descriptor :=
  ⟨@F.full_descriptor_undef_0, (@total_full_descriptor_undef_0).2⟩
def funcbody_intro_2 (x0 : Clean .t_prog) (x1 : Clean .t_string) : Clean .t_funcbody :=
  ⟨@F.funcbody_intro_2 x0.val x1.val, (@total_funcbody_intro_2 x0.val x1.val x0.property x1.property).2⟩
def javascript_1_2 (x0 : Clean .t_out) (x1 : Clean .t_prog) : Clean .t_ext_prog :=
  ⟨@F.javascript_1_2 x0.val x1.val, (@total_javascript_1_2 x0.val x1.val x0.property x1.property).2⟩
def label_string_1 (x0 : Clean .t_string) : Clean .t_label :=
  ⟨@F.label_string_1 x0.val, (@total_label_string_1 x0.val x0.property).2⟩
def literal_string_1 (x0 : Clean .t_string) : Clean .t_literal :=
  ⟨@F.literal_string_1 x0.val, (@total_literal_string_1 x0.val x0.property).2⟩
def mutability_deletable_0 : Clean .t_mutability :=
  ⟨@F.mutability_deletable_0, (@total_mutability_deletable_0).2⟩
def mutability_immutable_0 : Clean .t_mutability :=
  ⟨@F.mutability_immutable_0, (@total_mutability_immutable_0).2⟩
def mutability_uninitialized_immutable_0 : Clean .t_mutability :=
  ⟨@F.mutability_uninitialized_immutable_0, (@total_mutability_uninitialized_immutable_0).2⟩
def native_error_range_0 : Clean .t_native_error :=
  ⟨@F.native_error_range_0, (@total_native_error_range_0).2⟩
def native_error_ref_0 : Clean .t_native_error :=
  ⟨@F.native_error_ref_0, (@total_native_error_ref_0).2⟩
def native_error_syntax_0 : Clean .t_native_error :=
  ⟨@F.native_error_syntax_0, (@total_native_error_syntax_0).2⟩
def native_error_type_0 : Clean .t_native_error :=
  ⟨@F.native_error_type_0, (@total_native_error_type_0).2⟩
def out_ter_2 (x0 : Clean .t_state) (x1 : Clean .t_res) : Clean .t_out :=
  ⟨@F.out_ter_2 x0.val x1.val, (@total_out_ter_2 x0.val x1.val x0.property x1.property).2⟩
def prealloc_array_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_array_0, (@total_prealloc_array_0).2⟩
def prealloc_array_is_array_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_array_is_array_0, (@total_prealloc_array_is_array_0).2⟩
def prealloc_array_proto_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_array_proto_0, (@total_prealloc_array_proto_0).2⟩
def prealloc_array_proto_join_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_array_proto_join_0, (@total_prealloc_array_proto_join_0).2⟩
def prealloc_array_proto_pop_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_array_proto_pop_0, (@total_prealloc_array_proto_pop_0).2⟩
def prealloc_array_proto_push_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_array_proto_push_0, (@total_prealloc_array_proto_push_0).2⟩
def prealloc_array_proto_to_string_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_array_proto_to_string_0, (@total_prealloc_array_proto_to_string_0).2⟩
def prealloc_bool_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_bool_0, (@total_prealloc_bool_0).2⟩
def prealloc_bool_proto_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_bool_proto_0, (@total_prealloc_bool_proto_0).2⟩
def prealloc_bool_proto_to_string_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_bool_proto_to_string_0, (@total_prealloc_bool_proto_to_string_0).2⟩
def prealloc_bool_proto_value_of_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_bool_proto_value_of_0, (@total_prealloc_bool_proto_value_of_0).2⟩
def prealloc_error_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_error_0, (@total_prealloc_error_0).2⟩
def prealloc_error_proto_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_error_proto_0, (@total_prealloc_error_proto_0).2⟩
def prealloc_error_proto_to_string_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_error_proto_to_string_0, (@total_prealloc_error_proto_to_string_0).2⟩
def prealloc_function_proto_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_function_proto_0, (@total_prealloc_function_proto_0).2⟩
def prealloc_function_proto_apply_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_function_proto_apply_0, (@total_prealloc_function_proto_apply_0).2⟩
def prealloc_function_proto_bind_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_function_proto_bind_0, (@total_prealloc_function_proto_bind_0).2⟩
def prealloc_function_proto_call_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_function_proto_call_0, (@total_prealloc_function_proto_call_0).2⟩
def prealloc_function_proto_to_string_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_function_proto_to_string_0, (@total_prealloc_function_proto_to_string_0).2⟩
def prealloc_global_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_global_0, (@total_prealloc_global_0).2⟩
def prealloc_global_eval_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_global_eval_0, (@total_prealloc_global_eval_0).2⟩
def prealloc_global_is_finite_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_global_is_finite_0, (@total_prealloc_global_is_finite_0).2⟩
def prealloc_global_is_nan_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_global_is_nan_0, (@total_prealloc_global_is_nan_0).2⟩
def prealloc_native_error_1 (x0 : Clean .t_native_error) (key : String) (e : x0.val.val = atom key) (native : key ∈ ["native_error_eval","native_error_ref","native_error_range","native_error_syntax","native_error_type","native_error_uri"]) : Clean .t_prealloc :=
  ⟨@F.prealloc_native_error_1 x0.val, (@total_prealloc_native_error_1 x0.val x0.property key e native).2⟩
def prealloc_native_error_proto_1 (x0 : Clean .t_native_error) (key : String) (e : x0.val.val = atom key) (native : key ∈ ["native_error_eval","native_error_ref","native_error_range","native_error_syntax","native_error_type","native_error_uri"]) : Clean .t_prealloc :=
  ⟨@F.prealloc_native_error_proto_1 x0.val, (@total_prealloc_native_error_proto_1 x0.val x0.property key e native).2⟩
def prealloc_number_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_number_0, (@total_prealloc_number_0).2⟩
def prealloc_number_proto_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_number_proto_0, (@total_prealloc_number_proto_0).2⟩
def prealloc_number_proto_value_of_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_number_proto_value_of_0, (@total_prealloc_number_proto_value_of_0).2⟩
def prealloc_object_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_object_0, (@total_prealloc_object_0).2⟩
def prealloc_object_create_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_object_create_0, (@total_prealloc_object_create_0).2⟩
def prealloc_object_define_prop_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_object_define_prop_0, (@total_prealloc_object_define_prop_0).2⟩
def prealloc_object_define_props_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_object_define_props_0, (@total_prealloc_object_define_props_0).2⟩
def prealloc_object_freeze_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_object_freeze_0, (@total_prealloc_object_freeze_0).2⟩
def prealloc_object_get_own_prop_descriptor_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_object_get_own_prop_descriptor_0, (@total_prealloc_object_get_own_prop_descriptor_0).2⟩
def prealloc_object_get_proto_of_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_object_get_proto_of_0, (@total_prealloc_object_get_proto_of_0).2⟩
def prealloc_object_is_extensible_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_object_is_extensible_0, (@total_prealloc_object_is_extensible_0).2⟩
def prealloc_object_is_frozen_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_object_is_frozen_0, (@total_prealloc_object_is_frozen_0).2⟩
def prealloc_object_is_sealed_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_object_is_sealed_0, (@total_prealloc_object_is_sealed_0).2⟩
def prealloc_object_prevent_extensions_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_object_prevent_extensions_0, (@total_prealloc_object_prevent_extensions_0).2⟩
def prealloc_object_proto_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_object_proto_0, (@total_prealloc_object_proto_0).2⟩
def prealloc_object_proto_has_own_prop_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_object_proto_has_own_prop_0, (@total_prealloc_object_proto_has_own_prop_0).2⟩
def prealloc_object_proto_is_prototype_of_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_object_proto_is_prototype_of_0, (@total_prealloc_object_proto_is_prototype_of_0).2⟩
def prealloc_object_proto_prop_is_enumerable_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_object_proto_prop_is_enumerable_0, (@total_prealloc_object_proto_prop_is_enumerable_0).2⟩
def prealloc_object_proto_to_string_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_object_proto_to_string_0, (@total_prealloc_object_proto_to_string_0).2⟩
def prealloc_object_proto_value_of_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_object_proto_value_of_0, (@total_prealloc_object_proto_value_of_0).2⟩
def prealloc_object_seal_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_object_seal_0, (@total_prealloc_object_seal_0).2⟩
def prealloc_string_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_string_0, (@total_prealloc_string_0).2⟩
def prealloc_string_proto_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_string_proto_0, (@total_prealloc_string_proto_0).2⟩
def prealloc_string_proto_to_string_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_string_proto_to_string_0, (@total_prealloc_string_proto_to_string_0).2⟩
def prealloc_string_proto_value_of_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_string_proto_value_of_0, (@total_prealloc_string_proto_value_of_0).2⟩
def prealloc_throw_type_error_0 : Clean .t_prealloc :=
  ⟨@F.prealloc_throw_type_error_0, (@total_prealloc_throw_type_error_0).2⟩
def preftype_number_0 : Clean .t_preftype :=
  ⟨@F.preftype_number_0, (@total_preftype_number_0).2⟩
def preftype_string_0 : Clean .t_preftype :=
  ⟨@F.preftype_string_0, (@total_preftype_string_0).2⟩
def prim_bool_1 (x0 : Clean .t_bool) : Clean .t_prim :=
  ⟨@F.prim_bool_1 x0.val, (@total_prim_bool_1 x0.val x0.property).2⟩
def prim_null_0 : Clean .t_prim :=
  ⟨@F.prim_null_0, (@total_prim_null_0).2⟩
def prim_number_1 (x0 : Clean .t_number) : Clean .t_prim :=
  ⟨@F.prim_number_1 x0.val, (@total_prim_number_1 x0.val x0.property).2⟩
def prim_string_1 (x0 : Clean .t_string) : Clean .t_prim :=
  ⟨@F.prim_string_1 x0.val, (@total_prim_string_1 x0.val x0.property).2⟩
def prim_undef_0 : Clean .t_prim :=
  ⟨@F.prim_undef_0, (@total_prim_undef_0).2⟩
def prog_1_2 (x0 : Clean .t_out) (x1 : Clean .t_element) : Clean .t_ext_prog :=
  ⟨@F.prog_1_2 x0.val x1.val, (@total_prog_1_2 x0.val x1.val x0.property x1.property).2⟩
def prog_2_2 (x0 : Clean .t_resvalue) (x1 : Clean .t_out) : Clean .t_ext_prog :=
  ⟨@F.prog_2_2 x0.val x1.val, (@total_prog_2_2 x0.val x1.val x0.property x1.property).2⟩
def prog_intro_2 (x0 : Clean .t_bool) (x1 : Clean (.seq .t_element)) : Clean .t_prog :=
  ⟨@F.prog_intro_2 x0.val x1.val, (@total_prog_intro_2 x0.val x1.val x0.property x1.property).2⟩
def propbody_get_1 (x0 : Clean .t_funcbody) : Clean .t_propbody :=
  ⟨@F.propbody_get_1 x0.val, (@total_propbody_get_1 x0.val x0.property).2⟩
def propbody_set_2 (x0 : Clean (.seq .t_string)) (x1 : Clean .t_funcbody) : Clean .t_propbody :=
  ⟨@F.propbody_set_2 x0.val x1.val, (@total_propbody_set_2 x0.val x1.val x0.property x1.property).2⟩
def propbody_val_1 (x0 : Clean .t_expr) : Clean .t_propbody :=
  ⟨@F.propbody_val_1 x0.val, (@total_propbody_val_1 x0.val x0.property).2⟩
def ref_base_type_env_loc_1 (x0 : Clean .t_env_loc) : Clean .t_ref_base_type :=
  ⟨@F.ref_base_type_env_loc_1 x0.val, (@total_ref_base_type_env_loc_1 x0.val x0.property).2⟩
def ref_base_type_value_1 (x0 : Clean .t_value) : Clean .t_ref_base_type :=
  ⟨@F.ref_base_type_value_1 x0.val, (@total_ref_base_type_value_1 x0.val x0.property).2⟩
def restype_break_0 : Clean .t_restype :=
  ⟨@F.restype_break_0, (@total_restype_break_0).2⟩
def restype_continue_0 : Clean .t_restype :=
  ⟨@F.restype_continue_0, (@total_restype_continue_0).2⟩
def restype_normal_0 : Clean .t_restype :=
  ⟨@F.restype_normal_0, (@total_restype_normal_0).2⟩
def restype_throw_0 : Clean .t_restype :=
  ⟨@F.restype_throw_0, (@total_restype_throw_0).2⟩
def resvalue_empty_0 : Clean .t_resvalue :=
  ⟨@F.resvalue_empty_0, (@total_resvalue_empty_0).2⟩
def resvalue_ref_1 (x0 : Clean .t_ref) : Clean .t_resvalue :=
  ⟨@F.resvalue_ref_1 x0.val, (@total_resvalue_ref_1 x0.val x0.property).2⟩
def resvalue_value_1 (x0 : Clean .t_value) : Clean .t_resvalue :=
  ⟨@F.resvalue_value_1 x0.val, (@total_resvalue_value_1 x0.val x0.property).2⟩
def spec_args_obj_define_own_prop_1_6 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_descriptor) (x3 : Clean .t_bool) (x4 : Clean .t_object_loc) (x5 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_args_obj_define_own_prop_1_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_args_obj_define_own_prop_1_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_args_obj_define_own_prop_2_7 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_descriptor) (x3 : Clean .t_bool) (x4 : Clean .t_object_loc) (x5 : Clean .t_full_descriptor) (x6 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_args_obj_define_own_prop_2_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val, (@total_spec_args_obj_define_own_prop_2_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property).2⟩
def spec_args_obj_define_own_prop_3_6 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_descriptor) (x3 : Clean .t_bool) (x4 : Clean .t_object_loc) (x5 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_args_obj_define_own_prop_3_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_args_obj_define_own_prop_3_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_args_obj_define_own_prop_4_5 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_descriptor) (x3 : Clean .t_bool) (x4 : Clean .t_object_loc) : Clean .t_ext_expr :=
  ⟨@F.spec_args_obj_define_own_prop_4_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_args_obj_define_own_prop_4_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_args_obj_define_own_prop_5_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_args_obj_define_own_prop_5_1 x0.val, (@total_spec_args_obj_define_own_prop_5_1 x0.val x0.property).2⟩
def spec_args_obj_define_own_prop_6_0 : Clean .t_ext_expr :=
  ⟨@F.spec_args_obj_define_own_prop_6_0, (@total_spec_args_obj_define_own_prop_6_0).2⟩
def spec_args_obj_delete_1_5 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_bool) (x3 : Clean .t_object_loc) (x4 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_args_obj_delete_1_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_args_obj_delete_1_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_args_obj_delete_2_6 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_bool) (x3 : Clean .t_object_loc) (x4 : Clean .t_full_descriptor) (x5 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_args_obj_delete_2_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_args_obj_delete_2_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_args_obj_delete_3_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_args_obj_delete_3_1 x0.val, (@total_spec_args_obj_delete_3_1 x0.val x0.property).2⟩
def spec_args_obj_delete_4_1 (x0 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_args_obj_delete_4_1 x0.val, (@total_spec_args_obj_delete_4_1 x0.val x0.property).2⟩
def spec_args_obj_get_1_5 (x0 : Clean .t_value) (x1 : Clean .t_object_loc) (x2 : Clean .t_string) (x3 : Clean .t_object_loc) (x4 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_args_obj_get_1_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_args_obj_get_1_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_args_obj_get_own_prop_1_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean (.reply .t_full_descriptor)) : Clean (.request .t_full_descriptor) :=
  ⟨@F.spec_args_obj_get_own_prop_1_3 x0.val x1.val x2.val, (@total_spec_args_obj_get_own_prop_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_args_obj_get_own_prop_2_5 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_object_loc) (x3 : Clean .t_full_descriptor) (x4 : Clean (.reply .t_full_descriptor)) : Clean (.request .t_full_descriptor) :=
  ⟨@F.spec_args_obj_get_own_prop_2_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_args_obj_get_own_prop_2_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_args_obj_get_own_prop_3_2 (x0 : Clean .t_full_descriptor) (x1 : Clean .t_out) : Clean (.request .t_full_descriptor) :=
  ⟨@F.spec_args_obj_get_own_prop_3_2 x0.val x1.val, (@total_spec_args_obj_get_own_prop_3_2 x0.val x1.val x0.property x1.property).2⟩
def spec_args_obj_get_own_prop_4_1 (x0 : Clean .t_full_descriptor) : Clean (.request .t_full_descriptor) :=
  ⟨@F.spec_args_obj_get_own_prop_4_1 x0.val, (@total_spec_args_obj_get_own_prop_4_1 x0.val x0.property).2⟩
def spec_arguments_object_map_5 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) (x2 : Clean (.seq .t_value)) (x3 : Clean (.seq .t_env_loc)) (x4 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_arguments_object_map_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_arguments_object_map_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_arguments_object_map_1_6 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) (x2 : Clean (.seq .t_value)) (x3 : Clean (.seq .t_env_loc)) (x4 : Clean .t_bool) (x5 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_arguments_object_map_1_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_arguments_object_map_1_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_arguments_object_map_2_8 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) (x2 : Clean (.seq .t_value)) (x3 : Clean (.seq .t_env_loc)) (x4 : Clean .t_bool) (x5 : Clean .t_object_loc) (x6 : Clean (.seq .t_string)) (x7 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.spec_arguments_object_map_2_8 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val, (@total_spec_arguments_object_map_2_8 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property x7.property).2⟩
def spec_arguments_object_map_3_9 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) (x2 : Clean (.seq .t_value)) (x3 : Clean (.seq .t_env_loc)) (x4 : Clean .t_bool) (x5 : Clean .t_object_loc) (x6 : Clean (.seq .t_string)) (x7 : Clean .t_int) (x8 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_arguments_object_map_3_9 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val x8.val, (@total_spec_arguments_object_map_3_9 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val x8.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property x7.property x8.property).2⟩
def spec_arguments_object_map_4_9 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) (x2 : Clean (.seq .t_value)) (x3 : Clean (.seq .t_env_loc)) (x4 : Clean .t_bool) (x5 : Clean .t_object_loc) (x6 : Clean (.seq .t_string)) (x7 : Clean .t_int) (x8 : Clean .t_string) : Clean .t_ext_expr :=
  ⟨@F.spec_arguments_object_map_4_9 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val x8.val, (@total_spec_arguments_object_map_4_9 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val x8.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property x7.property x8.property).2⟩
def spec_arguments_object_map_5_10 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) (x2 : Clean (.seq .t_value)) (x3 : Clean (.seq .t_env_loc)) (x4 : Clean .t_bool) (x5 : Clean .t_object_loc) (x6 : Clean (.seq .t_string)) (x7 : Clean .t_int) (x8 : Clean .t_string) (x9 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_arguments_object_map_5_10 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val x8.val x9.val, (@total_spec_arguments_object_map_5_10 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val x8.val x9.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property x7.property x8.property x9.property).2⟩
def spec_arguments_object_map_6_10 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) (x2 : Clean (.seq .t_value)) (x3 : Clean (.seq .t_env_loc)) (x4 : Clean .t_bool) (x5 : Clean .t_object_loc) (x6 : Clean (.seq .t_string)) (x7 : Clean .t_int) (x8 : Clean .t_object_loc) (x9 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_arguments_object_map_6_10 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val x8.val x9.val, (@total_spec_arguments_object_map_6_10 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val x8.val x9.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property x7.property x8.property x9.property).2⟩
def spec_arguments_object_map_7_9 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) (x2 : Clean (.seq .t_value)) (x3 : Clean (.seq .t_env_loc)) (x4 : Clean .t_bool) (x5 : Clean .t_object_loc) (x6 : Clean (.seq .t_string)) (x7 : Clean .t_int) (x8 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_arguments_object_map_7_9 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val x8.val, (@total_spec_arguments_object_map_7_9 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val x8.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property x7.property x8.property).2⟩
def spec_arguments_object_map_8_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_object_loc) (x2 : Clean (.seq .t_string)) : Clean .t_ext_expr :=
  ⟨@F.spec_arguments_object_map_8_3 x0.val x1.val x2.val, (@total_spec_arguments_object_map_8_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_binding_inst_4 (x0 : Clean .t_codetype) (x1 : Clean (.opt .t_object_loc)) (x2 : Clean .t_prog) (x3 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_4 x0.val x1.val x2.val x3.val, (@total_spec_binding_inst_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_binding_inst_1_5 (x0 : Clean .t_codetype) (x1 : Clean (.opt .t_object_loc)) (x2 : Clean .t_prog) (x3 : Clean (.seq .t_value)) (x4 : Clean .t_env_loc) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_1_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_binding_inst_1_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_binding_inst_2_7 (x0 : Clean .t_codetype) (x1 : Clean .t_object_loc) (x2 : Clean .t_prog) (x3 : Clean (.seq .t_string)) (x4 : Clean (.seq .t_value)) (x5 : Clean .t_env_loc) (x6 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_2_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val, (@total_spec_binding_inst_2_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property).2⟩
def spec_binding_inst_3_6 (x0 : Clean .t_codetype) (x1 : Clean (.opt .t_object_loc)) (x2 : Clean .t_prog) (x3 : Clean (.seq .t_string)) (x4 : Clean (.seq .t_value)) (x5 : Clean .t_env_loc) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_3_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_binding_inst_3_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_binding_inst_4_8 (x0 : Clean .t_codetype) (x1 : Clean (.opt .t_object_loc)) (x2 : Clean .t_prog) (x3 : Clean (.seq .t_string)) (x4 : Clean (.seq .t_value)) (x5 : Clean .t_bool) (x6 : Clean .t_env_loc) (x7 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_4_8 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val, (@total_spec_binding_inst_4_8 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property x7.property).2⟩
def spec_binding_inst_5_7 (x0 : Clean .t_codetype) (x1 : Clean (.opt .t_object_loc)) (x2 : Clean .t_prog) (x3 : Clean (.seq .t_string)) (x4 : Clean (.seq .t_value)) (x5 : Clean .t_bool) (x6 : Clean .t_env_loc) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_5_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val, (@total_spec_binding_inst_5_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property).2⟩
def spec_binding_inst_6_8 (x0 : Clean .t_codetype) (x1 : Clean (.opt .t_object_loc)) (x2 : Clean .t_prog) (x3 : Clean (.seq .t_string)) (x4 : Clean (.seq .t_value)) (x5 : Clean .t_bool) (x6 : Clean .t_env_loc) (x7 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_6_8 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val, (@total_spec_binding_inst_6_8 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property x7.property).2⟩
def spec_binding_inst_7_4 (x0 : Clean .t_prog) (x1 : Clean .t_bool) (x2 : Clean .t_env_loc) (x3 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_7_4 x0.val x1.val x2.val x3.val, (@total_spec_binding_inst_7_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_binding_inst_8_3 (x0 : Clean .t_prog) (x1 : Clean .t_bool) (x2 : Clean .t_env_loc) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_8_3 x0.val x1.val x2.val, (@total_spec_binding_inst_8_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_binding_inst_arg_obj_5 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) (x2 : Clean (.seq .t_value)) (x3 : Clean .t_env_loc) (x4 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_arg_obj_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_binding_inst_arg_obj_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_binding_inst_arg_obj_1_3 (x0 : Clean .t_env_loc) (x1 : Clean .t_bool) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_arg_obj_1_3 x0.val x1.val x2.val, (@total_spec_binding_inst_arg_obj_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_binding_inst_arg_obj_2_3 (x0 : Clean .t_env_loc) (x1 : Clean .t_object_loc) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_arg_obj_2_3 x0.val x1.val x2.val, (@total_spec_binding_inst_arg_obj_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_binding_inst_formal_params_4 (x0 : Clean (.seq .t_value)) (x1 : Clean .t_env_loc) (x2 : Clean (.seq .t_string)) (x3 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_formal_params_4 x0.val x1.val x2.val x3.val, (@total_spec_binding_inst_formal_params_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_binding_inst_formal_params_1_7 (x0 : Clean (.seq .t_value)) (x1 : Clean .t_env_loc) (x2 : Clean .t_string) (x3 : Clean (.seq .t_string)) (x4 : Clean .t_bool) (x5 : Clean .t_value) (x6 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_formal_params_1_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val, (@total_spec_binding_inst_formal_params_1_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property).2⟩
def spec_binding_inst_formal_params_2_7 (x0 : Clean (.seq .t_value)) (x1 : Clean .t_env_loc) (x2 : Clean .t_string) (x3 : Clean (.seq .t_string)) (x4 : Clean .t_bool) (x5 : Clean .t_value) (x6 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_formal_params_2_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val, (@total_spec_binding_inst_formal_params_2_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property).2⟩
def spec_binding_inst_formal_params_3_6 (x0 : Clean (.seq .t_value)) (x1 : Clean .t_env_loc) (x2 : Clean .t_string) (x3 : Clean (.seq .t_string)) (x4 : Clean .t_bool) (x5 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_formal_params_3_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_binding_inst_formal_params_3_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_binding_inst_formal_params_4_5 (x0 : Clean (.seq .t_value)) (x1 : Clean .t_env_loc) (x2 : Clean (.seq .t_string)) (x3 : Clean .t_bool) (x4 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_formal_params_4_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_binding_inst_formal_params_4_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_binding_inst_function_decls_4 (x0 : Clean .t_env_loc) (x1 : Clean (.seq .t_funcdecl)) (x2 : Clean .t_bool) (x3 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_function_decls_4 x0.val x1.val x2.val x3.val, (@total_spec_binding_inst_function_decls_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_binding_inst_function_decls_1_6 (x0 : Clean .t_env_loc) (x1 : Clean .t_funcdecl) (x2 : Clean (.seq .t_funcdecl)) (x3 : Clean .t_bool) (x4 : Clean .t_bool) (x5 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_function_decls_1_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_binding_inst_function_decls_1_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_binding_inst_function_decls_2_7 (x0 : Clean .t_env_loc) (x1 : Clean .t_funcdecl) (x2 : Clean (.seq .t_funcdecl)) (x3 : Clean .t_bool) (x4 : Clean .t_object_loc) (x5 : Clean .t_bool) (x6 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_function_decls_2_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val, (@total_spec_binding_inst_function_decls_2_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property).2⟩
def spec_binding_inst_function_decls_3_6 (x0 : Clean .t_funcdecl) (x1 : Clean (.seq .t_funcdecl)) (x2 : Clean .t_bool) (x3 : Clean .t_object_loc) (x4 : Clean .t_bool) (x5 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_function_decls_3_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_binding_inst_function_decls_3_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_binding_inst_function_decls_3a_6 (x0 : Clean .t_funcdecl) (x1 : Clean (.seq .t_funcdecl)) (x2 : Clean .t_bool) (x3 : Clean .t_object_loc) (x4 : Clean .t_bool) (x5 : Clean .t_full_descriptor) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_function_decls_3a_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_binding_inst_function_decls_3a_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_binding_inst_function_decls_4_7 (x0 : Clean .t_env_loc) (x1 : Clean .t_funcdecl) (x2 : Clean (.seq .t_funcdecl)) (x3 : Clean .t_bool) (x4 : Clean .t_object_loc) (x5 : Clean .t_bool) (x6 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_function_decls_4_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val, (@total_spec_binding_inst_function_decls_4_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property).2⟩
def spec_binding_inst_function_decls_5_6 (x0 : Clean .t_env_loc) (x1 : Clean .t_funcdecl) (x2 : Clean (.seq .t_funcdecl)) (x3 : Clean .t_bool) (x4 : Clean .t_object_loc) (x5 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_function_decls_5_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_binding_inst_function_decls_5_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_binding_inst_function_decls_6_5 (x0 : Clean .t_env_loc) (x1 : Clean (.seq .t_funcdecl)) (x2 : Clean .t_bool) (x3 : Clean .t_bool) (x4 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_function_decls_6_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_binding_inst_function_decls_6_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_binding_inst_var_decls_4 (x0 : Clean .t_env_loc) (x1 : Clean (.seq .t_string)) (x2 : Clean .t_bool) (x3 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_var_decls_4 x0.val x1.val x2.val x3.val, (@total_spec_binding_inst_var_decls_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_binding_inst_var_decls_1_6 (x0 : Clean .t_env_loc) (x1 : Clean .t_string) (x2 : Clean (.seq .t_string)) (x3 : Clean .t_bool) (x4 : Clean .t_bool) (x5 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_var_decls_1_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_binding_inst_var_decls_1_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_binding_inst_var_decls_2_5 (x0 : Clean .t_env_loc) (x1 : Clean (.seq .t_string)) (x2 : Clean .t_bool) (x3 : Clean .t_bool) (x4 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_binding_inst_var_decls_2_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_binding_inst_var_decls_2_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_build_error_2 (x0 : Clean .t_value) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_build_error_2 x0.val x1.val, (@total_spec_build_error_2 x0.val x1.val x0.property x1.property).2⟩
def spec_build_error_1_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_build_error_1_2 x0.val x1.val, (@total_spec_build_error_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_build_error_2_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_build_error_2_2 x0.val x1.val, (@total_spec_build_error_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) (x2 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_3 x0.val x1.val x2.val, (@total_spec_call_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_1_4 (x0 : Clean .t_call) (x1 : Clean .t_object_loc) (x2 : Clean .t_value) (x3 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_1_4 x0.val x1.val x2.val x3.val, (@total_spec_call_1_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_call_array_is_array_1_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_is_array_1_1 x0.val, (@total_spec_call_array_is_array_1_1 x0.val x0.property).2⟩
def spec_call_array_is_array_2_3_1 (x0 : Clean .t_string) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_is_array_2_3_1 x0.val, (@total_spec_call_array_is_array_2_3_1 x0.val x0.property).2⟩
def spec_call_array_new_1_1 (x0 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_new_1_1 x0.val, (@total_spec_call_array_new_1_1 x0.val x0.property).2⟩
def spec_call_array_new_2_2 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_new_2_2 x0.val x1.val, (@total_spec_call_array_new_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_array_new_3_3 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_value)) (x2 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_new_3_3 x0.val x1.val x2.val, (@total_spec_call_array_new_3_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_array_new_single_1_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_new_single_1_1 x0.val, (@total_spec_call_array_new_single_1_1 x0.val x0.property).2⟩
def spec_call_array_new_single_2_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_new_single_2_2 x0.val x1.val, (@total_spec_call_array_new_single_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_array_new_single_3_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_number) (x2 : Clean (.reply .t_int)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_new_single_3_3 x0.val x1.val x2.val, (@total_spec_call_array_new_single_3_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_array_new_single_4_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_new_single_4_2 x0.val x1.val, (@total_spec_call_array_new_single_4_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_array_proto_join_2 (x0 : Clean .t_out) (x1 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_join_2 x0.val x1.val, (@total_spec_call_array_proto_join_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_array_proto_join_1_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) (x2 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_join_1_3 x0.val x1.val x2.val, (@total_spec_call_array_proto_join_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_array_proto_join_2_3 (x0 : Clean .t_object_loc) (x1 : Clean (.reply .t_int)) (x2 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_join_2_3 x0.val x1.val x2.val, (@total_spec_call_array_proto_join_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_array_proto_join_3_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_join_3_3 x0.val x1.val x2.val, (@total_spec_call_array_proto_join_3_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_array_proto_join_4_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_join_4_3 x0.val x1.val x2.val, (@total_spec_call_array_proto_join_4_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_array_proto_join_5_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_string) (x3 : Clean (.reply .t_string)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_join_5_4 x0.val x1.val x2.val x3.val, (@total_spec_call_array_proto_join_5_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_call_array_proto_join_elements_5 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_int) (x3 : Clean .t_string) (x4 : Clean .t_string) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_join_elements_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_call_array_proto_join_elements_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_call_array_proto_join_elements_1_5 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_int) (x3 : Clean .t_string) (x4 : Clean .t_string) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_join_elements_1_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_call_array_proto_join_elements_1_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_call_array_proto_join_elements_2_6 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_int) (x3 : Clean .t_string) (x4 : Clean .t_string) (x5 : Clean (.reply .t_string)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_join_elements_2_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_call_array_proto_join_elements_2_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_call_array_proto_join_vtsfj_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) : Clean (.request .t_string) :=
  ⟨@F.spec_call_array_proto_join_vtsfj_2 x0.val x1.val, (@total_spec_call_array_proto_join_vtsfj_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_array_proto_join_vtsfj_1_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean (.request .t_string) :=
  ⟨@F.spec_call_array_proto_join_vtsfj_1_2 x0.val x1.val, (@total_spec_call_array_proto_join_vtsfj_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_array_proto_join_vtsfj_2_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean (.request .t_string) :=
  ⟨@F.spec_call_array_proto_join_vtsfj_2_2 x0.val x1.val, (@total_spec_call_array_proto_join_vtsfj_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_array_proto_join_vtsfj_3_1 (x0 : Clean .t_out) : Clean (.request .t_string) :=
  ⟨@F.spec_call_array_proto_join_vtsfj_3_1 x0.val, (@total_spec_call_array_proto_join_vtsfj_3_1 x0.val x0.property).2⟩
def spec_call_array_proto_pop_1_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_pop_1_1 x0.val, (@total_spec_call_array_proto_pop_1_1 x0.val x0.property).2⟩
def spec_call_array_proto_pop_2_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_pop_2_2 x0.val x1.val, (@total_spec_call_array_proto_pop_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_array_proto_pop_3_2 (x0 : Clean .t_object_loc) (x1 : Clean (.reply .t_int)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_pop_3_2 x0.val x1.val, (@total_spec_call_array_proto_pop_3_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_array_proto_pop_3_empty_1_1 (x0 : Clean .t_object_loc) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_pop_3_empty_1_1 x0.val, (@total_spec_call_array_proto_pop_3_empty_1_1 x0.val x0.property).2⟩
def spec_call_array_proto_pop_3_empty_2_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_pop_3_empty_2_1 x0.val, (@total_spec_call_array_proto_pop_3_empty_2_1 x0.val x0.property).2⟩
def spec_call_array_proto_pop_3_nonempty_1_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_pop_3_nonempty_1_2 x0.val x1.val, (@total_spec_call_array_proto_pop_3_nonempty_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_array_proto_pop_3_nonempty_2_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_pop_3_nonempty_2_2 x0.val x1.val, (@total_spec_call_array_proto_pop_3_nonempty_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_array_proto_pop_3_nonempty_3_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_pop_3_nonempty_3_3 x0.val x1.val x2.val, (@total_spec_call_array_proto_pop_3_nonempty_3_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_array_proto_pop_3_nonempty_4_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) (x2 : Clean .t_value) (x3 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_pop_3_nonempty_4_4 x0.val x1.val x2.val x3.val, (@total_spec_call_array_proto_pop_3_nonempty_4_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_call_array_proto_pop_3_nonempty_5_2 (x0 : Clean .t_value) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_pop_3_nonempty_5_2 x0.val x1.val, (@total_spec_call_array_proto_pop_3_nonempty_5_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_array_proto_push_1_2 (x0 : Clean .t_out) (x1 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_push_1_2 x0.val x1.val, (@total_spec_call_array_proto_push_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_array_proto_push_2_3 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_value)) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_push_2_3 x0.val x1.val x2.val, (@total_spec_call_array_proto_push_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_array_proto_push_3_3 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_value)) (x2 : Clean (.reply .t_int)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_push_3_3 x0.val x1.val x2.val, (@total_spec_call_array_proto_push_3_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_array_proto_push_4_3 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_value)) (x2 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_push_4_3 x0.val x1.val x2.val, (@total_spec_call_array_proto_push_4_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_array_proto_push_4_nonempty_1_4 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_value)) (x2 : Clean .t_int) (x3 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_push_4_nonempty_1_4 x0.val x1.val x2.val x3.val, (@total_spec_call_array_proto_push_4_nonempty_1_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_call_array_proto_push_4_nonempty_2_5 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_value)) (x2 : Clean .t_int) (x3 : Clean .t_value) (x4 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_push_4_nonempty_2_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_call_array_proto_push_4_nonempty_2_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_call_array_proto_push_4_nonempty_3_5 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_value)) (x2 : Clean .t_int) (x3 : Clean .t_value) (x4 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_push_4_nonempty_3_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_call_array_proto_push_4_nonempty_3_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_call_array_proto_push_5_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_push_5_2 x0.val x1.val, (@total_spec_call_array_proto_push_5_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_array_proto_push_6_2 (x0 : Clean .t_value) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_push_6_2 x0.val x1.val, (@total_spec_call_array_proto_push_6_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_array_proto_to_string_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_to_string_1 x0.val, (@total_spec_call_array_proto_to_string_1 x0.val x0.property).2⟩
def spec_call_array_proto_to_string_1_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_array_proto_to_string_1_2 x0.val x1.val, (@total_spec_call_array_proto_to_string_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_default_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) (x2 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_default_3 x0.val x1.val x2.val, (@total_spec_call_default_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_default_1_1 (x0 : Clean .t_object_loc) : Clean .t_ext_expr :=
  ⟨@F.spec_call_default_1_1 x0.val, (@total_spec_call_default_1_1 x0.val x0.property).2⟩
def spec_call_default_2_1 (x0 : Clean (.opt .t_funcbody)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_default_2_1 x0.val, (@total_spec_call_default_2_1 x0.val x0.property).2⟩
def spec_call_default_3_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_default_3_1 x0.val, (@total_spec_call_default_3_1 x0.val x0.property).2⟩
def spec_call_error_proto_to_string_1_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_error_proto_to_string_1_1 x0.val, (@total_spec_call_error_proto_to_string_1_1 x0.val x0.property).2⟩
def spec_call_error_proto_to_string_2_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_error_proto_to_string_2_2 x0.val x1.val, (@total_spec_call_error_proto_to_string_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_error_proto_to_string_3_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_error_proto_to_string_3_2 x0.val x1.val, (@total_spec_call_error_proto_to_string_3_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_error_proto_to_string_4_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_error_proto_to_string_4_3 x0.val x1.val x2.val, (@total_spec_call_error_proto_to_string_4_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_error_proto_to_string_5_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_error_proto_to_string_5_3 x0.val x1.val x2.val, (@total_spec_call_error_proto_to_string_5_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_error_proto_to_string_6_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_error_proto_to_string_6_3 x0.val x1.val x2.val, (@total_spec_call_error_proto_to_string_6_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_global_eval_2 (x0 : Clean .t_bool) (x1 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_global_eval_2 x0.val x1.val, (@total_spec_call_global_eval_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_global_eval_1_2 (x0 : Clean .t_bool) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_global_eval_1_2 x0.val x1.val, (@total_spec_call_global_eval_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_global_eval_2_1 (x0 : Clean .t_prog) : Clean .t_ext_expr :=
  ⟨@F.spec_call_global_eval_2_1 x0.val, (@total_spec_call_global_eval_2_1 x0.val x0.property).2⟩
def spec_call_global_eval_3_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_global_eval_3_1 x0.val, (@total_spec_call_global_eval_3_1 x0.val x0.property).2⟩
def spec_call_global_is_finite_1_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_global_is_finite_1_1 x0.val, (@total_spec_call_global_is_finite_1_1 x0.val x0.property).2⟩
def spec_call_global_is_nan_1_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_global_is_nan_1_1 x0.val, (@total_spec_call_global_is_nan_1_1 x0.val x0.property).2⟩
def spec_call_object_call_1_2 (x0 : Clean .t_value) (x1 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_call_1_2 x0.val x1.val, (@total_spec_call_object_call_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_create_1_2 (x0 : Clean .t_value) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_create_1_2 x0.val x1.val, (@total_spec_call_object_create_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_create_2_3 (x0 : Clean .t_out) (x1 : Clean .t_value) (x2 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_create_2_3 x0.val x1.val x2.val, (@total_spec_call_object_create_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_object_create_3_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_create_3_2 x0.val x1.val, (@total_spec_call_object_create_3_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_define_prop_1_3 (x0 : Clean .t_value) (x1 : Clean .t_value) (x2 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_define_prop_1_3 x0.val x1.val x2.val, (@total_spec_call_object_define_prop_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_object_define_prop_2_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) (x2 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_define_prop_2_3 x0.val x1.val x2.val, (@total_spec_call_object_define_prop_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_object_define_prop_3_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean (.reply .t_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_define_prop_3_3 x0.val x1.val x2.val, (@total_spec_call_object_define_prop_3_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_object_define_prop_4_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_define_prop_4_2 x0.val x1.val, (@total_spec_call_object_define_prop_4_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_define_props_1_2 (x0 : Clean .t_value) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_define_props_1_2 x0.val x1.val, (@total_spec_call_object_define_props_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_define_props_2_2 (x0 : Clean .t_out) (x1 : Clean .t_object_loc) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_define_props_2_2 x0.val x1.val, (@total_spec_call_object_define_props_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_define_props_3_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_object_loc) (x2 : Clean (.seq .t_string)) (x3 : Clean (.seq (.pair .t_string .t_descriptor))) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_define_props_3_4 x0.val x1.val x2.val x3.val, (@total_spec_call_object_define_props_3_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_call_object_define_props_4_6 (x0 : Clean .t_out) (x1 : Clean .t_object_loc) (x2 : Clean .t_object_loc) (x3 : Clean .t_string) (x4 : Clean (.seq .t_string)) (x5 : Clean (.seq (.pair .t_string .t_descriptor))) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_define_props_4_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_call_object_define_props_4_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_call_object_define_props_5_6 (x0 : Clean .t_object_loc) (x1 : Clean .t_object_loc) (x2 : Clean .t_string) (x3 : Clean (.seq .t_string)) (x4 : Clean (.seq (.pair .t_string .t_descriptor))) (x5 : Clean (.reply .t_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_define_props_5_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_call_object_define_props_5_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_call_object_define_props_6_2 (x0 : Clean .t_object_loc) (x1 : Clean (.seq (.pair .t_string .t_descriptor))) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_define_props_6_2 x0.val x1.val, (@total_spec_call_object_define_props_6_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_define_props_7_3 (x0 : Clean .t_out) (x1 : Clean .t_object_loc) (x2 : Clean (.seq (.pair .t_string .t_descriptor))) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_define_props_7_3 x0.val x1.val x2.val, (@total_spec_call_object_define_props_7_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_object_freeze_1_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_freeze_1_1 x0.val, (@total_spec_call_object_freeze_1_1 x0.val x0.property).2⟩
def spec_call_object_freeze_2_2 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_freeze_2_2 x0.val x1.val, (@total_spec_call_object_freeze_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_freeze_3_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean (.seq .t_string)) (x3 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_freeze_3_4 x0.val x1.val x2.val x3.val, (@total_spec_call_object_freeze_3_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_call_object_freeze_4_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean (.seq .t_string)) (x3 : Clean .t_full_descriptor) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_freeze_4_4 x0.val x1.val x2.val x3.val, (@total_spec_call_object_freeze_4_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_call_object_freeze_5_3 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_freeze_5_3 x0.val x1.val x2.val, (@total_spec_call_object_freeze_5_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_object_get_own_prop_descriptor_1_2 (x0 : Clean .t_value) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_get_own_prop_descriptor_1_2 x0.val x1.val, (@total_spec_call_object_get_own_prop_descriptor_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_get_own_prop_descriptor_2_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_get_own_prop_descriptor_2_2 x0.val x1.val, (@total_spec_call_object_get_own_prop_descriptor_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_get_proto_of_1_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_get_proto_of_1_1 x0.val, (@total_spec_call_object_get_proto_of_1_1 x0.val x0.property).2⟩
def spec_call_object_is_extensible_1_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_is_extensible_1_1 x0.val, (@total_spec_call_object_is_extensible_1_1 x0.val x0.property).2⟩
def spec_call_object_is_frozen_1_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_is_frozen_1_1 x0.val, (@total_spec_call_object_is_frozen_1_1 x0.val x0.property).2⟩
def spec_call_object_is_frozen_2_2 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_is_frozen_2_2 x0.val x1.val, (@total_spec_call_object_is_frozen_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_is_frozen_3_3 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) (x2 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_is_frozen_3_3 x0.val x1.val x2.val, (@total_spec_call_object_is_frozen_3_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_object_is_frozen_4_3 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) (x2 : Clean .t_full_descriptor) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_is_frozen_4_3 x0.val x1.val x2.val, (@total_spec_call_object_is_frozen_4_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_object_is_frozen_5_3 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) (x2 : Clean .t_full_descriptor) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_is_frozen_5_3 x0.val x1.val x2.val, (@total_spec_call_object_is_frozen_5_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_object_is_sealed_1_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_is_sealed_1_1 x0.val, (@total_spec_call_object_is_sealed_1_1 x0.val x0.property).2⟩
def spec_call_object_is_sealed_2_2 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_is_sealed_2_2 x0.val x1.val, (@total_spec_call_object_is_sealed_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_is_sealed_3_3 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) (x2 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_is_sealed_3_3 x0.val x1.val x2.val, (@total_spec_call_object_is_sealed_3_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_object_new_1_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_new_1_1 x0.val, (@total_spec_call_object_new_1_1 x0.val x0.property).2⟩
def spec_call_object_prevent_extensions_1_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_prevent_extensions_1_1 x0.val, (@total_spec_call_object_prevent_extensions_1_1 x0.val x0.property).2⟩
def spec_call_object_proto_has_own_prop_1_2 (x0 : Clean .t_out) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_proto_has_own_prop_1_2 x0.val x1.val, (@total_spec_call_object_proto_has_own_prop_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_proto_has_own_prop_2_2 (x0 : Clean .t_out) (x1 : Clean .t_string) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_proto_has_own_prop_2_2 x0.val x1.val, (@total_spec_call_object_proto_has_own_prop_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_proto_has_own_prop_3_1 (x0 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_proto_has_own_prop_3_1 x0.val, (@total_spec_call_object_proto_has_own_prop_3_1 x0.val x0.property).2⟩
def spec_call_object_proto_is_prototype_of_2_1_2 (x0 : Clean .t_value) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_proto_is_prototype_of_2_1_2 x0.val x1.val, (@total_spec_call_object_proto_is_prototype_of_2_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_proto_is_prototype_of_2_2_2 (x0 : Clean .t_out) (x1 : Clean .t_object_loc) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_proto_is_prototype_of_2_2_2 x0.val x1.val, (@total_spec_call_object_proto_is_prototype_of_2_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_proto_is_prototype_of_2_3_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_object_loc) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_proto_is_prototype_of_2_3_2 x0.val x1.val, (@total_spec_call_object_proto_is_prototype_of_2_3_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_proto_is_prototype_of_2_4_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_proto_is_prototype_of_2_4_2 x0.val x1.val, (@total_spec_call_object_proto_is_prototype_of_2_4_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_proto_prop_is_enumerable_1_2 (x0 : Clean .t_value) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_proto_prop_is_enumerable_1_2 x0.val x1.val, (@total_spec_call_object_proto_prop_is_enumerable_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_proto_prop_is_enumerable_2_2 (x0 : Clean .t_value) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_proto_prop_is_enumerable_2_2 x0.val x1.val, (@total_spec_call_object_proto_prop_is_enumerable_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_proto_prop_is_enumerable_3_2 (x0 : Clean .t_out) (x1 : Clean .t_string) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_proto_prop_is_enumerable_3_2 x0.val x1.val, (@total_spec_call_object_proto_prop_is_enumerable_3_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_proto_prop_is_enumerable_4_1 (x0 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_proto_prop_is_enumerable_4_1 x0.val, (@total_spec_call_object_proto_prop_is_enumerable_4_1 x0.val x0.property).2⟩
def spec_call_object_proto_to_string_1_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_proto_to_string_1_1 x0.val, (@total_spec_call_object_proto_to_string_1_1 x0.val x0.property).2⟩
def spec_call_object_proto_to_string_2_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_proto_to_string_2_1 x0.val, (@total_spec_call_object_proto_to_string_2_1 x0.val x0.property).2⟩
def spec_call_object_seal_1_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_seal_1_1 x0.val, (@total_spec_call_object_seal_1_1 x0.val x0.property).2⟩
def spec_call_object_seal_2_2 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_seal_2_2 x0.val x1.val, (@total_spec_call_object_seal_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_call_object_seal_3_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean (.seq .t_string)) (x3 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_seal_3_4 x0.val x1.val x2.val x3.val, (@total_spec_call_object_seal_3_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_call_object_seal_4_3 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_object_seal_4_3 x0.val x1.val x2.val, (@total_spec_call_object_seal_4_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_prealloc_3 (x0 : Clean .t_prealloc) (x1 : Clean .t_value) (x2 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.spec_call_prealloc_3 x0.val x1.val x2.val, (@total_spec_call_prealloc_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_call_string_non_empty_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_call_string_non_empty_1 x0.val, (@total_spec_call_string_non_empty_1 x0.val x0.property).2⟩
def spec_check_object_coercible_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_check_object_coercible_1 x0.val, (@total_spec_check_object_coercible_1 x0.val x0.property).2⟩
def spec_construct_2 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.spec_construct_2 x0.val x1.val, (@total_spec_construct_2 x0.val x1.val x0.property x1.property).2⟩
def spec_construct_1_3 (x0 : Clean .t_construct) (x1 : Clean .t_object_loc) (x2 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.spec_construct_1_3 x0.val x1.val x2.val, (@total_spec_construct_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_construct_1_after_bind_3 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_value)) (x2 : Clean .t_object_loc) : Clean .t_ext_expr :=
  ⟨@F.spec_construct_1_after_bind_3 x0.val x1.val x2.val, (@total_spec_construct_1_after_bind_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_construct_bool_1_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_construct_bool_1_1 x0.val, (@total_spec_construct_bool_1_1 x0.val x0.property).2⟩
def spec_construct_default_2 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.spec_construct_default_2 x0.val x1.val, (@total_spec_construct_default_2 x0.val x1.val x0.property x1.property).2⟩
def spec_construct_default_1_3 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_value)) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_construct_default_1_3 x0.val x1.val x2.val, (@total_spec_construct_default_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_construct_default_2_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_construct_default_2_2 x0.val x1.val, (@total_spec_construct_default_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_construct_number_1_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_construct_number_1_1 x0.val, (@total_spec_construct_number_1_1 x0.val x0.property).2⟩
def spec_construct_prealloc_2 (x0 : Clean .t_prealloc) (x1 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.spec_construct_prealloc_2 x0.val x1.val, (@total_spec_construct_prealloc_2 x0.val x1.val x0.property x1.property).2⟩
def spec_construct_string_1_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_construct_string_1_1 x0.val, (@total_spec_construct_string_1_1 x0.val x0.property).2⟩
def spec_construct_string_2_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_construct_string_2_1 x0.val, (@total_spec_construct_string_2_1 x0.val x0.property).2⟩
def spec_convert_twice_2 (x0 : Clean .t_ext_expr) (x1 : Clean .t_ext_expr) : Clean (.request (.pair .t_value .t_value)) :=
  ⟨@F.spec_convert_twice_2 x0.val x1.val, (@total_spec_convert_twice_2 x0.val x1.val x0.property x1.property).2⟩
def spec_convert_twice_1_2 (x0 : Clean .t_out) (x1 : Clean .t_ext_expr) : Clean (.request (.pair .t_value .t_value)) :=
  ⟨@F.spec_convert_twice_1_2 x0.val x1.val, (@total_spec_convert_twice_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_convert_twice_2_2 (x0 : Clean .t_value) (x1 : Clean .t_out) : Clean (.request (.pair .t_value .t_value)) :=
  ⟨@F.spec_convert_twice_2_2 x0.val x1.val, (@total_spec_convert_twice_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_create_arguments_object_5 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) (x2 : Clean (.seq .t_value)) (x3 : Clean (.seq .t_env_loc)) (x4 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_create_arguments_object_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_create_arguments_object_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_create_arguments_object_1_7 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_string)) (x2 : Clean (.seq .t_value)) (x3 : Clean (.seq .t_env_loc)) (x4 : Clean .t_bool) (x5 : Clean .t_object_loc) (x6 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_create_arguments_object_1_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val, (@total_spec_create_arguments_object_1_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property).2⟩
def spec_create_arguments_object_2_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_bool) (x2 : Clean .t_object_loc) (x3 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_create_arguments_object_2_4 x0.val x1.val x2.val x3.val, (@total_spec_create_arguments_object_2_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_create_arguments_object_3_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) (x2 : Clean .t_attributes) (x3 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_create_arguments_object_3_4 x0.val x1.val x2.val x3.val, (@total_spec_create_arguments_object_3_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_create_arguments_object_4_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_create_arguments_object_4_2 x0.val x1.val, (@total_spec_create_arguments_object_4_2 x0.val x1.val x0.property x1.property).2⟩
def spec_create_new_function_in_3 (x0 : Clean .t_execution_ctx) (x1 : Clean (.seq .t_string)) (x2 : Clean .t_funcbody) : Clean .t_ext_expr :=
  ⟨@F.spec_create_new_function_in_3 x0.val x1.val x2.val, (@total_spec_create_new_function_in_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_creating_function_object_4 (x0 : Clean (.seq .t_string)) (x1 : Clean .t_funcbody) (x2 : Clean (.seq .t_env_loc)) (x3 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_creating_function_object_4 x0.val x1.val x2.val x3.val, (@total_spec_creating_function_object_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_creating_function_object_1_3 (x0 : Clean .t_bool) (x1 : Clean .t_object_loc) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_creating_function_object_1_3 x0.val x1.val x2.val, (@total_spec_creating_function_object_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_creating_function_object_2_3 (x0 : Clean .t_bool) (x1 : Clean .t_object_loc) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_creating_function_object_2_3 x0.val x1.val x2.val, (@total_spec_creating_function_object_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_creating_function_object_3_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_creating_function_object_3_2 x0.val x1.val, (@total_spec_creating_function_object_3_2 x0.val x1.val x0.property x1.property).2⟩
def spec_creating_function_object_4_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_creating_function_object_4_2 x0.val x1.val, (@total_spec_creating_function_object_4_2 x0.val x1.val x0.property x1.property).2⟩
def spec_creating_function_object_proto_1 (x0 : Clean .t_object_loc) : Clean .t_ext_expr :=
  ⟨@F.spec_creating_function_object_proto_1 x0.val, (@total_spec_creating_function_object_proto_1 x0.val x0.property).2⟩
def spec_creating_function_object_proto_1_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_creating_function_object_proto_1_2 x0.val x1.val, (@total_spec_creating_function_object_proto_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_creating_function_object_proto_2_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_object_loc) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_creating_function_object_proto_2_3 x0.val x1.val x2.val, (@total_spec_creating_function_object_proto_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_entering_eval_code_3 (x0 : Clean .t_bool) (x1 : Clean .t_funcbody) (x2 : Clean .t_ext_expr) : Clean .t_ext_expr :=
  ⟨@F.spec_entering_eval_code_3 x0.val x1.val x2.val, (@total_spec_entering_eval_code_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_entering_eval_code_1_3 (x0 : Clean .t_funcbody) (x1 : Clean .t_ext_expr) (x2 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_entering_eval_code_1_3 x0.val x1.val x2.val, (@total_spec_entering_eval_code_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_entering_eval_code_2_2 (x0 : Clean .t_out) (x1 : Clean .t_ext_expr) : Clean .t_ext_expr :=
  ⟨@F.spec_entering_eval_code_2_2 x0.val x1.val, (@total_spec_entering_eval_code_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_entering_func_code_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) (x2 : Clean (.seq .t_value)) (x3 : Clean .t_ext_expr) : Clean .t_ext_expr :=
  ⟨@F.spec_entering_func_code_4 x0.val x1.val x2.val x3.val, (@total_spec_entering_func_code_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_entering_func_code_1_6 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_value)) (x2 : Clean .t_funcbody) (x3 : Clean .t_value) (x4 : Clean .t_bool) (x5 : Clean .t_ext_expr) : Clean .t_ext_expr :=
  ⟨@F.spec_entering_func_code_1_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_entering_func_code_1_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_entering_func_code_2_5 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_value)) (x2 : Clean .t_funcbody) (x3 : Clean .t_out) (x4 : Clean .t_ext_expr) : Clean .t_ext_expr :=
  ⟨@F.spec_entering_func_code_2_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_entering_func_code_2_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_entering_func_code_3_6 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_value)) (x2 : Clean .t_bool) (x3 : Clean .t_funcbody) (x4 : Clean .t_value) (x5 : Clean .t_ext_expr) : Clean .t_ext_expr :=
  ⟨@F.spec_entering_func_code_3_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_entering_func_code_3_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_entering_func_code_4_2 (x0 : Clean .t_out) (x1 : Clean .t_ext_expr) : Clean .t_ext_expr :=
  ⟨@F.spec_entering_func_code_4_2 x0.val x1.val, (@total_spec_entering_func_code_4_2 x0.val x1.val x0.property x1.property).2⟩
def spec_env_record_create_immutable_binding_2 (x0 : Clean .t_env_loc) (x1 : Clean .t_string) : Clean .t_ext_expr :=
  ⟨@F.spec_env_record_create_immutable_binding_2 x0.val x1.val, (@total_spec_env_record_create_immutable_binding_2 x0.val x1.val x0.property x1.property).2⟩
def spec_env_record_create_mutable_binding_3 (x0 : Clean .t_env_loc) (x1 : Clean .t_string) (x2 : Clean (.opt .t_bool)) : Clean .t_ext_expr :=
  ⟨@F.spec_env_record_create_mutable_binding_3 x0.val x1.val x2.val, (@total_spec_env_record_create_mutable_binding_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_env_record_create_mutable_binding_1_4 (x0 : Clean .t_env_loc) (x1 : Clean .t_string) (x2 : Clean .t_bool) (x3 : Clean .t_env_record) : Clean .t_ext_expr :=
  ⟨@F.spec_env_record_create_mutable_binding_1_4 x0.val x1.val x2.val x3.val, (@total_spec_env_record_create_mutable_binding_1_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_env_record_create_mutable_binding_2_5 (x0 : Clean .t_env_loc) (x1 : Clean .t_string) (x2 : Clean .t_bool) (x3 : Clean .t_object_loc) (x4 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_env_record_create_mutable_binding_2_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_env_record_create_mutable_binding_2_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_env_record_create_mutable_binding_3_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_env_record_create_mutable_binding_3_1 x0.val, (@total_spec_env_record_create_mutable_binding_3_1 x0.val x0.property).2⟩
def spec_env_record_create_set_mutable_binding_5 (x0 : Clean .t_env_loc) (x1 : Clean .t_string) (x2 : Clean (.opt .t_bool)) (x3 : Clean .t_value) (x4 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_env_record_create_set_mutable_binding_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_env_record_create_set_mutable_binding_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_env_record_create_set_mutable_binding_1_5 (x0 : Clean .t_out) (x1 : Clean .t_env_loc) (x2 : Clean .t_string) (x3 : Clean .t_value) (x4 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_env_record_create_set_mutable_binding_1_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_env_record_create_set_mutable_binding_1_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_env_record_delete_binding_2 (x0 : Clean .t_env_loc) (x1 : Clean .t_string) : Clean .t_ext_expr :=
  ⟨@F.spec_env_record_delete_binding_2 x0.val x1.val, (@total_spec_env_record_delete_binding_2 x0.val x1.val x0.property x1.property).2⟩
def spec_env_record_delete_binding_1_3 (x0 : Clean .t_env_loc) (x1 : Clean .t_string) (x2 : Clean .t_env_record) : Clean .t_ext_expr :=
  ⟨@F.spec_env_record_delete_binding_1_3 x0.val x1.val x2.val, (@total_spec_env_record_delete_binding_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_env_record_get_binding_value_3 (x0 : Clean .t_env_loc) (x1 : Clean .t_string) (x2 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_env_record_get_binding_value_3 x0.val x1.val x2.val, (@total_spec_env_record_get_binding_value_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_env_record_get_binding_value_1_4 (x0 : Clean .t_env_loc) (x1 : Clean .t_string) (x2 : Clean .t_bool) (x3 : Clean .t_env_record) : Clean .t_ext_expr :=
  ⟨@F.spec_env_record_get_binding_value_1_4 x0.val x1.val x2.val x3.val, (@total_spec_env_record_get_binding_value_1_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_env_record_get_binding_value_2_4 (x0 : Clean .t_string) (x1 : Clean .t_bool) (x2 : Clean .t_object_loc) (x3 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_env_record_get_binding_value_2_4 x0.val x1.val x2.val x3.val, (@total_spec_env_record_get_binding_value_2_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_env_record_has_binding_2 (x0 : Clean .t_env_loc) (x1 : Clean .t_string) : Clean .t_ext_expr :=
  ⟨@F.spec_env_record_has_binding_2 x0.val x1.val, (@total_spec_env_record_has_binding_2 x0.val x1.val x0.property x1.property).2⟩
def spec_env_record_has_binding_1_3 (x0 : Clean .t_env_loc) (x1 : Clean .t_string) (x2 : Clean .t_env_record) : Clean .t_ext_expr :=
  ⟨@F.spec_env_record_has_binding_1_3 x0.val x1.val x2.val, (@total_spec_env_record_has_binding_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_env_record_implicit_this_value_1 (x0 : Clean .t_env_loc) : Clean .t_ext_expr :=
  ⟨@F.spec_env_record_implicit_this_value_1 x0.val, (@total_spec_env_record_implicit_this_value_1 x0.val x0.property).2⟩
def spec_env_record_implicit_this_value_1_2 (x0 : Clean .t_env_loc) (x1 : Clean .t_env_record) : Clean .t_ext_expr :=
  ⟨@F.spec_env_record_implicit_this_value_1_2 x0.val x1.val, (@total_spec_env_record_implicit_this_value_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_env_record_initialize_immutable_binding_3 (x0 : Clean .t_env_loc) (x1 : Clean .t_string) (x2 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_env_record_initialize_immutable_binding_3 x0.val x1.val x2.val, (@total_spec_env_record_initialize_immutable_binding_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_env_record_set_mutable_binding_4 (x0 : Clean .t_env_loc) (x1 : Clean .t_string) (x2 : Clean .t_value) (x3 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_env_record_set_mutable_binding_4 x0.val x1.val x2.val x3.val, (@total_spec_env_record_set_mutable_binding_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_env_record_set_mutable_binding_1_5 (x0 : Clean .t_env_loc) (x1 : Clean .t_string) (x2 : Clean .t_value) (x3 : Clean .t_bool) (x4 : Clean .t_env_record) : Clean .t_ext_expr :=
  ⟨@F.spec_env_record_set_mutable_binding_1_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_env_record_set_mutable_binding_1_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_equal_2 (x0 : Clean .t_value) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_equal_2 x0.val x1.val, (@total_spec_equal_2 x0.val x1.val x0.property x1.property).2⟩
def spec_equal_1_4 (x0 : Clean .t_type) (x1 : Clean .t_type) (x2 : Clean .t_value) (x3 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_equal_1_4 x0.val x1.val x2.val x3.val, (@total_spec_equal_1_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_equal_2_1 (x0 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_equal_2_1 x0.val, (@total_spec_equal_2_1 x0.val x0.property).2⟩
def spec_equal_3_3 (x0 : Clean .t_value) (x1 : Clean .t_conv) (x2 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_equal_3_3 x0.val x1.val x2.val, (@total_spec_equal_3_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_equal_4_2 (x0 : Clean .t_value) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_equal_4_2 x0.val x1.val, (@total_spec_equal_4_2 x0.val x1.val x0.property x1.property).2⟩
def spec_error_1 (x0 : Clean .t_native_error) : Clean .t_ext_expr :=
  ⟨@F.spec_error_1 x0.val, (@total_spec_error_1 x0.val x0.property).2⟩
def spec_error_1_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_error_1_1 x0.val, (@total_spec_error_1_1 x0.val x0.property).2⟩
def spec_error_or_cst_3 (x0 : Clean .t_bool) (x1 : Clean .t_native_error) (x2 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_error_or_cst_3 x0.val x1.val x2.val, (@total_spec_error_or_cst_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_error_or_void_2 (x0 : Clean .t_bool) (x1 : Clean .t_native_error) : Clean .t_ext_expr :=
  ⟨@F.spec_error_or_void_2 x0.val x1.val, (@total_spec_error_or_void_2 x0.val x1.val x0.property x1.property).2⟩
def spec_error_spec_1 {a : Ty} (x0 : Clean .t_native_error) : Clean (.request a) :=
  ⟨@F.spec_error_spec_1 a x0.val, (@total_spec_error_spec_1 a x0.val x0.property).2⟩
def spec_error_spec_1_1 {a : Ty} (x0 : Clean .t_out) : Clean (.request a) :=
  ⟨@F.spec_error_spec_1_1 a x0.val, (@total_spec_error_spec_1_1 a x0.val x0.property).2⟩
def spec_expr_get_value_1 (x0 : Clean .t_expr) : Clean (.request .t_value) :=
  ⟨@F.spec_expr_get_value_1 x0.val, (@total_spec_expr_get_value_1 x0.val x0.property).2⟩
def spec_expr_get_value_1_1 (x0 : Clean .t_out) : Clean (.request .t_value) :=
  ⟨@F.spec_expr_get_value_1_1 x0.val, (@total_spec_expr_get_value_1_1 x0.val x0.property).2⟩
def spec_expr_get_value_conv_2 (x0 : Clean .t_conv) (x1 : Clean .t_expr) : Clean (.request .t_value) :=
  ⟨@F.spec_expr_get_value_conv_2 x0.val x1.val, (@total_spec_expr_get_value_conv_2 x0.val x1.val x0.property x1.property).2⟩
def spec_expr_get_value_conv_1_2 (x0 : Clean .t_conv) (x1 : Clean (.reply .t_value)) : Clean (.request .t_value) :=
  ⟨@F.spec_expr_get_value_conv_1_2 x0.val x1.val, (@total_spec_expr_get_value_conv_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_expr_get_value_conv_2_1 (x0 : Clean .t_out) : Clean (.request .t_value) :=
  ⟨@F.spec_expr_get_value_conv_2_1 x0.val, (@total_spec_expr_get_value_conv_2_1 x0.val x0.property).2⟩
def spec_from_descriptor_1 (x0 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_from_descriptor_1 x0.val, (@total_spec_from_descriptor_1 x0.val x0.property).2⟩
def spec_from_descriptor_1_2 (x0 : Clean .t_attributes) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_from_descriptor_1_2 x0.val x1.val, (@total_spec_from_descriptor_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_from_descriptor_2_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_attributes_data) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_from_descriptor_2_3 x0.val x1.val x2.val, (@total_spec_from_descriptor_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_from_descriptor_3_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_attributes_accessor) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_from_descriptor_3_3 x0.val x1.val x2.val, (@total_spec_from_descriptor_3_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_from_descriptor_4_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_attributes) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_from_descriptor_4_3 x0.val x1.val x2.val, (@total_spec_from_descriptor_4_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_from_descriptor_5_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_attributes) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_from_descriptor_5_3 x0.val x1.val x2.val, (@total_spec_from_descriptor_5_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_from_descriptor_6_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_from_descriptor_6_2 x0.val x1.val, (@total_spec_from_descriptor_6_2 x0.val x1.val x0.property x1.property).2⟩
def spec_function_get_1_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_function_get_1_3 x0.val x1.val x2.val, (@total_spec_function_get_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_function_has_instance_1_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_function_has_instance_1_2 x0.val x1.val, (@total_spec_function_has_instance_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_function_has_instance_2_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_object_loc) : Clean .t_ext_expr :=
  ⟨@F.spec_function_has_instance_2_2 x0.val x1.val, (@total_spec_function_has_instance_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_function_has_instance_3_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_function_has_instance_3_2 x0.val x1.val, (@total_spec_function_has_instance_3_2 x0.val x1.val x0.property x1.property).2⟩
def spec_function_has_instance_after_bind_1_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_function_has_instance_after_bind_1_2 x0.val x1.val, (@total_spec_function_has_instance_after_bind_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_function_has_instance_after_bind_2_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_function_has_instance_after_bind_2_2 x0.val x1.val, (@total_spec_function_has_instance_after_bind_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_function_proto_apply_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) (x2 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_function_proto_apply_3 x0.val x1.val x2.val, (@total_spec_function_proto_apply_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_function_proto_apply_1_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) (x2 : Clean .t_object_loc) (x3 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_function_proto_apply_1_4 x0.val x1.val x2.val x3.val, (@total_spec_function_proto_apply_1_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_function_proto_apply_2_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) (x2 : Clean .t_object_loc) (x3 : Clean (.reply .t_int)) : Clean .t_ext_expr :=
  ⟨@F.spec_function_proto_apply_2_4 x0.val x1.val x2.val x3.val, (@total_spec_function_proto_apply_2_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_function_proto_apply_3_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) (x2 : Clean (.reply (.seq .t_value))) : Clean .t_ext_expr :=
  ⟨@F.spec_function_proto_apply_3_3 x0.val x1.val x2.val, (@total_spec_function_proto_apply_3_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_function_proto_apply_get_args_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_int) : Clean (.request (.seq .t_value)) :=
  ⟨@F.spec_function_proto_apply_get_args_3 x0.val x1.val x2.val, (@total_spec_function_proto_apply_get_args_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_function_proto_apply_get_args_1_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_int) (x3 : Clean .t_out) : Clean (.request (.seq .t_value)) :=
  ⟨@F.spec_function_proto_apply_get_args_1_4 x0.val x1.val x2.val x3.val, (@total_spec_function_proto_apply_get_args_1_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_function_proto_apply_get_args_2_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_int) (x3 : Clean .t_out) : Clean (.request (.seq .t_value)) :=
  ⟨@F.spec_function_proto_apply_get_args_2_4 x0.val x1.val x2.val x3.val, (@total_spec_function_proto_apply_get_args_2_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_function_proto_apply_get_args_3_2 (x0 : Clean .t_value) (x1 : Clean (.reply (.seq .t_value))) : Clean (.request (.seq .t_value)) :=
  ⟨@F.spec_function_proto_apply_get_args_3_2 x0.val x1.val, (@total_spec_function_proto_apply_get_args_3_2 x0.val x1.val x0.property x1.property).2⟩
def spec_function_proto_bind_1_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) (x2 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.spec_function_proto_bind_1_3 x0.val x1.val x2.val, (@total_spec_function_proto_bind_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_function_proto_bind_2_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) (x2 : Clean (.seq .t_value)) : Clean .t_ext_expr :=
  ⟨@F.spec_function_proto_bind_2_3 x0.val x1.val x2.val, (@total_spec_function_proto_bind_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_function_proto_bind_3_2 (x0 : Clean .t_object_loc) (x1 : Clean (.reply .t_int)) : Clean .t_ext_expr :=
  ⟨@F.spec_function_proto_bind_3_2 x0.val x1.val, (@total_spec_function_proto_bind_3_2 x0.val x1.val x0.property x1.property).2⟩
def spec_function_proto_bind_4_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.spec_function_proto_bind_4_2 x0.val x1.val, (@total_spec_function_proto_bind_4_2 x0.val x1.val x0.property x1.property).2⟩
def spec_function_proto_bind_5_1 (x0 : Clean .t_object_loc) : Clean .t_ext_expr :=
  ⟨@F.spec_function_proto_bind_5_1 x0.val, (@total_spec_function_proto_bind_5_1 x0.val x0.property).2⟩
def spec_function_proto_bind_6_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_function_proto_bind_6_2 x0.val x1.val, (@total_spec_function_proto_bind_6_2 x0.val x1.val x0.property x1.property).2⟩
def spec_function_proto_bind_7_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_function_proto_bind_7_2 x0.val x1.val, (@total_spec_function_proto_bind_7_2 x0.val x1.val x0.property x1.property).2⟩
def spec_function_proto_bind_length_2 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_value)) : Clean (.request .t_int) :=
  ⟨@F.spec_function_proto_bind_length_2 x0.val x1.val, (@total_spec_function_proto_bind_length_2 x0.val x1.val x0.property x1.property).2⟩
def spec_function_proto_bind_length_1_2 (x0 : Clean .t_object_loc) (x1 : Clean (.seq .t_value)) : Clean (.request .t_int) :=
  ⟨@F.spec_function_proto_bind_length_1_2 x0.val x1.val, (@total_spec_function_proto_bind_length_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_function_proto_bind_length_2_2 (x0 : Clean (.seq .t_value)) (x1 : Clean .t_out) : Clean (.request .t_int) :=
  ⟨@F.spec_function_proto_bind_length_2_2 x0.val x1.val, (@total_spec_function_proto_bind_length_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_function_proto_bind_length_3_2 (x0 : Clean (.reply .t_int)) (x1 : Clean (.seq .t_value)) : Clean (.request .t_int) :=
  ⟨@F.spec_function_proto_bind_length_3_2 x0.val x1.val, (@total_spec_function_proto_bind_length_3_2 x0.val x1.val x0.property x1.property).2⟩
def spec_get_value_1 (x0 : Clean .t_resvalue) : Clean (.request .t_value) :=
  ⟨@F.spec_get_value_1 x0.val, (@total_spec_get_value_1 x0.val x0.property).2⟩
def spec_get_value_ref_b_1_1 (x0 : Clean .t_out) : Clean (.request .t_value) :=
  ⟨@F.spec_get_value_ref_b_1_1 x0.val, (@total_spec_get_value_ref_b_1_1 x0.val x0.property).2⟩
def spec_get_value_ref_c_1_1 (x0 : Clean .t_out) : Clean (.request .t_value) :=
  ⟨@F.spec_get_value_ref_c_1_1 x0.val, (@total_spec_get_value_ref_c_1_1 x0.val x0.property).2⟩
def spec_lexical_env_get_identifier_ref_3 (x0 : Clean (.seq .t_env_loc)) (x1 : Clean .t_string) (x2 : Clean .t_bool) : Clean (.request .t_ref) :=
  ⟨@F.spec_lexical_env_get_identifier_ref_3 x0.val x1.val x2.val, (@total_spec_lexical_env_get_identifier_ref_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_lexical_env_get_identifier_ref_1_4 (x0 : Clean .t_env_loc) (x1 : Clean (.seq .t_env_loc)) (x2 : Clean .t_string) (x3 : Clean .t_bool) : Clean (.request .t_ref) :=
  ⟨@F.spec_lexical_env_get_identifier_ref_1_4 x0.val x1.val x2.val x3.val, (@total_spec_lexical_env_get_identifier_ref_1_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_lexical_env_get_identifier_ref_2_5 (x0 : Clean .t_env_loc) (x1 : Clean (.seq .t_env_loc)) (x2 : Clean .t_string) (x3 : Clean .t_bool) (x4 : Clean .t_out) : Clean (.request .t_ref) :=
  ⟨@F.spec_lexical_env_get_identifier_ref_2_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_lexical_env_get_identifier_ref_2_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_list_expr_1 (x0 : Clean (.seq .t_expr)) : Clean (.request (.seq .t_value)) :=
  ⟨@F.spec_list_expr_1 x0.val, (@total_spec_list_expr_1 x0.val x0.property).2⟩
def spec_list_expr_1_2 (x0 : Clean (.seq .t_value)) (x1 : Clean (.seq .t_expr)) : Clean (.request (.seq .t_value)) :=
  ⟨@F.spec_list_expr_1_2 x0.val x1.val, (@total_spec_list_expr_1_2 x0.val x1.val x0.property x1.property).2⟩
def spec_list_expr_2_3 (x0 : Clean (.seq .t_value)) (x1 : Clean (.reply .t_value)) (x2 : Clean (.seq .t_expr)) : Clean (.request (.seq .t_value)) :=
  ⟨@F.spec_list_expr_2_3 x0.val x1.val x2.val, (@total_spec_list_expr_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_make_arg_getter_2 (x0 : Clean .t_string) (x1 : Clean (.seq .t_env_loc)) : Clean .t_ext_expr :=
  ⟨@F.spec_make_arg_getter_2 x0.val x1.val, (@total_spec_make_arg_getter_2 x0.val x1.val x0.property x1.property).2⟩
def spec_make_arg_setter_2 (x0 : Clean .t_string) (x1 : Clean (.seq .t_env_loc)) : Clean .t_ext_expr :=
  ⟨@F.spec_make_arg_setter_2 x0.val x1.val, (@total_spec_make_arg_setter_2 x0.val x1.val x0.property x1.property).2⟩
def spec_object_can_put_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) : Clean .t_ext_expr :=
  ⟨@F.spec_object_can_put_2 x0.val x1.val, (@total_spec_object_can_put_2 x0.val x1.val x0.property x1.property).2⟩
def spec_object_can_put_1_3 (x0 : Clean .t_builtin_can_put) (x1 : Clean .t_object_loc) (x2 : Clean .t_string) : Clean .t_ext_expr :=
  ⟨@F.spec_object_can_put_1_3 x0.val x1.val x2.val, (@total_spec_object_can_put_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_object_can_put_2_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_object_can_put_2_3 x0.val x1.val x2.val, (@total_spec_object_can_put_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_object_can_put_4_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_object_can_put_4_3 x0.val x1.val x2.val, (@total_spec_object_can_put_4_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_object_can_put_5_2 (x0 : Clean .t_object_loc) (x1 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_object_can_put_5_2 x0.val x1.val, (@total_spec_object_can_put_5_2 x0.val x1.val x0.property x1.property).2⟩
def spec_object_can_put_6_2 (x0 : Clean .t_attributes_data) (x1 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_can_put_6_2 x0.val x1.val, (@total_spec_object_can_put_6_2 x0.val x1.val x0.property x1.property).2⟩
def spec_object_default_value_2 (x0 : Clean .t_object_loc) (x1 : Clean (.opt .t_preftype)) : Clean .t_ext_expr :=
  ⟨@F.spec_object_default_value_2 x0.val x1.val, (@total_spec_object_default_value_2 x0.val x1.val x0.property x1.property).2⟩
def spec_object_default_value_1_3 (x0 : Clean .t_builtin_default_value) (x1 : Clean .t_object_loc) (x2 : Clean (.opt .t_preftype)) : Clean .t_ext_expr :=
  ⟨@F.spec_object_default_value_1_3 x0.val x1.val x2.val, (@total_spec_object_default_value_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_object_default_value_2_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_preftype) (x2 : Clean .t_preftype) : Clean .t_ext_expr :=
  ⟨@F.spec_object_default_value_2_3 x0.val x1.val x2.val, (@total_spec_object_default_value_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_object_default_value_3_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_preftype) : Clean .t_ext_expr :=
  ⟨@F.spec_object_default_value_3_2 x0.val x1.val, (@total_spec_object_default_value_3_2 x0.val x1.val x0.property x1.property).2⟩
def spec_object_default_value_4_0 : Clean .t_ext_expr :=
  ⟨@F.spec_object_default_value_4_0, (@total_spec_object_default_value_4_0).2⟩
def spec_object_default_value_sub_1_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_ext_expr) : Clean .t_ext_expr :=
  ⟨@F.spec_object_default_value_sub_1_3 x0.val x1.val x2.val, (@total_spec_object_default_value_sub_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_object_default_value_sub_2_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) (x2 : Clean .t_ext_expr) : Clean .t_ext_expr :=
  ⟨@F.spec_object_default_value_sub_2_3 x0.val x1.val x2.val, (@total_spec_object_default_value_sub_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_object_default_value_sub_3_2 (x0 : Clean .t_out) (x1 : Clean .t_ext_expr) : Clean .t_ext_expr :=
  ⟨@F.spec_object_default_value_sub_3_2 x0.val x1.val, (@total_spec_object_default_value_sub_3_2 x0.val x1.val x0.property x1.property).2⟩
def spec_object_define_own_prop_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_descriptor) (x3 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_4 x0.val x1.val x2.val x3.val, (@total_spec_object_define_own_prop_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_object_define_own_prop_1_5 (x0 : Clean .t_builtin_define_own_prop) (x1 : Clean .t_object_loc) (x2 : Clean .t_string) (x3 : Clean .t_descriptor) (x4 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_1_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_object_define_own_prop_1_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_object_define_own_prop_2_5 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_descriptor) (x3 : Clean .t_bool) (x4 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_2_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_object_define_own_prop_2_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_object_define_own_prop_3_6 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_descriptor) (x3 : Clean .t_bool) (x4 : Clean .t_full_descriptor) (x5 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_3_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_object_define_own_prop_3_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_object_define_own_prop_4_5 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_attributes) (x3 : Clean .t_descriptor) (x4 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_4_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_object_define_own_prop_4_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_object_define_own_prop_5_5 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_attributes) (x3 : Clean .t_descriptor) (x4 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_5_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_object_define_own_prop_5_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_object_define_own_prop_6a_5 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_attributes) (x3 : Clean .t_descriptor) (x4 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_6a_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_object_define_own_prop_6a_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_object_define_own_prop_6b_5 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_attributes) (x3 : Clean .t_descriptor) (x4 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_6b_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_object_define_own_prop_6b_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_object_define_own_prop_6c_5 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_attributes) (x3 : Clean .t_descriptor) (x4 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_6c_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_object_define_own_prop_6c_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_object_define_own_prop_array_2_5 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_descriptor) (x3 : Clean .t_bool) (x4 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_2_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_object_define_own_prop_array_2_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_object_define_own_prop_array_2_1_6 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_descriptor) (x3 : Clean .t_bool) (x4 : Clean .t_descriptor) (x5 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_2_1_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_object_define_own_prop_array_2_1_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_object_define_own_prop_array_3_5 (x0 : Clean .t_object_loc) (x1 : Clean .t_descriptor) (x2 : Clean .t_bool) (x3 : Clean .t_descriptor) (x4 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_3_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_object_define_own_prop_array_3_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_object_define_own_prop_array_3c_7 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) (x2 : Clean (.reply .t_int)) (x3 : Clean .t_descriptor) (x4 : Clean .t_bool) (x5 : Clean .t_descriptor) (x6 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_3c_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val, (@total_spec_object_define_own_prop_array_3c_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property).2⟩
def spec_object_define_own_prop_array_3d_e_7 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) (x2 : Clean .t_int) (x3 : Clean .t_descriptor) (x4 : Clean .t_bool) (x5 : Clean .t_descriptor) (x6 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_3d_e_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val, (@total_spec_object_define_own_prop_array_3d_e_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property).2⟩
def spec_object_define_own_prop_array_3f_g_6 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_int) (x3 : Clean .t_descriptor) (x4 : Clean .t_bool) (x5 : Clean .t_descriptor) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_3f_g_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_object_define_own_prop_array_3f_g_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_object_define_own_prop_array_3h_i_6 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_int) (x3 : Clean .t_descriptor) (x4 : Clean .t_bool) (x5 : Clean .t_descriptor) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_3h_i_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_object_define_own_prop_array_3h_i_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_object_define_own_prop_array_3j_7 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_int) (x3 : Clean .t_descriptor) (x4 : Clean .t_bool) (x5 : Clean .t_bool) (x6 : Clean .t_descriptor) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_3j_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val, (@total_spec_object_define_own_prop_array_3j_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property).2⟩
def spec_object_define_own_prop_array_3k_l_8 (x0 : Clean .t_object_loc) (x1 : Clean .t_out) (x2 : Clean .t_int) (x3 : Clean .t_int) (x4 : Clean .t_descriptor) (x5 : Clean .t_bool) (x6 : Clean .t_bool) (x7 : Clean .t_descriptor) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_3k_l_8 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val, (@total_spec_object_define_own_prop_array_3k_l_8 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property x7.property).2⟩
def spec_object_define_own_prop_array_3l_6 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_int) (x3 : Clean .t_descriptor) (x4 : Clean .t_bool) (x5 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_3l_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_object_define_own_prop_array_3l_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_object_define_own_prop_array_3l_ii_6 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_int) (x3 : Clean .t_descriptor) (x4 : Clean .t_bool) (x5 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_3l_ii_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_object_define_own_prop_array_3l_ii_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_object_define_own_prop_array_3l_ii_1_7 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_int) (x3 : Clean .t_descriptor) (x4 : Clean .t_bool) (x5 : Clean .t_bool) (x6 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_3l_ii_1_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val, (@total_spec_object_define_own_prop_array_3l_ii_1_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property).2⟩
def spec_object_define_own_prop_array_3l_ii_2_7 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_int) (x3 : Clean .t_descriptor) (x4 : Clean .t_bool) (x5 : Clean .t_bool) (x6 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_3l_ii_2_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val, (@total_spec_object_define_own_prop_array_3l_ii_2_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property).2⟩
def spec_object_define_own_prop_array_3l_iii_1_5 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_descriptor) (x3 : Clean .t_bool) (x4 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_3l_iii_1_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_object_define_own_prop_array_3l_iii_1_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_object_define_own_prop_array_3l_iii_2_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_descriptor) (x2 : Clean .t_bool) (x3 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_3l_iii_2_4 x0.val x1.val x2.val x3.val, (@total_spec_object_define_own_prop_array_3l_iii_2_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_object_define_own_prop_array_3l_iii_3_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_descriptor) (x2 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_3l_iii_3_3 x0.val x1.val x2.val, (@total_spec_object_define_own_prop_array_3l_iii_3_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_object_define_own_prop_array_3l_iii_4_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_bool) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_3l_iii_4_3 x0.val x1.val x2.val, (@total_spec_object_define_own_prop_array_3l_iii_4_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_object_define_own_prop_array_3m_n_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_3m_n_2 x0.val x1.val, (@total_spec_object_define_own_prop_array_3m_n_2 x0.val x1.val x0.property x1.property).2⟩
def spec_object_define_own_prop_array_4a_6 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_descriptor) (x3 : Clean .t_bool) (x4 : Clean .t_descriptor) (x5 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_4a_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_object_define_own_prop_array_4a_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_object_define_own_prop_array_4b_7 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean (.reply .t_int)) (x3 : Clean .t_descriptor) (x4 : Clean .t_bool) (x5 : Clean .t_descriptor) (x6 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_4b_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val, (@total_spec_object_define_own_prop_array_4b_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property).2⟩
def spec_object_define_own_prop_array_4c_7 (x0 : Clean .t_object_loc) (x1 : Clean .t_int) (x2 : Clean .t_descriptor) (x3 : Clean .t_bool) (x4 : Clean .t_int) (x5 : Clean .t_descriptor) (x6 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_4c_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val, (@total_spec_object_define_own_prop_array_4c_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property).2⟩
def spec_object_define_own_prop_array_5_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_descriptor) (x3 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_5_4 x0.val x1.val x2.val x3.val, (@total_spec_object_define_own_prop_array_5_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_object_define_own_prop_array_branch_3_4_6 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_descriptor) (x3 : Clean .t_bool) (x4 : Clean .t_descriptor) (x5 : Clean (.reply .t_int)) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_branch_3_4_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_object_define_own_prop_array_branch_3_4_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_object_define_own_prop_array_branch_4_5_6 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_descriptor) (x3 : Clean .t_bool) (x4 : Clean .t_descriptor) (x5 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_branch_4_5_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_object_define_own_prop_array_branch_4_5_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_object_define_own_prop_array_branch_4_5_a_7 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean (.reply .t_int)) (x3 : Clean .t_descriptor) (x4 : Clean .t_bool) (x5 : Clean .t_descriptor) (x6 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_branch_4_5_a_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val, (@total_spec_object_define_own_prop_array_branch_4_5_a_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property).2⟩
def spec_object_define_own_prop_array_branch_4_5_b_8 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_int) (x3 : Clean .t_out) (x4 : Clean .t_descriptor) (x5 : Clean .t_bool) (x6 : Clean .t_descriptor) (x7 : Clean .t_int) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_array_branch_4_5_b_8 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val, (@total_spec_object_define_own_prop_array_branch_4_5_b_8 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x7.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property x7.property).2⟩
def spec_object_define_own_prop_reject_1 (x0 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_reject_1 x0.val, (@total_spec_object_define_own_prop_reject_1 x0.val x0.property).2⟩
def spec_object_define_own_prop_write_5 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_attributes) (x3 : Clean .t_descriptor) (x4 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_define_own_prop_write_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_object_define_own_prop_write_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_object_delete_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_delete_3 x0.val x1.val x2.val, (@total_spec_object_delete_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_object_delete_1_4 (x0 : Clean .t_builtin_delete) (x1 : Clean .t_object_loc) (x2 : Clean .t_string) (x3 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_delete_1_4 x0.val x1.val x2.val x3.val, (@total_spec_object_delete_1_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_object_delete_2_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_bool) (x3 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_object_delete_2_4 x0.val x1.val x2.val x3.val, (@total_spec_object_delete_2_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_object_get_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) : Clean .t_ext_expr :=
  ⟨@F.spec_object_get_2 x0.val x1.val, (@total_spec_object_get_2 x0.val x1.val x0.property x1.property).2⟩
def spec_object_get_1_4 (x0 : Clean .t_builtin_get) (x1 : Clean .t_value) (x2 : Clean .t_object_loc) (x3 : Clean .t_string) : Clean .t_ext_expr :=
  ⟨@F.spec_object_get_1_4 x0.val x1.val x2.val x3.val, (@total_spec_object_get_1_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_object_get_2_2 (x0 : Clean .t_value) (x1 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_object_get_2_2 x0.val x1.val, (@total_spec_object_get_2_2 x0.val x1.val x0.property x1.property).2⟩
def spec_object_get_3_2 (x0 : Clean .t_value) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_object_get_3_2 x0.val x1.val, (@total_spec_object_get_3_2 x0.val x1.val x0.property x1.property).2⟩
def spec_object_get_own_prop_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) : Clean (.request .t_full_descriptor) :=
  ⟨@F.spec_object_get_own_prop_2 x0.val x1.val, (@total_spec_object_get_own_prop_2 x0.val x1.val x0.property x1.property).2⟩
def spec_object_get_own_prop_1_3 (x0 : Clean .t_builtin_get_own_prop) (x1 : Clean .t_object_loc) (x2 : Clean .t_string) : Clean (.request .t_full_descriptor) :=
  ⟨@F.spec_object_get_own_prop_1_3 x0.val x1.val x2.val, (@total_spec_object_get_own_prop_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_object_get_own_prop_2_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean (.opt .t_attributes)) : Clean (.request .t_full_descriptor) :=
  ⟨@F.spec_object_get_own_prop_2_3 x0.val x1.val x2.val, (@total_spec_object_get_own_prop_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_object_get_prop_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) : Clean (.request .t_full_descriptor) :=
  ⟨@F.spec_object_get_prop_2 x0.val x1.val, (@total_spec_object_get_prop_2 x0.val x1.val x0.property x1.property).2⟩
def spec_object_get_prop_1_3 (x0 : Clean .t_builtin_get_prop) (x1 : Clean .t_object_loc) (x2 : Clean .t_string) : Clean (.request .t_full_descriptor) :=
  ⟨@F.spec_object_get_prop_1_3 x0.val x1.val x2.val, (@total_spec_object_get_prop_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_object_get_prop_2_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean (.reply .t_full_descriptor)) : Clean (.request .t_full_descriptor) :=
  ⟨@F.spec_object_get_prop_2_3 x0.val x1.val x2.val, (@total_spec_object_get_prop_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_object_get_prop_3_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_value) : Clean (.request .t_full_descriptor) :=
  ⟨@F.spec_object_get_prop_3_3 x0.val x1.val x2.val, (@total_spec_object_get_prop_3_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_object_has_instance_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_object_has_instance_2 x0.val x1.val, (@total_spec_object_has_instance_2 x0.val x1.val x0.property x1.property).2⟩
def spec_object_has_instance_1_3 (x0 : Clean .t_builtin_has_instance) (x1 : Clean .t_object_loc) (x2 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_object_has_instance_1_3 x0.val x1.val x2.val, (@total_spec_object_has_instance_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_object_has_prop_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) : Clean .t_ext_expr :=
  ⟨@F.spec_object_has_prop_2 x0.val x1.val, (@total_spec_object_has_prop_2 x0.val x1.val x0.property x1.property).2⟩
def spec_object_has_prop_1_3 (x0 : Clean .t_builtin_has_prop) (x1 : Clean .t_object_loc) (x2 : Clean .t_string) : Clean .t_ext_expr :=
  ⟨@F.spec_object_has_prop_1_3 x0.val x1.val x2.val, (@total_spec_object_has_prop_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_object_has_prop_2_1 (x0 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_object_has_prop_2_1 x0.val, (@total_spec_object_has_prop_2_1 x0.val x0.property).2⟩
def spec_object_put_4 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_value) (x3 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_put_4 x0.val x1.val x2.val x3.val, (@total_spec_object_put_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_object_put_1_6 (x0 : Clean .t_builtin_put) (x1 : Clean .t_value) (x2 : Clean .t_object_loc) (x3 : Clean .t_string) (x4 : Clean .t_value) (x5 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_object_put_1_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_object_put_1_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_object_put_2_6 (x0 : Clean .t_value) (x1 : Clean .t_object_loc) (x2 : Clean .t_string) (x3 : Clean .t_value) (x4 : Clean .t_bool) (x5 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_object_put_2_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_object_put_2_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_object_put_3_6 (x0 : Clean .t_value) (x1 : Clean .t_object_loc) (x2 : Clean .t_string) (x3 : Clean .t_value) (x4 : Clean .t_bool) (x5 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_object_put_3_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_object_put_3_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_object_put_4_6 (x0 : Clean .t_value) (x1 : Clean .t_object_loc) (x2 : Clean .t_string) (x3 : Clean .t_value) (x4 : Clean .t_bool) (x5 : Clean (.reply .t_full_descriptor)) : Clean .t_ext_expr :=
  ⟨@F.spec_object_put_4_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_spec_object_put_4_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def spec_object_put_5_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_object_put_5_1 x0.val, (@total_spec_object_put_5_1 x0.val x0.property).2⟩
def spec_prim_new_object_1 (x0 : Clean .t_prim) : Clean .t_ext_expr :=
  ⟨@F.spec_prim_new_object_1 x0.val, (@total_spec_prim_new_object_1 x0.val x0.property).2⟩
def spec_prim_value_get_2 (x0 : Clean .t_value) (x1 : Clean .t_string) : Clean .t_ext_expr :=
  ⟨@F.spec_prim_value_get_2 x0.val x1.val, (@total_spec_prim_value_get_2 x0.val x1.val x0.property x1.property).2⟩
def spec_prim_value_get_1_3 (x0 : Clean .t_value) (x1 : Clean .t_string) (x2 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_prim_value_get_1_3 x0.val x1.val x2.val, (@total_spec_prim_value_get_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_prim_value_put_4 (x0 : Clean .t_value) (x1 : Clean .t_string) (x2 : Clean .t_value) (x3 : Clean .t_bool) : Clean .t_ext_expr :=
  ⟨@F.spec_prim_value_put_4 x0.val x1.val x2.val x3.val, (@total_spec_prim_value_put_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def spec_prim_value_put_1_5 (x0 : Clean .t_prim) (x1 : Clean .t_string) (x2 : Clean .t_value) (x3 : Clean .t_bool) (x4 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_prim_value_put_1_5 x0.val x1.val x2.val x3.val x4.val, (@total_spec_prim_value_put_1_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def spec_put_value_2 (x0 : Clean .t_resvalue) (x1 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_put_value_2 x0.val x1.val, (@total_spec_put_value_2 x0.val x1.val x0.property x1.property).2⟩
def spec_returns_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_returns_1 x0.val, (@total_spec_returns_1 x0.val x0.property).2⟩
def spec_string_get_own_prop_1_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean (.reply .t_full_descriptor)) : Clean (.request .t_full_descriptor) :=
  ⟨@F.spec_string_get_own_prop_1_3 x0.val x1.val x2.val, (@total_spec_string_get_own_prop_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_string_get_own_prop_2_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean (.reply .t_int)) : Clean (.request .t_full_descriptor) :=
  ⟨@F.spec_string_get_own_prop_2_3 x0.val x1.val x2.val, (@total_spec_string_get_own_prop_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_string_get_own_prop_3_3 (x0 : Clean .t_object_loc) (x1 : Clean .t_string) (x2 : Clean .t_out) : Clean (.request .t_full_descriptor) :=
  ⟨@F.spec_string_get_own_prop_3_3 x0.val x1.val x2.val, (@total_spec_string_get_own_prop_3_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_string_get_own_prop_4_2 (x0 : Clean .t_string) (x1 : Clean .t_string) : Clean (.request .t_full_descriptor) :=
  ⟨@F.spec_string_get_own_prop_4_2 x0.val x1.val, (@total_spec_string_get_own_prop_4_2 x0.val x1.val x0.property x1.property).2⟩
def spec_string_get_own_prop_5_2 (x0 : Clean .t_string) (x1 : Clean (.reply .t_int)) : Clean (.request .t_full_descriptor) :=
  ⟨@F.spec_string_get_own_prop_5_2 x0.val x1.val, (@total_spec_string_get_own_prop_5_2 x0.val x1.val x0.property x1.property).2⟩
def spec_string_get_own_prop_6_3 (x0 : Clean .t_string) (x1 : Clean .t_int) (x2 : Clean .t_int) : Clean (.request .t_full_descriptor) :=
  ⟨@F.spec_string_get_own_prop_6_3 x0.val x1.val x2.val, (@total_spec_string_get_own_prop_6_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_to_boolean_0 : Clean .t_conv :=
  ⟨@F.spec_to_boolean_0, (@total_spec_to_boolean_0).2⟩
def spec_to_boolean_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_to_boolean_1 x0.val, (@total_spec_to_boolean_1 x0.val x0.property).2⟩
def spec_to_descriptor_1 (x0 : Clean .t_value) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_1 x0.val, (@total_spec_to_descriptor_1 x0.val x0.property).2⟩
def spec_to_descriptor_1a_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_descriptor) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_1a_2 x0.val x1.val, (@total_spec_to_descriptor_1a_2 x0.val x1.val x0.property x1.property).2⟩
def spec_to_descriptor_1b_3 (x0 : Clean .t_out) (x1 : Clean .t_object_loc) (x2 : Clean .t_descriptor) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_1b_3 x0.val x1.val x2.val, (@total_spec_to_descriptor_1b_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_to_descriptor_1c_3 (x0 : Clean .t_out) (x1 : Clean .t_object_loc) (x2 : Clean .t_descriptor) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_1c_3 x0.val x1.val x2.val, (@total_spec_to_descriptor_1c_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_to_descriptor_2a_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_descriptor) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_2a_2 x0.val x1.val, (@total_spec_to_descriptor_2a_2 x0.val x1.val x0.property x1.property).2⟩
def spec_to_descriptor_2b_3 (x0 : Clean .t_out) (x1 : Clean .t_object_loc) (x2 : Clean .t_descriptor) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_2b_3 x0.val x1.val x2.val, (@total_spec_to_descriptor_2b_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_to_descriptor_2c_3 (x0 : Clean .t_out) (x1 : Clean .t_object_loc) (x2 : Clean .t_descriptor) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_2c_3 x0.val x1.val x2.val, (@total_spec_to_descriptor_2c_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_to_descriptor_3a_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_descriptor) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_3a_2 x0.val x1.val, (@total_spec_to_descriptor_3a_2 x0.val x1.val x0.property x1.property).2⟩
def spec_to_descriptor_3b_3 (x0 : Clean .t_out) (x1 : Clean .t_object_loc) (x2 : Clean .t_descriptor) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_3b_3 x0.val x1.val x2.val, (@total_spec_to_descriptor_3b_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_to_descriptor_3c_3 (x0 : Clean .t_out) (x1 : Clean .t_object_loc) (x2 : Clean .t_descriptor) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_3c_3 x0.val x1.val x2.val, (@total_spec_to_descriptor_3c_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_to_descriptor_4a_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_descriptor) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_4a_2 x0.val x1.val, (@total_spec_to_descriptor_4a_2 x0.val x1.val x0.property x1.property).2⟩
def spec_to_descriptor_4b_3 (x0 : Clean .t_out) (x1 : Clean .t_object_loc) (x2 : Clean .t_descriptor) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_4b_3 x0.val x1.val x2.val, (@total_spec_to_descriptor_4b_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_to_descriptor_4c_3 (x0 : Clean .t_out) (x1 : Clean .t_object_loc) (x2 : Clean .t_descriptor) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_4c_3 x0.val x1.val x2.val, (@total_spec_to_descriptor_4c_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_to_descriptor_5a_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_descriptor) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_5a_2 x0.val x1.val, (@total_spec_to_descriptor_5a_2 x0.val x1.val x0.property x1.property).2⟩
def spec_to_descriptor_5b_3 (x0 : Clean .t_out) (x1 : Clean .t_object_loc) (x2 : Clean .t_descriptor) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_5b_3 x0.val x1.val x2.val, (@total_spec_to_descriptor_5b_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_to_descriptor_5c_3 (x0 : Clean .t_out) (x1 : Clean .t_object_loc) (x2 : Clean .t_descriptor) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_5c_3 x0.val x1.val x2.val, (@total_spec_to_descriptor_5c_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_to_descriptor_6a_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_descriptor) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_6a_2 x0.val x1.val, (@total_spec_to_descriptor_6a_2 x0.val x1.val x0.property x1.property).2⟩
def spec_to_descriptor_6b_3 (x0 : Clean .t_out) (x1 : Clean .t_object_loc) (x2 : Clean .t_descriptor) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_6b_3 x0.val x1.val x2.val, (@total_spec_to_descriptor_6b_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_to_descriptor_6c_3 (x0 : Clean .t_out) (x1 : Clean .t_object_loc) (x2 : Clean .t_descriptor) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_6c_3 x0.val x1.val x2.val, (@total_spec_to_descriptor_6c_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def spec_to_descriptor_7_2 (x0 : Clean .t_object_loc) (x1 : Clean .t_descriptor) : Clean (.request .t_descriptor) :=
  ⟨@F.spec_to_descriptor_7_2 x0.val x1.val, (@total_spec_to_descriptor_7_2 x0.val x1.val x0.property x1.property).2⟩
def spec_to_int32_0 : Clean .t_specfn :=
  ⟨@F.spec_to_int32_0, (@total_spec_to_int32_0).2⟩
def spec_to_int32_1 (x0 : Clean .t_value) : Clean (.request .t_int) :=
  ⟨@F.spec_to_int32_1 x0.val, (@total_spec_to_int32_1 x0.val x0.property).2⟩
def spec_to_int32_1_1 (x0 : Clean .t_out) : Clean (.request .t_int) :=
  ⟨@F.spec_to_int32_1_1 x0.val, (@total_spec_to_int32_1_1 x0.val x0.property).2⟩
def spec_to_integer_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_to_integer_1 x0.val, (@total_spec_to_integer_1 x0.val x0.property).2⟩
def spec_to_integer_1_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_to_integer_1_1 x0.val, (@total_spec_to_integer_1_1 x0.val x0.property).2⟩
def spec_to_number_0 : Clean .t_conv :=
  ⟨@F.spec_to_number_0, (@total_spec_to_number_0).2⟩
def spec_to_number_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_to_number_1 x0.val, (@total_spec_to_number_1 x0.val x0.property).2⟩
def spec_to_number_1_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_to_number_1_1 x0.val, (@total_spec_to_number_1_1 x0.val x0.property).2⟩
def spec_to_object_0 : Clean .t_conv :=
  ⟨@F.spec_to_object_0, (@total_spec_to_object_0).2⟩
def spec_to_object_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_to_object_1 x0.val, (@total_spec_to_object_1 x0.val x0.property).2⟩
def spec_to_primitive_2 (x0 : Clean .t_value) (x1 : Clean (.opt .t_preftype)) : Clean .t_ext_expr :=
  ⟨@F.spec_to_primitive_2 x0.val x1.val, (@total_spec_to_primitive_2 x0.val x1.val x0.property x1.property).2⟩
def spec_to_primitive_auto_0 : Clean .t_conv :=
  ⟨@F.spec_to_primitive_auto_0, (@total_spec_to_primitive_auto_0).2⟩
def spec_to_string_1 (x0 : Clean .t_value) : Clean .t_ext_expr :=
  ⟨@F.spec_to_string_1 x0.val, (@total_spec_to_string_1 x0.val x0.property).2⟩
def spec_to_string_1_1 (x0 : Clean .t_out) : Clean .t_ext_expr :=
  ⟨@F.spec_to_string_1_1 x0.val, (@total_spec_to_string_1_1 x0.val x0.property).2⟩
def spec_to_uint32_0 : Clean .t_specfn :=
  ⟨@F.spec_to_uint32_0, (@total_spec_to_uint32_0).2⟩
def spec_to_uint32_1 (x0 : Clean .t_value) : Clean (.request .t_int) :=
  ⟨@F.spec_to_uint32_1 x0.val, (@total_spec_to_uint32_1 x0.val x0.property).2⟩
def spec_to_uint32_1_1 (x0 : Clean .t_out) : Clean (.request .t_int) :=
  ⟨@F.spec_to_uint32_1_1 x0.val, (@total_spec_to_uint32_1_1 x0.val x0.property).2⟩
def stat_block_1 (x0 : Clean (.seq .t_stat)) : Clean .t_stat :=
  ⟨@F.stat_block_1 x0.val, (@total_stat_block_1 x0.val x0.property).2⟩
def stat_block_1_2 (x0 : Clean .t_out) (x1 : Clean .t_stat) : Clean .t_ext_stat :=
  ⟨@F.stat_block_1_2 x0.val x1.val, (@total_stat_block_1_2 x0.val x1.val x0.property x1.property).2⟩
def stat_block_2_2 (x0 : Clean .t_resvalue) (x1 : Clean .t_out) : Clean .t_ext_stat :=
  ⟨@F.stat_block_2_2 x0.val x1.val, (@total_stat_block_2_2 x0.val x1.val x0.property x1.property).2⟩
def stat_break_1 (x0 : Clean .t_label) : Clean .t_stat :=
  ⟨@F.stat_break_1 x0.val, (@total_stat_break_1 x0.val x0.property).2⟩
def stat_continue_1 (x0 : Clean .t_label) : Clean .t_stat :=
  ⟨@F.stat_continue_1 x0.val, (@total_stat_continue_1 x0.val x0.property).2⟩
def stat_debugger_0 : Clean .t_stat :=
  ⟨@F.stat_debugger_0, (@total_stat_debugger_0).2⟩
def stat_do_while_3 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_stat) (x2 : Clean .t_expr) : Clean .t_stat :=
  ⟨@F.stat_do_while_3 x0.val x1.val x2.val, (@total_stat_do_while_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def stat_do_while_1_4 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_stat) (x2 : Clean .t_expr) (x3 : Clean .t_resvalue) : Clean .t_ext_stat :=
  ⟨@F.stat_do_while_1_4 x0.val x1.val x2.val x3.val, (@total_stat_do_while_1_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def stat_do_while_2_5 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_stat) (x2 : Clean .t_expr) (x3 : Clean .t_resvalue) (x4 : Clean .t_out) : Clean .t_ext_stat :=
  ⟨@F.stat_do_while_2_5 x0.val x1.val x2.val x3.val x4.val, (@total_stat_do_while_2_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def stat_do_while_3_5 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_stat) (x2 : Clean .t_expr) (x3 : Clean .t_resvalue) (x4 : Clean .t_res) : Clean .t_ext_stat :=
  ⟨@F.stat_do_while_3_5 x0.val x1.val x2.val x3.val x4.val, (@total_stat_do_while_3_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def stat_do_while_4_5 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_stat) (x2 : Clean .t_expr) (x3 : Clean .t_resvalue) (x4 : Clean .t_res) : Clean .t_ext_stat :=
  ⟨@F.stat_do_while_4_5 x0.val x1.val x2.val x3.val x4.val, (@total_stat_do_while_4_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def stat_do_while_5_5 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_stat) (x2 : Clean .t_expr) (x3 : Clean .t_resvalue) (x4 : Clean .t_res) : Clean .t_ext_stat :=
  ⟨@F.stat_do_while_5_5 x0.val x1.val x2.val x3.val x4.val, (@total_stat_do_while_5_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def stat_do_while_6_4 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_stat) (x2 : Clean .t_expr) (x3 : Clean .t_resvalue) : Clean .t_ext_stat :=
  ⟨@F.stat_do_while_6_4 x0.val x1.val x2.val x3.val, (@total_stat_do_while_6_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def stat_do_while_7_5 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_stat) (x2 : Clean .t_expr) (x3 : Clean .t_resvalue) (x4 : Clean (.reply .t_value)) : Clean .t_ext_stat :=
  ⟨@F.stat_do_while_7_5 x0.val x1.val x2.val x3.val x4.val, (@total_stat_do_while_7_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def stat_expr_1 (x0 : Clean .t_expr) : Clean .t_stat :=
  ⟨@F.stat_expr_1 x0.val, (@total_stat_expr_1 x0.val x0.property).2⟩
def stat_expr_1_1 (x0 : Clean (.reply .t_value)) : Clean .t_ext_stat :=
  ⟨@F.stat_expr_1_1 x0.val, (@total_stat_expr_1_1 x0.val x0.property).2⟩
def stat_for_5 (x0 : Clean (.seq .t_label)) (x1 : Clean (.opt .t_expr)) (x2 : Clean (.opt .t_expr)) (x3 : Clean (.opt .t_expr)) (x4 : Clean .t_stat) : Clean .t_stat :=
  ⟨@F.stat_for_5 x0.val x1.val x2.val x3.val x4.val, (@total_stat_for_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def stat_for_1_5 (x0 : Clean (.seq .t_label)) (x1 : Clean (.reply .t_value)) (x2 : Clean (.opt .t_expr)) (x3 : Clean (.opt .t_expr)) (x4 : Clean .t_stat) : Clean .t_ext_stat :=
  ⟨@F.stat_for_1_5 x0.val x1.val x2.val x3.val x4.val, (@total_stat_for_1_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def stat_for_2_5 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_resvalue) (x2 : Clean (.opt .t_expr)) (x3 : Clean (.opt .t_expr)) (x4 : Clean .t_stat) : Clean .t_ext_stat :=
  ⟨@F.stat_for_2_5 x0.val x1.val x2.val x3.val x4.val, (@total_stat_for_2_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def stat_for_3_6 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_resvalue) (x2 : Clean .t_expr) (x3 : Clean (.reply .t_value)) (x4 : Clean (.opt .t_expr)) (x5 : Clean .t_stat) : Clean .t_ext_stat :=
  ⟨@F.stat_for_3_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_stat_for_3_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def stat_for_4_5 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_resvalue) (x2 : Clean (.opt .t_expr)) (x3 : Clean (.opt .t_expr)) (x4 : Clean .t_stat) : Clean .t_ext_stat :=
  ⟨@F.stat_for_4_5 x0.val x1.val x2.val x3.val x4.val, (@total_stat_for_4_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def stat_for_5_6 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_resvalue) (x2 : Clean (.opt .t_expr)) (x3 : Clean .t_out) (x4 : Clean (.opt .t_expr)) (x5 : Clean .t_stat) : Clean .t_ext_stat :=
  ⟨@F.stat_for_5_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_stat_for_5_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def stat_for_6_6 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_resvalue) (x2 : Clean (.opt .t_expr)) (x3 : Clean (.opt .t_expr)) (x4 : Clean .t_stat) (x5 : Clean .t_res) : Clean .t_ext_stat :=
  ⟨@F.stat_for_6_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_stat_for_6_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def stat_for_7_6 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_resvalue) (x2 : Clean (.opt .t_expr)) (x3 : Clean (.opt .t_expr)) (x4 : Clean .t_stat) (x5 : Clean .t_res) : Clean .t_ext_stat :=
  ⟨@F.stat_for_7_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_stat_for_7_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def stat_for_8_5 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_resvalue) (x2 : Clean (.opt .t_expr)) (x3 : Clean (.opt .t_expr)) (x4 : Clean .t_stat) : Clean .t_ext_stat :=
  ⟨@F.stat_for_8_5 x0.val x1.val x2.val x3.val x4.val, (@total_stat_for_8_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def stat_for_9_6 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_resvalue) (x2 : Clean (.opt .t_expr)) (x3 : Clean .t_expr) (x4 : Clean (.reply .t_value)) (x5 : Clean .t_stat) : Clean .t_ext_stat :=
  ⟨@F.stat_for_9_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_stat_for_9_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def stat_for_var_5 (x0 : Clean (.seq .t_label)) (x1 : Clean (.seq (.pair .t_string (.opt .t_expr)))) (x2 : Clean (.opt .t_expr)) (x3 : Clean (.opt .t_expr)) (x4 : Clean .t_stat) : Clean .t_stat :=
  ⟨@F.stat_for_var_5 x0.val x1.val x2.val x3.val x4.val, (@total_stat_for_var_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def stat_for_var_1_5 (x0 : Clean .t_out) (x1 : Clean (.seq .t_label)) (x2 : Clean (.opt .t_expr)) (x3 : Clean (.opt .t_expr)) (x4 : Clean .t_stat) : Clean .t_ext_stat :=
  ⟨@F.stat_for_var_1_5 x0.val x1.val x2.val x3.val x4.val, (@total_stat_for_var_1_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def stat_if_3 (x0 : Clean .t_expr) (x1 : Clean .t_stat) (x2 : Clean (.opt .t_stat)) : Clean .t_stat :=
  ⟨@F.stat_if_3 x0.val x1.val x2.val, (@total_stat_if_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def stat_if_1_3 (x0 : Clean (.reply .t_value)) (x1 : Clean .t_stat) (x2 : Clean (.opt .t_stat)) : Clean .t_ext_stat :=
  ⟨@F.stat_if_1_3 x0.val x1.val x2.val, (@total_stat_if_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def stat_label_2 (x0 : Clean .t_string) (x1 : Clean .t_stat) : Clean .t_stat :=
  ⟨@F.stat_label_2 x0.val x1.val, (@total_stat_label_2 x0.val x1.val x0.property x1.property).2⟩
def stat_label_1_2 (x0 : Clean .t_label) (x1 : Clean .t_out) : Clean .t_ext_stat :=
  ⟨@F.stat_label_1_2 x0.val x1.val, (@total_stat_label_1_2 x0.val x1.val x0.property x1.property).2⟩
def stat_return_1 (x0 : Clean (.opt .t_expr)) : Clean .t_stat :=
  ⟨@F.stat_return_1 x0.val, (@total_stat_return_1 x0.val x0.property).2⟩
def stat_return_1_1 (x0 : Clean (.reply .t_value)) : Clean .t_ext_stat :=
  ⟨@F.stat_return_1_1 x0.val, (@total_stat_return_1_1 x0.val x0.property).2⟩
def stat_switch_3 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_expr) (x2 : Clean .t_switchbody) : Clean .t_stat :=
  ⟨@F.stat_switch_3 x0.val x1.val x2.val, (@total_stat_switch_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def stat_switch_1_3 (x0 : Clean (.reply .t_value)) (x1 : Clean (.seq .t_label)) (x2 : Clean .t_switchbody) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_1_3 x0.val x1.val x2.val, (@total_stat_switch_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def stat_switch_2_2 (x0 : Clean .t_out) (x1 : Clean (.seq .t_label)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_2_2 x0.val x1.val, (@total_stat_switch_2_2 x0.val x1.val x0.property x1.property).2⟩
def stat_switch_default_5_4 (x0 : Clean .t_value) (x1 : Clean .t_resvalue) (x2 : Clean (.seq .t_stat)) (x3 : Clean (.seq .t_switchclause)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_default_5_4 x0.val x1.val x2.val x3.val, (@total_stat_switch_default_5_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def stat_switch_default_6_2 (x0 : Clean .t_out) (x1 : Clean (.seq .t_switchclause)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_default_6_2 x0.val x1.val, (@total_stat_switch_default_6_2 x0.val x1.val x0.property x1.property).2⟩
def stat_switch_default_7_2 (x0 : Clean .t_resvalue) (x1 : Clean (.seq .t_switchclause)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_default_7_2 x0.val x1.val, (@total_stat_switch_default_7_2 x0.val x1.val x0.property x1.property).2⟩
def stat_switch_default_8_3 (x0 : Clean .t_resvalue) (x1 : Clean .t_out) (x2 : Clean (.seq .t_switchclause)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_default_8_3 x0.val x1.val x2.val, (@total_stat_switch_default_8_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def stat_switch_default_A_1_6 (x0 : Clean .t_bool) (x1 : Clean .t_value) (x2 : Clean .t_resvalue) (x3 : Clean (.seq .t_switchclause)) (x4 : Clean (.seq .t_stat)) (x5 : Clean (.seq .t_switchclause)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_default_A_1_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_stat_switch_default_A_1_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def stat_switch_default_A_2_7 (x0 : Clean (.reply .t_value)) (x1 : Clean .t_value) (x2 : Clean .t_resvalue) (x3 : Clean (.seq .t_stat)) (x4 : Clean (.seq .t_switchclause)) (x5 : Clean (.seq .t_stat)) (x6 : Clean (.seq .t_switchclause)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_default_A_2_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val, (@total_stat_switch_default_A_2_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property).2⟩
def stat_switch_default_A_3_7 (x0 : Clean .t_bool) (x1 : Clean .t_value) (x2 : Clean .t_resvalue) (x3 : Clean (.seq .t_stat)) (x4 : Clean (.seq .t_switchclause)) (x5 : Clean (.seq .t_stat)) (x6 : Clean (.seq .t_switchclause)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_default_A_3_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val, (@total_stat_switch_default_A_3_7 x0.val x1.val x2.val x3.val x4.val x5.val x6.val x0.property x1.property x2.property x3.property x4.property x5.property x6.property).2⟩
def stat_switch_default_A_4_6 (x0 : Clean .t_resvalue) (x1 : Clean .t_value) (x2 : Clean (.seq .t_stat)) (x3 : Clean (.seq .t_switchclause)) (x4 : Clean (.seq .t_stat)) (x5 : Clean (.seq .t_switchclause)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_default_A_4_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_stat_switch_default_A_4_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def stat_switch_default_A_5_6 (x0 : Clean .t_resvalue) (x1 : Clean .t_out) (x2 : Clean .t_value) (x3 : Clean (.seq .t_switchclause)) (x4 : Clean (.seq .t_stat)) (x5 : Clean (.seq .t_switchclause)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_default_A_5_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_stat_switch_default_A_5_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def stat_switch_default_B_1_4 (x0 : Clean .t_value) (x1 : Clean .t_resvalue) (x2 : Clean (.seq .t_stat)) (x3 : Clean (.seq .t_switchclause)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_default_B_1_4 x0.val x1.val x2.val x3.val, (@total_stat_switch_default_B_1_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def stat_switch_default_B_2_6 (x0 : Clean (.reply .t_value)) (x1 : Clean .t_value) (x2 : Clean .t_resvalue) (x3 : Clean (.seq .t_stat)) (x4 : Clean (.seq .t_stat)) (x5 : Clean (.seq .t_switchclause)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_default_B_2_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_stat_switch_default_B_2_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def stat_switch_default_B_3_6 (x0 : Clean .t_bool) (x1 : Clean .t_value) (x2 : Clean .t_resvalue) (x3 : Clean (.seq .t_stat)) (x4 : Clean (.seq .t_stat)) (x5 : Clean (.seq .t_switchclause)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_default_B_3_6 x0.val x1.val x2.val x3.val x4.val x5.val, (@total_stat_switch_default_B_3_6 x0.val x1.val x2.val x3.val x4.val x5.val x0.property x1.property x2.property x3.property x4.property x5.property).2⟩
def stat_switch_default_B_4_3 (x0 : Clean .t_out) (x1 : Clean (.seq .t_stat)) (x2 : Clean (.seq .t_switchclause)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_default_B_4_3 x0.val x1.val x2.val, (@total_stat_switch_default_B_4_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def stat_switch_nodefault_1_3 (x0 : Clean .t_value) (x1 : Clean .t_resvalue) (x2 : Clean (.seq .t_switchclause)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_nodefault_1_3 x0.val x1.val x2.val, (@total_stat_switch_nodefault_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def stat_switch_nodefault_2_5 (x0 : Clean (.reply .t_value)) (x1 : Clean .t_value) (x2 : Clean .t_resvalue) (x3 : Clean (.seq .t_stat)) (x4 : Clean (.seq .t_switchclause)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_nodefault_2_5 x0.val x1.val x2.val x3.val x4.val, (@total_stat_switch_nodefault_2_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def stat_switch_nodefault_3_5 (x0 : Clean .t_bool) (x1 : Clean .t_value) (x2 : Clean .t_resvalue) (x3 : Clean (.seq .t_stat)) (x4 : Clean (.seq .t_switchclause)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_nodefault_3_5 x0.val x1.val x2.val x3.val x4.val, (@total_stat_switch_nodefault_3_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def stat_switch_nodefault_4_2 (x0 : Clean .t_out) (x1 : Clean (.seq .t_switchclause)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_nodefault_4_2 x0.val x1.val, (@total_stat_switch_nodefault_4_2 x0.val x1.val x0.property x1.property).2⟩
def stat_switch_nodefault_5_2 (x0 : Clean .t_resvalue) (x1 : Clean (.seq .t_switchclause)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_nodefault_5_2 x0.val x1.val, (@total_stat_switch_nodefault_5_2 x0.val x1.val x0.property x1.property).2⟩
def stat_switch_nodefault_6_3 (x0 : Clean .t_resvalue) (x1 : Clean .t_out) (x2 : Clean (.seq .t_switchclause)) : Clean .t_ext_stat :=
  ⟨@F.stat_switch_nodefault_6_3 x0.val x1.val x2.val, (@total_stat_switch_nodefault_6_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def stat_throw_1 (x0 : Clean .t_expr) : Clean .t_stat :=
  ⟨@F.stat_throw_1 x0.val, (@total_stat_throw_1 x0.val x0.property).2⟩
def stat_throw_1_1 (x0 : Clean (.reply .t_value)) : Clean .t_ext_stat :=
  ⟨@F.stat_throw_1_1 x0.val, (@total_stat_throw_1_1 x0.val x0.property).2⟩
def stat_try_3 (x0 : Clean .t_stat) (x1 : Clean (.opt (.pair .t_string .t_stat))) (x2 : Clean (.opt .t_stat)) : Clean .t_stat :=
  ⟨@F.stat_try_3 x0.val x1.val x2.val, (@total_stat_try_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def stat_try_1_3 (x0 : Clean .t_out) (x1 : Clean (.opt (.pair .t_string .t_stat))) (x2 : Clean (.opt .t_stat)) : Clean .t_ext_stat :=
  ⟨@F.stat_try_1_3 x0.val x1.val x2.val, (@total_stat_try_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def stat_try_2_4 (x0 : Clean .t_out) (x1 : Clean (.seq .t_env_loc)) (x2 : Clean .t_stat) (x3 : Clean (.opt .t_stat)) : Clean .t_ext_stat :=
  ⟨@F.stat_try_2_4 x0.val x1.val x2.val x3.val, (@total_stat_try_2_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def stat_try_3_2 (x0 : Clean .t_out) (x1 : Clean (.opt .t_stat)) : Clean .t_ext_stat :=
  ⟨@F.stat_try_3_2 x0.val x1.val, (@total_stat_try_3_2 x0.val x1.val x0.property x1.property).2⟩
def stat_try_4_2 (x0 : Clean .t_res) (x1 : Clean (.opt .t_stat)) : Clean .t_ext_stat :=
  ⟨@F.stat_try_4_2 x0.val x1.val, (@total_stat_try_4_2 x0.val x1.val x0.property x1.property).2⟩
def stat_try_5_2 (x0 : Clean .t_res) (x1 : Clean .t_out) : Clean .t_ext_stat :=
  ⟨@F.stat_try_5_2 x0.val x1.val, (@total_stat_try_5_2 x0.val x1.val x0.property x1.property).2⟩
def stat_var_decl_1 (x0 : Clean (.seq (.pair .t_string (.opt .t_expr)))) : Clean .t_stat :=
  ⟨@F.stat_var_decl_1 x0.val, (@total_stat_var_decl_1 x0.val x0.property).2⟩
def stat_var_decl_1_2 (x0 : Clean .t_out) (x1 : Clean (.seq (.pair .t_string (.opt .t_expr)))) : Clean .t_ext_stat :=
  ⟨@F.stat_var_decl_1_2 x0.val x1.val, (@total_stat_var_decl_1_2 x0.val x1.val x0.property x1.property).2⟩
def stat_var_decl_item_1 (x0 : Clean (.pair .t_string (.opt .t_expr))) : Clean .t_ext_stat :=
  ⟨@F.stat_var_decl_item_1 x0.val, (@total_stat_var_decl_item_1 x0.val x0.property).2⟩
def stat_var_decl_item_1_3 (x0 : Clean .t_string) (x1 : Clean (.reply .t_ref)) (x2 : Clean .t_expr) : Clean .t_ext_stat :=
  ⟨@F.stat_var_decl_item_1_3 x0.val x1.val x2.val, (@total_stat_var_decl_item_1_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def stat_var_decl_item_2_3 (x0 : Clean .t_string) (x1 : Clean .t_ref) (x2 : Clean (.reply .t_value)) : Clean .t_ext_stat :=
  ⟨@F.stat_var_decl_item_2_3 x0.val x1.val x2.val, (@total_stat_var_decl_item_2_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def stat_var_decl_item_3_2 (x0 : Clean .t_string) (x1 : Clean .t_out) : Clean .t_ext_stat :=
  ⟨@F.stat_var_decl_item_3_2 x0.val x1.val, (@total_stat_var_decl_item_3_2 x0.val x1.val x0.property x1.property).2⟩
def stat_while_3 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_expr) (x2 : Clean .t_stat) : Clean .t_stat :=
  ⟨@F.stat_while_3 x0.val x1.val x2.val, (@total_stat_while_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def stat_while_1_4 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_expr) (x2 : Clean .t_stat) (x3 : Clean .t_resvalue) : Clean .t_ext_stat :=
  ⟨@F.stat_while_1_4 x0.val x1.val x2.val x3.val, (@total_stat_while_1_4 x0.val x1.val x2.val x3.val x0.property x1.property x2.property x3.property).2⟩
def stat_while_2_5 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_expr) (x2 : Clean .t_stat) (x3 : Clean .t_resvalue) (x4 : Clean (.reply .t_value)) : Clean .t_ext_stat :=
  ⟨@F.stat_while_2_5 x0.val x1.val x2.val x3.val x4.val, (@total_stat_while_2_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def stat_while_3_5 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_expr) (x2 : Clean .t_stat) (x3 : Clean .t_resvalue) (x4 : Clean .t_out) : Clean .t_ext_stat :=
  ⟨@F.stat_while_3_5 x0.val x1.val x2.val x3.val x4.val, (@total_stat_while_3_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def stat_while_4_5 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_expr) (x2 : Clean .t_stat) (x3 : Clean .t_resvalue) (x4 : Clean .t_res) : Clean .t_ext_stat :=
  ⟨@F.stat_while_4_5 x0.val x1.val x2.val x3.val x4.val, (@total_stat_while_4_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def stat_while_5_5 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_expr) (x2 : Clean .t_stat) (x3 : Clean .t_resvalue) (x4 : Clean .t_res) : Clean .t_ext_stat :=
  ⟨@F.stat_while_5_5 x0.val x1.val x2.val x3.val x4.val, (@total_stat_while_5_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def stat_while_6_5 (x0 : Clean (.seq .t_label)) (x1 : Clean .t_expr) (x2 : Clean .t_stat) (x3 : Clean .t_resvalue) (x4 : Clean .t_res) : Clean .t_ext_stat :=
  ⟨@F.stat_while_6_5 x0.val x1.val x2.val x3.val x4.val, (@total_stat_while_6_5 x0.val x1.val x2.val x3.val x4.val x0.property x1.property x2.property x3.property x4.property).2⟩
def stat_with_2 (x0 : Clean .t_expr) (x1 : Clean .t_stat) : Clean .t_stat :=
  ⟨@F.stat_with_2 x0.val x1.val, (@total_stat_with_2 x0.val x1.val x0.property x1.property).2⟩
def stat_with_1_2 (x0 : Clean .t_stat) (x1 : Clean (.reply .t_value)) : Clean .t_ext_stat :=
  ⟨@F.stat_with_1_2 x0.val x1.val, (@total_stat_with_1_2 x0.val x1.val x0.property x1.property).2⟩
def switchbody_nodefault_1 (x0 : Clean (.seq .t_switchclause)) : Clean .t_switchbody :=
  ⟨@F.switchbody_nodefault_1 x0.val, (@total_switchbody_nodefault_1 x0.val x0.property).2⟩
def switchbody_withdefault_3 (x0 : Clean (.seq .t_switchclause)) (x1 : Clean (.seq .t_stat)) (x2 : Clean (.seq .t_switchclause)) : Clean .t_switchbody :=
  ⟨@F.switchbody_withdefault_3 x0.val x1.val x2.val, (@total_switchbody_withdefault_3 x0.val x1.val x2.val x0.property x1.property x2.property).2⟩
def switchclause_intro_2 (x0 : Clean .t_expr) (x1 : Clean (.seq .t_stat)) : Clean .t_switchclause :=
  ⟨@F.switchclause_intro_2 x0.val x1.val, (@total_switchclause_intro_2 x0.val x1.val x0.property x1.property).2⟩
def type_bool_0 : Clean .t_type :=
  ⟨@F.type_bool_0, (@total_type_bool_0).2⟩
def type_null_0 : Clean .t_type :=
  ⟨@F.type_null_0, (@total_type_null_0).2⟩
def type_number_0 : Clean .t_type :=
  ⟨@F.type_number_0, (@total_type_number_0).2⟩
def type_object_0 : Clean .t_type :=
  ⟨@F.type_object_0, (@total_type_object_0).2⟩
def type_string_0 : Clean .t_type :=
  ⟨@F.type_string_0, (@total_type_string_0).2⟩
def type_undef_0 : Clean .t_type :=
  ⟨@F.type_undef_0, (@total_type_undef_0).2⟩
def unary_op_add_0 : Clean .t_unary_op :=
  ⟨@F.unary_op_add_0, (@total_unary_op_add_0).2⟩
def unary_op_bitwise_not_0 : Clean .t_unary_op :=
  ⟨@F.unary_op_bitwise_not_0, (@total_unary_op_bitwise_not_0).2⟩
def unary_op_delete_0 : Clean .t_unary_op :=
  ⟨@F.unary_op_delete_0, (@total_unary_op_delete_0).2⟩
def unary_op_neg_0 : Clean .t_unary_op :=
  ⟨@F.unary_op_neg_0, (@total_unary_op_neg_0).2⟩
def unary_op_not_0 : Clean .t_unary_op :=
  ⟨@F.unary_op_not_0, (@total_unary_op_not_0).2⟩
def unary_op_typeof_0 : Clean .t_unary_op :=
  ⟨@F.unary_op_typeof_0, (@total_unary_op_typeof_0).2⟩
def unary_op_void_0 : Clean .t_unary_op :=
  ⟨@F.unary_op_void_0, (@total_unary_op_void_0).2⟩
def value_object_1 (x0 : Clean .t_object_loc) : Clean .t_value :=
  ⟨@F.value_object_1 x0.val, (@total_value_object_1 x0.val x0.property).2⟩
def value_prim_1 (x0 : Clean .t_prim) : Clean .t_value :=
  ⟨@F.value_prim_1 x0.val, (@total_value_prim_1 x0.val x0.property).2⟩
def apply_2 (x0 : Clean .t_unary) (x1 : Clean .t_number) (u1 : Number) (e1 : x1.val.val = num u1) (key : String) (e0 : x0.val.val = atom key) (hk : key ∈ ["add_one","sub_one"]) : Clean .t_number :=
  ⟨@F.apply_2 x0.val x1.val, (@total_apply_2 x0.val x1.val x0.property x1.property u1 e1 key e0 hk).2⟩
def apply_3 (x0 : Clean .t_math) (x1 : Clean .t_number) (x2 : Clean .t_number) (u1 : Number) (e1 : x1.val.val = num u1) (u2 : Number) (e2 : x2.val.val = num u2) (hk : x0.val.val.tag ∈ "JsNumber.add" :: maths) : Clean .t_number :=
  ⟨@F.apply_3 x0.val x1.val x2.val, (@total_apply_3 x0.val x1.val x2.val x0.property x1.property x2.property u1 e1 u2 e2 hk).2⟩
def alt0 (x0 : Clean .t_conv) (x1 : Clean .t_value) (u1 : Objects.Value) (e1 : x1.val.val = .val u1) (key : String) (e0 : x0.val.val = atom key) (hk : key ∈ unaryFns) : Clean .t_ext_expr :=
  ⟨@F.alt0 x0.val x1.val, (@total_alt0 x0.val x1.val x0.property x1.property u1 e1 key e0 hk).2⟩
def alt1 (x0 : Clean .t_specfn) (x1 : Clean .t_value) (u1 : Objects.Value) (e1 : x1.val.val = .val u1) (key : String) (e0 : x0.val.val = atom key) (hk : key ∈ unaryFns) : Clean (.request .t_int) :=
  ⟨@F.alt1 x0.val x1.val, (@total_alt1 x0.val x1.val x0.property x1.property u1 e1 key e0 hk).2⟩
def alt2 (x0 : Clean .t_bits) (x1 : Clean .t_int) (x2 : Clean .t_int) (u1 : Int) (e1 : x1.val.val = .z u1) (u2 : Int) (e2 : x2.val.val = .z u2) (hk : x0.val.val.tag ∈ bitFns ++ shifts) : Clean .t_int :=
  ⟨@F.alt2 x0.val x1.val x2.val, (@total_alt2 x0.val x1.val x2.val x0.property x1.property x2.property u1 e1 u2 e2 hk).2⟩
def alt3 (x0 : Clean .t_string) (x1 : Clean .t_string) (u0 : List Nat) (e0 : x0.val.val = units u0) (u1 : List Nat) (e1 : x1.val.val = units u1) : Clean .t_string :=
  ⟨@F.alt3 x0.val x1.val, (@total_alt3 x0.val x1.val x0.property x1.property u0 e0 u1 e1).2⟩
end Checked
end JsProof.JSCert.Typed.Total

