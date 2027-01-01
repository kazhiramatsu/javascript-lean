import JSiteRejected

namespace JsProof.JSCert.Typed.Rejected
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem reject_0001 : ∃ v3 : E .t_out, v3.val.ok = false ∧ (@F.Some_1 .t_out v3).val = .fault "Some" ∧ ¬ Safe (@F.Some_1 .t_out v3) := by
  obtain ⟨v3,bad⟩ := outcome
  exact ⟨v3,bad,rejected (@F.Some_1 .t_out v3) "Some" (failed "Some" [v3.val] (head bad))⟩

theorem reject_0002 (v8 : E (.seq .t_env_loc)) : ∃ v2 : E .t_state, v2.val.ok = false ∧ (@F.sym42 (.seq .t_env_loc) .t_state v8 v2).val = .fault "," ∧ ¬ Safe (@F.sym42 (.seq .t_env_loc) .t_state v8 v2) := by
  obtain ⟨v2,bad⟩ := state
  exact ⟨v2,bad,rejected (@F.sym42 (.seq .t_env_loc) .t_state v8 v2) "," (failed "," [v8.val,v2.val] (later (head bad)))⟩

theorem reject_0003 (v5 : E .t_label) : ∃ v4 : E .t_resvalue, v4.val.ok = false ∧ (@F.res_intro_3 (@F.restype_break_0) v4 v5).val = .fault "res_intro" ∧ ¬ Safe (@F.res_intro_3 (@F.restype_break_0) v4 v5) := by
  obtain ⟨v4,bad⟩ := resultValue
  exact ⟨v4,bad,rejected (@F.res_intro_3 (@F.restype_break_0) v4 v5) "res_intro" (failed "res_intro" [(@F.restype_break_0).val,v4.val,v5.val] (later (head bad)))⟩

theorem reject_0004 (v6 : E (.seq .t_env_loc)) : ∃ v3 : E .t_state, v3.val.ok = false ∧ (@F.sym42 (.seq .t_env_loc) .t_state v6 v3).val = .fault "," ∧ ¬ Safe (@F.sym42 (.seq .t_env_loc) .t_state v6 v3) := by
  obtain ⟨v3,bad⟩ := state
  exact ⟨v3,bad,rejected (@F.sym42 (.seq .t_env_loc) .t_state v6 v3) "," (failed "," [v6.val,v3.val] (later (head bad)))⟩

theorem reject_0005 (v8 : E .t_env_loc) : ∃ v7 : E (.seq .t_env_loc), v7.val.ok = false ∧ (@F.sym47 .t_env_loc v8 v7).val = .fault "::" ∧ ¬ Safe (@F.sym47 .t_env_loc v8 v7) := by
  obtain ⟨v7,bad⟩ := scopeChain
  exact ⟨v7,bad,rejected (@F.sym47 .t_env_loc v8 v7) "::" (failed "::" [v8.val,v7.val] (later (head bad)))⟩

theorem reject_0006 : ∃ v0 : E .t_value, v0.val.ok = false ∧ (@F.resvalue_value_1 v0).val = .fault "resvalue_value" ∧ ¬ Safe (@F.resvalue_value_1 v0) := by
  obtain ⟨v0,bad⟩ := value
  exact ⟨v0,bad,rejected (@F.resvalue_value_1 v0) "resvalue_value" (failed "resvalue_value" [v0.val] (head bad))⟩

theorem reject_0007 (v6 : E (.seq (.opt .t_expr))) : ∃ v5 : E (.seq (.opt .t_expr)), v5.val.ok = false ∧ (@F.LibList_append_2 (.opt .t_expr) v5 v6).val = .fault "LibList.append" ∧ ¬ Safe (@F.LibList_append_2 (.opt .t_expr) v5 v6) := by
  obtain ⟨v5,bad⟩ := (singleton (optional expr))
  exact ⟨v5,bad,rejected (@F.LibList_append_2 (.opt .t_expr) v5 v6) "LibList.append" (failed "LibList.append" [v5.val,v6.val] (head bad))⟩

theorem reject_0008 (local1 : E (.seq (.opt .t_expr))) : ∃ local0 : E .t_expr, local0.val.ok = false ∧ (@F.sym38 (.opt .t_expr) local1 (@F.Some_1 .t_expr local0)).val = .fault "&" ∧ ¬ Safe (@F.sym38 (.opt .t_expr) local1 (@F.Some_1 .t_expr local0)) := by
  obtain ⟨local0,bad⟩ := expr
  exact ⟨local0,bad,rejected (@F.sym38 (.opt .t_expr) local1 (@F.Some_1 .t_expr local0)) "&" (failed "&" [local1.val,(@F.Some_1 .t_expr local0).val] (later (head (propagate "Some" [local0.val] (head bad)))))⟩

theorem reject_0009 : ∃ local0 : E .t_expr, local0.val.ok = false ∧ (@F.Some_1 .t_expr local0).val = .fault "Some" ∧ ¬ Safe (@F.Some_1 .t_expr local0) := by
  obtain ⟨local0,bad⟩ := expr
  exact ⟨local0,bad,rejected (@F.Some_1 .t_expr local0) "Some" (failed "Some" [local0.val] (head bad))⟩

theorem reject_0010 (local1 : E (.seq (.opt .t_expr))) : ∃ local0 : E .t_expr, local0.val.ok = false ∧ (@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr local0) local1).val = .fault "::" ∧ ¬ Safe (@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr local0) local1) := by
  obtain ⟨local0,bad⟩ := expr
  exact ⟨local0,bad,rejected (@F.sym47 (.opt .t_expr) (@F.Some_1 .t_expr local0) local1) "::" (failed "::" [(@F.Some_1 .t_expr local0).val,local1.val] (head (propagate "Some" [local0.val] (head bad))))⟩

theorem reject_0011 (v4 : E .t_ref) : ∃ v0 : E .t_value, v0.val.ok = false ∧ (@F.ref_is_value_2 v4 v0).val = .fault "ref_is_value" ∧ ¬ Safe (@F.ref_is_value_2 v4 v0) := by
  obtain ⟨v0,bad⟩ := value
  exact ⟨v0,bad,rejected (@F.ref_is_value_2 v4 v0) "ref_is_value" (failed "ref_is_value" [v4.val,v0.val] (later (head bad)))⟩

theorem reject_0012 (v1 : E .t_state) : ∃ v0 : E (.seq .t_env_loc), v0.val.ok = false ∧ (@F.sym42 (.seq .t_env_loc) .t_state v0 v1).val = .fault "," ∧ ¬ Safe (@F.sym42 (.seq .t_env_loc) .t_state v0 v1) := by
  obtain ⟨v0,bad⟩ := scopeChain
  exact ⟨v0,bad,rejected (@F.sym42 (.seq .t_env_loc) .t_state v0 v1) "," (failed "," [v0.val,v1.val] (head bad))⟩

theorem reject_0013 (v2 : E .t_env_loc) : ∃ v3 : E (.seq .t_env_loc), v3.val.ok = false ∧ (@F.sym47 .t_env_loc v2 v3).val = .fault "::" ∧ ¬ Safe (@F.sym47 .t_env_loc v2 v3) := by
  obtain ⟨v3,bad⟩ := scopeChain
  exact ⟨v3,bad,rejected (@F.sym47 .t_env_loc v2 v3) "::" (failed "::" [v2.val,v3.val] (later (head bad)))⟩

theorem reject_0014 (v1 : E .t_state) (v2 : E .t_env_loc) : ∃ v4 : E .t_env_record, v4.val.ok = false ∧ (@F.env_record_binds_3 v1 v2 v4).val = .fault "env_record_binds" ∧ ¬ Safe (@F.env_record_binds_3 v1 v2 v4) := by
  obtain ⟨v4,bad⟩ := environment
  exact ⟨v4,bad,rejected (@F.env_record_binds_3 v1 v2 v4) "env_record_binds" (failed "env_record_binds" [v1.val,v2.val,v4.val] (later (later (head bad))))⟩

theorem reject_0015 (v4 : E .t_unary_op) (v5 : E .t_unary) : ∃ v6 : E .t_bool, v6.val.ok = false ∧ (@F.prepost_op_3 v4 v5 v6).val = .fault "prepost_op" ∧ ¬ Safe (@F.prepost_op_3 v4 v5 v6) := by
  obtain ⟨v6,bad⟩ := flag
  exact ⟨v6,bad,rejected (@F.prepost_op_3 v4 v5 v6) "prepost_op" (failed "prepost_op" [v4.val,v5.val,v6.val] (later (later (head bad))))⟩

theorem reject_0016 : ∃ v4 : E .t_value, v4.val.ok = false ∧ (@F.ref_base_type_value_1 v4).val = .fault "ref_base_type_value" ∧ ¬ Safe (@F.ref_base_type_value_1 v4) := by
  obtain ⟨v4,bad⟩ := value
  exact ⟨v4,bad,rejected (@F.ref_base_type_value_1 v4) "ref_base_type_value" (failed "ref_base_type_value" [v4.val] (head bad))⟩

theorem reject_0017 (v3 : E .t_binary_op) (v4 : E .t_bits) : ∃ v0 : E .t_bool, v0.val.ok = false ∧ (@F.shift_op_3 v3 v0 v4).val = .fault "shift_op" ∧ ¬ Safe (@F.shift_op_3 v3 v0 v4) := by
  obtain ⟨v0,bad⟩ := flag
  exact ⟨v0,bad,rejected (@F.shift_op_3 v3 v0 v4) "shift_op" (failed "shift_op" [v3.val,v0.val,v4.val] (later (head bad)))⟩

theorem reject_0018 (v4 : E .t_binary_op) (v6 : E .t_bool) : ∃ v5 : E .t_bool, v5.val.ok = false ∧ (@F.inequality_op_3 v4 v5 v6).val = .fault "inequality_op" ∧ ¬ Safe (@F.inequality_op_3 v4 v5 v6) := by
  obtain ⟨v5,bad⟩ := flag
  exact ⟨v5,bad,rejected (@F.inequality_op_3 v4 v5 v6) "inequality_op" (failed "inequality_op" [v4.val,v5.val,v6.val] (later (head bad)))⟩

theorem reject_0019 (v6 : E .t_prim) : ∃ v5 : E .t_prim, v5.val.ok = false ∧ (@F.sym42 .t_prim .t_prim v5 v6).val = .fault "," ∧ ¬ Safe (@F.sym42 .t_prim .t_prim v5 v6) := by
  obtain ⟨v5,bad⟩ := primitive
  exact ⟨v5,bad,rejected (@F.sym42 .t_prim .t_prim v5 v6) "," (failed "," [v5.val,v6.val] (head bad))⟩

theorem reject_0020 (v2 : E .t_binary_op) : ∃ v3 : E .t_bool, v3.val.ok = false ∧ (@F.lazy_op_2 v2 v3).val = .fault "lazy_op" ∧ ¬ Safe (@F.lazy_op_2 v2 v3) := by
  obtain ⟨v3,bad⟩ := flag
  exact ⟨v3,bad,rejected (@F.lazy_op_2 v2 v3) "lazy_op" (failed "lazy_op" [v2.val,v3.val] (later (head bad)))⟩

theorem reject_0021 (v4 : E .t_object_loc) : ∃ v3 : E .t_state, v3.val.ok = false ∧ (@F.sym42 .t_object_loc .t_state v4 v3).val = .fault "," ∧ ¬ Safe (@F.sym42 .t_object_loc .t_state v4 v3) := by
  obtain ⟨v3,bad⟩ := state
  exact ⟨v3,bad,rejected (@F.sym42 .t_object_loc .t_state v4 v3) "," (failed "," [v4.val,v3.val] (later (head bad)))⟩

theorem reject_0022 (v5 : E .t_object_loc) : ∃ v3 : E .t_state, v3.val.ok = false ∧ (@F.sym42 .t_object_loc .t_state v5 v3).val = .fault "," ∧ ¬ Safe (@F.sym42 .t_object_loc .t_state v5 v3) := by
  obtain ⟨v3,bad⟩ := state
  exact ⟨v3,bad,rejected (@F.sym42 .t_object_loc .t_state v5 v3) "," (failed "," [v5.val,v3.val] (later (head bad)))⟩

theorem reject_0023 (v2 : E .t_string) (v3 : E .t_state) (v5 : E .t_object_loc) : ∃ v4 : E .t_state, v4.val.ok = false ∧ (@F.object_set_property_5 v3 v5 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))))) v4).val = .fault "object_set_property" ∧ ¬ Safe (@F.object_set_property_5 v3 v5 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))))) v4) := by
  obtain ⟨v4,bad⟩ := state
  exact ⟨v4,bad,rejected (@F.object_set_property_5 v3 v5 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))))) v4) "object_set_property" (failed "object_set_property" [v3.val,v5.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))))).val,v4.val] (later (later (later (later (head bad))))))⟩

theorem reject_0024 (v1 : E .t_state) (v3 : E .t_object_loc) : ∃ v6 : E .t_value, v6.val.ok = false ∧ (@F.object_proto_3 v1 v3 v6).val = .fault "object_proto" ∧ ¬ Safe (@F.object_proto_3 v1 v3 v6) := by
  obtain ⟨v6,bad⟩ := value
  exact ⟨v6,bad,rejected (@F.object_proto_3 v1 v3 v6) "object_proto" (failed "object_proto" [v1.val,v3.val,v6.val] (later (later (head bad))))⟩

theorem reject_0025 (v0 : E .t_state) (v2 : E .t_object_loc) : ∃ v4 : E .t_bool, v4.val.ok = false ∧ (@F.object_extensible_3 v0 v2 v4).val = .fault "object_extensible" ∧ ¬ Safe (@F.object_extensible_3 v0 v2 v4) := by
  obtain ⟨v4,bad⟩ := flag
  exact ⟨v4,bad,rejected (@F.object_extensible_3 v0 v2 v4) "object_extensible" (failed "object_extensible" [v0.val,v2.val,v4.val] (later (later (head bad))))⟩

theorem reject_0026 (v1 : E .t_state) (v3 : E .t_object_loc) : ∃ v4 : E .t_bool, v4.val.ok = false ∧ (@F.object_extensible_3 v1 v3 v4).val = .fault "object_extensible" ∧ ¬ Safe (@F.object_extensible_3 v1 v3 v4) := by
  obtain ⟨v4,bad⟩ := flag
  exact ⟨v4,bad,rejected (@F.object_extensible_3 v1 v3 v4) "object_extensible" (failed "object_extensible" [v1.val,v3.val,v4.val] (later (later (head bad))))⟩

theorem reject_0027 (v1 : E .t_state) (v3 : E .t_object_loc) : ∃ v5 : E .t_bool, v5.val.ok = false ∧ (@F.object_extensible_3 v1 v3 v5).val = .fault "object_extensible" ∧ ¬ Safe (@F.object_extensible_3 v1 v3 v5) := by
  obtain ⟨v5,bad⟩ := flag
  exact ⟨v5,bad,rejected (@F.object_extensible_3 v1 v3 v5) "object_extensible" (failed "object_extensible" [v1.val,v3.val,v5.val] (later (later (head bad))))⟩

theorem reject_0028 : ∃ v8 : E .t_attributes_accessor, v8.val.ok = false ∧ (@F.attributes_accessor_of_1 v8).val = .fault "attributes_accessor_of" ∧ ¬ Safe (@F.attributes_accessor_of_1 v8) := by
  obtain ⟨v8,bad⟩ := accessor
  exact ⟨v8,bad,rejected (@F.attributes_accessor_of_1 v8) "attributes_accessor_of" (failed "attributes_accessor_of" [v8.val] (head bad))⟩

theorem reject_0029 : ∃ v8 : E .t_attributes_accessor, v8.val.ok = false ∧ (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v8)).val = .fault "full_descriptor_some" ∧ ¬ Safe (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v8)) := by
  obtain ⟨v8,bad⟩ := accessor
  exact ⟨v8,bad,rejected (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v8)) "full_descriptor_some" (failed "full_descriptor_some" [(@F.attributes_accessor_of_1 v8).val] (head (propagate "attributes_accessor_of" [v8.val] (head bad))))⟩

theorem reject_0030 : ∃ v9 : E .t_attributes_data, v9.val.ok = false ∧ (@F.attributes_data_of_1 v9).val = .fault "attributes_data_of" ∧ ¬ Safe (@F.attributes_data_of_1 v9) := by
  obtain ⟨v9,bad⟩ := data
  exact ⟨v9,bad,rejected (@F.attributes_data_of_1 v9) "attributes_data_of" (failed "attributes_data_of" [v9.val] (head bad))⟩

theorem reject_0031 : ∃ v9 : E .t_attributes_data, v9.val.ok = false ∧ (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v9)).val = .fault "full_descriptor_some" ∧ ¬ Safe (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v9)) := by
  obtain ⟨v9,bad⟩ := data
  exact ⟨v9,bad,rejected (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v9)) "full_descriptor_some" (failed "full_descriptor_some" [(@F.attributes_data_of_1 v9).val] (head (propagate "attributes_data_of" [v9.val] (head bad))))⟩

theorem reject_0032 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) : ∃ v7 : E .t_state, v7.val.ok = false ∧ (@F.object_rem_property_4 v1 v3 v4 v7).val = .fault "object_rem_property" ∧ ¬ Safe (@F.object_rem_property_4 v1 v3 v4 v7) := by
  obtain ⟨v7,bad⟩ := state
  exact ⟨v7,bad,rejected (@F.object_rem_property_4 v1 v3 v4 v7) "object_rem_property" (failed "object_rem_property" [v1.val,v3.val,v4.val,v7.val] (later (later (later (head bad)))))⟩

theorem reject_0033 (v1 : E .t_state) (v3 : E .t_object_loc) : ∃ v8 : E .t_bool, v8.val.ok = false ∧ (@F.object_extensible_3 v1 v3 v8).val = .fault "object_extensible" ∧ ¬ Safe (@F.object_extensible_3 v1 v3 v8) := by
  obtain ⟨v8,bad⟩ := flag
  exact ⟨v8,bad,rejected (@F.object_extensible_3 v1 v3 v8) "object_extensible" (failed "object_extensible" [v1.val,v3.val,v8.val] (later (later (head bad))))⟩

theorem reject_0034 (v0 : E .t_state) (v2 : E .t_object_loc) (v3 : E .t_string) (v6 : E .t_attributes) : ∃ v7 : E .t_state, v7.val.ok = false ∧ (@F.object_set_property_5 v0 v2 v3 v6 v7).val = .fault "object_set_property" ∧ ¬ Safe (@F.object_set_property_5 v0 v2 v3 v6 v7) := by
  obtain ⟨v7,bad⟩ := state
  exact ⟨v7,bad,rejected (@F.object_set_property_5 v0 v2 v3 v6 v7) "object_set_property" (failed "object_set_property" [v0.val,v2.val,v3.val,v6.val,v7.val] (later (later (later (later (head bad))))))⟩

theorem reject_0035 : ∃ local0 : E .t_attributes_data, local0.val.ok = false ∧ (@F.attributes_data_of_1 local0).val = .fault "attributes_data_of" ∧ ¬ Safe (@F.attributes_data_of_1 local0) := by
  obtain ⟨local0,bad⟩ := data
  exact ⟨local0,bad,rejected (@F.attributes_data_of_1 local0) "attributes_data_of" (failed "attributes_data_of" [local0.val] (head bad))⟩

theorem reject_0036 : ∃ local0 : E .t_attributes_data, local0.val.ok = false ∧ (@F.attributes_accessor_of_attributes_data_1 local0).val = .fault "attributes_accessor_of_attributes_data" ∧ ¬ Safe (@F.attributes_accessor_of_attributes_data_1 local0) := by
  obtain ⟨local0,bad⟩ := data
  exact ⟨local0,bad,rejected (@F.attributes_accessor_of_attributes_data_1 local0) "attributes_accessor_of_attributes_data" (failed "attributes_accessor_of_attributes_data" [local0.val] (head bad))⟩

theorem reject_0037 : ∃ local0 : E .t_attributes_data, local0.val.ok = false ∧ (@F.attributes_accessor_of_1 (@F.attributes_accessor_of_attributes_data_1 local0)).val = .fault "attributes_accessor_of" ∧ ¬ Safe (@F.attributes_accessor_of_1 (@F.attributes_accessor_of_attributes_data_1 local0)) := by
  obtain ⟨local0,bad⟩ := data
  exact ⟨local0,bad,rejected (@F.attributes_accessor_of_1 (@F.attributes_accessor_of_attributes_data_1 local0)) "attributes_accessor_of" (failed "attributes_accessor_of" [(@F.attributes_accessor_of_attributes_data_1 local0).val] (head (propagate "attributes_accessor_of_attributes_data" [local0.val] (head bad))))⟩

theorem reject_0038 : ∃ local0 : E .t_attributes_accessor, local0.val.ok = false ∧ (@F.attributes_accessor_of_1 local0).val = .fault "attributes_accessor_of" ∧ ¬ Safe (@F.attributes_accessor_of_1 local0) := by
  obtain ⟨local0,bad⟩ := accessor
  exact ⟨local0,bad,rejected (@F.attributes_accessor_of_1 local0) "attributes_accessor_of" (failed "attributes_accessor_of" [local0.val] (head bad))⟩

theorem reject_0039 : ∃ local0 : E .t_attributes_accessor, local0.val.ok = false ∧ (@F.attributes_data_of_attributes_accessor_1 local0).val = .fault "attributes_data_of_attributes_accessor" ∧ ¬ Safe (@F.attributes_data_of_attributes_accessor_1 local0) := by
  obtain ⟨local0,bad⟩ := accessor
  exact ⟨local0,bad,rejected (@F.attributes_data_of_attributes_accessor_1 local0) "attributes_data_of_attributes_accessor" (failed "attributes_data_of_attributes_accessor" [local0.val] (head bad))⟩

theorem reject_0040 : ∃ local0 : E .t_attributes_accessor, local0.val.ok = false ∧ (@F.attributes_data_of_1 (@F.attributes_data_of_attributes_accessor_1 local0)).val = .fault "attributes_data_of" ∧ ¬ Safe (@F.attributes_data_of_1 (@F.attributes_data_of_attributes_accessor_1 local0)) := by
  obtain ⟨local0,bad⟩ := accessor
  exact ⟨local0,bad,rejected (@F.attributes_data_of_1 (@F.attributes_data_of_attributes_accessor_1 local0)) "attributes_data_of" (failed "attributes_data_of" [(@F.attributes_data_of_attributes_accessor_1 local0).val] (head (propagate "attributes_data_of_attributes_accessor" [local0.val] (head bad))))⟩

theorem reject_0041 (v0 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) (v6 : E .t_attributes) : ∃ v1 : E .t_state, v1.val.ok = false ∧ (@F.object_set_property_5 v0 v3 v4 v6 v1).val = .fault "object_set_property" ∧ ¬ Safe (@F.object_set_property_5 v0 v3 v4 v6 v1) := by
  obtain ⟨v1,bad⟩ := state
  exact ⟨v1,bad,rejected (@F.object_set_property_5 v0 v3 v4 v6 v1) "object_set_property" (failed "object_set_property" [v0.val,v3.val,v4.val,v6.val,v1.val] (later (later (later (later (head bad))))))⟩

theorem reject_0042 (v0 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) (v8 : E .t_attributes) : ∃ v1 : E .t_state, v1.val.ok = false ∧ (@F.object_set_property_5 v0 v3 v4 v8 v1).val = .fault "object_set_property" ∧ ¬ Safe (@F.object_set_property_5 v0 v3 v4 v8 v1) := by
  obtain ⟨v1,bad⟩ := state
  exact ⟨v1,bad,rejected (@F.object_set_property_5 v0 v3 v4 v8 v1) "object_set_property" (failed "object_set_property" [v0.val,v3.val,v4.val,v8.val,v1.val] (later (later (later (later (head bad))))))⟩

theorem reject_0043 : ∃ v7 : E .t_prim, v7.val.ok = false ∧ (@F.value_prim_1 v7).val = .fault "value_prim" ∧ ¬ Safe (@F.value_prim_1 v7) := by
  obtain ⟨v7,bad⟩ := primitive
  exact ⟨v7,bad,rejected (@F.value_prim_1 v7) "value_prim" (failed "value_prim" [v7.val] (head bad))⟩

theorem reject_0044 : ∃ v3 : E .t_value, v3.val.ok = false ∧ (@F.Some_1 .t_value v3).val = .fault "Some" ∧ ¬ Safe (@F.Some_1 .t_value v3) := by
  obtain ⟨v3,bad⟩ := value
  exact ⟨v3,bad,rejected (@F.Some_1 .t_value v3) "Some" (failed "Some" [v3.val] (head bad))⟩

theorem reject_0045 : ∃ v0 : E .t_value, v0.val.ok = false ∧ (@F.ref_base_type_value_1 v0).val = .fault "ref_base_type_value" ∧ ¬ Safe (@F.ref_base_type_value_1 v0) := by
  obtain ⟨v0,bad⟩ := value
  exact ⟨v0,bad,rejected (@F.ref_base_type_value_1 v0) "ref_base_type_value" (failed "ref_base_type_value" [v0.val] (head bad))⟩

theorem reject_0046 (v0 : E .t_state) (v2 : E .t_env_loc) : ∃ v5 : E .t_env_record, v5.val.ok = false ∧ (@F.env_record_binds_3 v0 v2 v5).val = .fault "env_record_binds" ∧ ¬ Safe (@F.env_record_binds_3 v0 v2 v5) := by
  obtain ⟨v5,bad⟩ := environment
  exact ⟨v5,bad,rejected (@F.env_record_binds_3 v0 v2 v5) "env_record_binds" (failed "env_record_binds" [v0.val,v2.val,v5.val] (later (later (head bad))))⟩

theorem reject_0047 (v0 : E .t_state) (v2 : E .t_env_loc) : ∃ v7 : E .t_env_record, v7.val.ok = false ∧ (@F.env_record_binds_3 v0 v2 v7).val = .fault "env_record_binds" ∧ ¬ Safe (@F.env_record_binds_3 v0 v2 v7) := by
  obtain ⟨v7,bad⟩ := environment
  exact ⟨v7,bad,rejected (@F.env_record_binds_3 v0 v2 v7) "env_record_binds" (failed "env_record_binds" [v0.val,v2.val,v7.val] (later (later (head bad))))⟩

theorem reject_0048 (v1 : E .t_mutability) (v5 : E .t_string) (v8 : E .t_decl_env_record) : ∃ v0 : E .t_value, v0.val.ok = false ∧ (@F.decl_env_record_binds_4 v8 v5 v1 v0).val = .fault "decl_env_record_binds" ∧ ¬ Safe (@F.decl_env_record_binds_4 v8 v5 v1 v0) := by
  obtain ⟨v0,bad⟩ := value
  exact ⟨v0,bad,rejected (@F.decl_env_record_binds_4 v8 v5 v1 v0) "decl_env_record_binds" (failed "decl_env_record_binds" [v8.val,v5.val,v1.val,v0.val] (later (later (later (head bad)))))⟩

theorem reject_0049 (v1 : E .t_state) (v3 : E .t_env_loc) : ∃ v0 : E .t_env_record, v0.val.ok = false ∧ (@F.env_record_binds_3 v1 v3 v0).val = .fault "env_record_binds" ∧ ¬ Safe (@F.env_record_binds_3 v1 v3 v0) := by
  obtain ⟨v0,bad⟩ := environment
  exact ⟨v0,bad,rejected (@F.env_record_binds_3 v1 v3 v0) "env_record_binds" (failed "env_record_binds" [v1.val,v3.val,v0.val] (later (later (head bad))))⟩

theorem reject_0050 (v1 : E .t_value) (v5 : E .t_string) (v7 : E .t_decl_env_record) : ∃ v0 : E .t_mutability, v0.val.ok = false ∧ (@F.decl_env_record_binds_4 v7 v5 v0 v1).val = .fault "decl_env_record_binds" ∧ ¬ Safe (@F.decl_env_record_binds_4 v7 v5 v0 v1) := by
  obtain ⟨v0,bad⟩ := mutability
  exact ⟨v0,bad,rejected (@F.decl_env_record_binds_4 v7 v5 v0 v1) "decl_env_record_binds" (failed "decl_env_record_binds" [v7.val,v5.val,v0.val,v1.val] (later (later (head bad))))⟩

theorem reject_0051 (v1 : E .t_value) (v5 : E .t_string) (v6 : E .t_decl_env_record) : ∃ v0 : E .t_mutability, v0.val.ok = false ∧ (@F.decl_env_record_binds_4 v6 v5 v0 v1).val = .fault "decl_env_record_binds" ∧ ¬ Safe (@F.decl_env_record_binds_4 v6 v5 v0 v1) := by
  obtain ⟨v0,bad⟩ := mutability
  exact ⟨v0,bad,rejected (@F.decl_env_record_binds_4 v6 v5 v0 v1) "decl_env_record_binds" (failed "decl_env_record_binds" [v6.val,v5.val,v0.val,v1.val] (later (later (head bad))))⟩

theorem reject_0052 (v0 : E .t_state) (v2 : E .t_env_loc) : ∃ v4 : E .t_env_record, v4.val.ok = false ∧ (@F.env_record_binds_3 v0 v2 v4).val = .fault "env_record_binds" ∧ ¬ Safe (@F.env_record_binds_3 v0 v2 v4) := by
  obtain ⟨v4,bad⟩ := environment
  exact ⟨v4,bad,rejected (@F.env_record_binds_3 v0 v2 v4) "env_record_binds" (failed "env_record_binds" [v0.val,v2.val,v4.val] (later (later (head bad))))⟩

theorem reject_0053 (v1 : E .t_state) (v3 : E .t_env_loc) : ∃ v0 : E .t_decl_env_record, v0.val.ok = false ∧ (@F.env_record_binds_3 v1 v3 (@F.env_record_decl_1 v0)).val = .fault "env_record_binds" ∧ ¬ Safe (@F.env_record_binds_3 v1 v3 (@F.env_record_decl_1 v0)) := by
  obtain ⟨v0,bad⟩ := declarative
  exact ⟨v0,bad,rejected (@F.env_record_binds_3 v1 v3 (@F.env_record_decl_1 v0)) "env_record_binds" (failed "env_record_binds" [v1.val,v3.val,(@F.env_record_decl_1 v0).val] (later (later (head (propagate "env_record_decl" [v0.val] (head bad))))))⟩

theorem reject_0054 : ∃ v0 : E .t_decl_env_record, v0.val.ok = false ∧ (@F.env_record_decl_1 v0).val = .fault "env_record_decl" ∧ ¬ Safe (@F.env_record_decl_1 v0) := by
  obtain ⟨v0,bad⟩ := declarative
  exact ⟨v0,bad,rejected (@F.env_record_decl_1 v0) "env_record_decl" (failed "env_record_decl" [v0.val] (head bad))⟩

theorem reject_0055 (v2 : E .t_state) (v4 : E .t_env_loc) : ∃ v0 : E .t_decl_env_record, v0.val.ok = false ∧ (@F.env_record_binds_3 v2 v4 (@F.env_record_decl_1 v0)).val = .fault "env_record_binds" ∧ ¬ Safe (@F.env_record_binds_3 v2 v4 (@F.env_record_decl_1 v0)) := by
  obtain ⟨v0,bad⟩ := declarative
  exact ⟨v0,bad,rejected (@F.env_record_binds_3 v2 v4 (@F.env_record_decl_1 v0)) "env_record_binds" (failed "env_record_binds" [v2.val,v4.val,(@F.env_record_decl_1 v0).val] (later (later (head (propagate "env_record_decl" [v0.val] (head bad))))))⟩

theorem reject_0056 (v0 : E .t_decl_env_record) (v5 : E .t_string) : ∃ v1 : E .t_value, v1.val.ok = false ∧ (@F.decl_env_record_binds_4 v0 v5 (@F.mutability_uninitialized_immutable_0) v1).val = .fault "decl_env_record_binds" ∧ ¬ Safe (@F.decl_env_record_binds_4 v0 v5 (@F.mutability_uninitialized_immutable_0) v1) := by
  obtain ⟨v1,bad⟩ := value
  exact ⟨v1,bad,rejected (@F.decl_env_record_binds_4 v0 v5 (@F.mutability_uninitialized_immutable_0) v1) "decl_env_record_binds" (failed "decl_env_record_binds" [v0.val,v5.val,(@F.mutability_uninitialized_immutable_0).val,v1.val] (later (later (later (head bad)))))⟩

theorem reject_0057 (v2 : E .t_state) : ∃ v1 : E (.seq .t_env_loc), v1.val.ok = false ∧ (@F.sym42 (.seq .t_env_loc) .t_state v1 v2).val = .fault "," ∧ ¬ Safe (@F.sym42 (.seq .t_env_loc) .t_state v1 v2) := by
  obtain ⟨v1,bad⟩ := scopeChain
  exact ⟨v1,bad,rejected (@F.sym42 (.seq .t_env_loc) .t_state v1 v2) "," (failed "," [v1.val,v2.val] (head bad))⟩

theorem reject_0058 (v0 : E .t_state) (v2 : E .t_object_loc) : ∃ v5 : E .t_funcbody, v5.val.ok = false ∧ (@F.object_method_4 (.opt .t_funcbody) (@F.object_code__0) v0 v2 (@F.Some_1 .t_funcbody v5)).val = .fault "object_method" ∧ ¬ Safe (@F.object_method_4 (.opt .t_funcbody) (@F.object_code__0) v0 v2 (@F.Some_1 .t_funcbody v5)) := by
  obtain ⟨v5,bad⟩ := functionBody
  exact ⟨v5,bad,rejected (@F.object_method_4 (.opt .t_funcbody) (@F.object_code__0) v0 v2 (@F.Some_1 .t_funcbody v5)) "object_method" (failed "object_method" [(@F.object_code__0).val,v0.val,v2.val,(@F.Some_1 .t_funcbody v5).val] (later (later (later (head (propagate "Some" [v5.val] (head bad)))))))⟩

theorem reject_0059 : ∃ v5 : E .t_funcbody, v5.val.ok = false ∧ (@F.Some_1 .t_funcbody v5).val = .fault "Some" ∧ ¬ Safe (@F.Some_1 .t_funcbody v5) := by
  obtain ⟨v5,bad⟩ := functionBody
  exact ⟨v5,bad,rejected (@F.Some_1 .t_funcbody v5) "Some" (failed "Some" [v5.val] (head bad))⟩

theorem reject_0060 (v4 : E .t_state) (v6 : E .t_object_loc) : ∃ v11 : E (.seq .t_env_loc), v11.val.ok = false ∧ (@F.object_method_4 (.opt (.seq .t_env_loc)) (@F.object_scope__0) v4 v6 (@F.Some_1 (.seq .t_env_loc) v11)).val = .fault "object_method" ∧ ¬ Safe (@F.object_method_4 (.opt (.seq .t_env_loc)) (@F.object_scope__0) v4 v6 (@F.Some_1 (.seq .t_env_loc) v11)) := by
  obtain ⟨v11,bad⟩ := scopeChain
  exact ⟨v11,bad,rejected (@F.object_method_4 (.opt (.seq .t_env_loc)) (@F.object_scope__0) v4 v6 (@F.Some_1 (.seq .t_env_loc) v11)) "object_method" (failed "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (later (later (later (head (propagate "Some" [v11.val] (head bad)))))))⟩

theorem reject_0061 : ∃ v11 : E (.seq .t_env_loc), v11.val.ok = false ∧ (@F.Some_1 (.seq .t_env_loc) v11).val = .fault "Some" ∧ ¬ Safe (@F.Some_1 (.seq .t_env_loc) v11) := by
  obtain ⟨v11,bad⟩ := scopeChain
  exact ⟨v11,bad,rejected (@F.Some_1 (.seq .t_env_loc) v11) "Some" (failed "Some" [v11.val] (head bad))⟩

theorem reject_0062 (v1 : E (.seq .t_value)) : ∃ v0 : E .t_value, v0.val.ok = false ∧ (@F.sym47 .t_value v0 v1).val = .fault "::" ∧ ¬ Safe (@F.sym47 .t_value v0 v1) := by
  obtain ⟨v0,bad⟩ := value
  exact ⟨v0,bad,rejected (@F.sym47 .t_value v0 v1) "::" (failed "::" [v0.val,v1.val] (head bad))⟩

theorem reject_0063 (v0 : E .t_env_loc) : ∃ v1 : E (.seq .t_env_loc), v1.val.ok = false ∧ (@F.sym47 .t_env_loc v0 v1).val = .fault "::" ∧ ¬ Safe (@F.sym47 .t_env_loc v0 v1) := by
  obtain ⟨v1,bad⟩ := scopeChain
  exact ⟨v1,bad,rejected (@F.sym47 .t_env_loc v0 v1) "::" (failed "::" [v0.val,v1.val] (later (head bad)))⟩

theorem reject_0064 (v2 : E .t_state) (v4 : E .t_object_loc) : ∃ v1 : E (.seq .t_string), v1.val.ok = false ∧ (@F.object_method_4 (.opt (.seq .t_string)) (@F.object_formal_parameters__0) v2 v4 (@F.Some_1 (.seq .t_string) v1)).val = .fault "object_method" ∧ ¬ Safe (@F.object_method_4 (.opt (.seq .t_string)) (@F.object_formal_parameters__0) v2 v4 (@F.Some_1 (.seq .t_string) v1)) := by
  obtain ⟨v1,bad⟩ := (singleton text)
  exact ⟨v1,bad,rejected (@F.object_method_4 (.opt (.seq .t_string)) (@F.object_formal_parameters__0) v2 v4 (@F.Some_1 (.seq .t_string) v1)) "object_method" (failed "object_method" [(@F.object_formal_parameters__0).val,v2.val,v4.val,(@F.Some_1 (.seq .t_string) v1).val] (later (later (later (head (propagate "Some" [v1.val] (head bad)))))))⟩

theorem reject_0065 : ∃ v1 : E (.seq .t_string), v1.val.ok = false ∧ (@F.Some_1 (.seq .t_string) v1).val = .fault "Some" ∧ ¬ Safe (@F.Some_1 (.seq .t_string) v1) := by
  obtain ⟨v1,bad⟩ := (singleton text)
  exact ⟨v1,bad,rejected (@F.Some_1 (.seq .t_string) v1) "Some" (failed "Some" [v1.val] (head bad))⟩

theorem reject_0066 : ∃ v0 : E .t_value, v0.val.ok = false ∧ (@F.Some_1 .t_value v0).val = .fault "Some" ∧ ¬ Safe (@F.Some_1 .t_value v0) := by
  obtain ⟨v0,bad⟩ := value
  exact ⟨v0,bad,rejected (@F.Some_1 .t_value v0) "Some" (failed "Some" [v0.val] (head bad))⟩

theorem reject_0067 (v6 : E (.seq .t_value)) (v11 : E .t_int) : ∃ v12 : E .t_value, v12.val.ok = false ∧ (@F.ZNth_3 .t_value v11 v6 v12).val = .fault "ZNth" ∧ ¬ Safe (@F.ZNth_3 .t_value v11 v6 v12) := by
  obtain ⟨v12,bad⟩ := value
  exact ⟨v12,bad,rejected (@F.ZNth_3 .t_value v11 v6 v12) "ZNth" (failed "ZNth" [v11.val,v6.val,v12.val] (later (later (head bad))))⟩

theorem reject_0068 (v4 : E (.seq .t_string)) (v10 : E .t_int) : ∃ v0 : E .t_string, v0.val.ok = false ∧ (@F.ZNth_3 .t_string v10 v4 v0).val = .fault "ZNth" ∧ ¬ Safe (@F.ZNth_3 .t_string v10 v4 v0) := by
  obtain ⟨v0,bad⟩ := text
  exact ⟨v0,bad,rejected (@F.ZNth_3 .t_string v10 v4 v0) "ZNth" (failed "ZNth" [v10.val,v4.val,v0.val] (later (later (head bad))))⟩

theorem reject_0069 (v2 : E .t_state) (v4 : E .t_object_loc) : ∃ v0 : E .t_object, v0.val.ok = false ∧ (@F.object_binds_3 v2 v4 v0).val = .fault "object_binds" ∧ ¬ Safe (@F.object_binds_3 v2 v4 v0) := by
  obtain ⟨v0,bad⟩ := obj
  exact ⟨v0,bad,rejected (@F.object_binds_3 v2 v4 v0) "object_binds" (failed "object_binds" [v2.val,v4.val,v0.val] (later (later (head bad))))⟩

theorem reject_0070 (v1 : E .t_object_loc) : ∃ v2 : E .t_state, v2.val.ok = false ∧ (@F.sym42 .t_object_loc .t_state v1 v2).val = .fault "," ∧ ¬ Safe (@F.sym42 .t_object_loc .t_state v1 v2) := by
  obtain ⟨v2,bad⟩ := state
  exact ⟨v2,bad,rejected (@F.sym42 .t_object_loc .t_state v1 v2) "," (failed "," [v1.val,v2.val] (later (head bad)))⟩

theorem reject_0071 (v8 : E .t_object_loc) : ∃ v2 : E .t_state, v2.val.ok = false ∧ (@F.sym42 .t_object_loc .t_state v8 v2).val = .fault "," ∧ ¬ Safe (@F.sym42 .t_object_loc .t_state v8 v2) := by
  obtain ⟨v2,bad⟩ := state
  exact ⟨v2,bad,rejected (@F.sym42 .t_object_loc .t_state v8 v2) "," (failed "," [v8.val,v2.val] (later (head bad)))⟩

theorem reject_0072 (v0 : E .t_state) (v2 : E .t_object_loc) : ∃ v3 : E (.opt .t_funcbody), v3.val.ok = false ∧ (@F.object_method_4 (.opt .t_funcbody) (@F.object_code__0) v0 v2 v3).val = .fault "object_method" ∧ ¬ Safe (@F.object_method_4 (.opt .t_funcbody) (@F.object_code__0) v0 v2 v3) := by
  obtain ⟨v3,bad⟩ := (optional functionBody)
  exact ⟨v3,bad,rejected (@F.object_method_4 (.opt .t_funcbody) (@F.object_code__0) v0 v2 v3) "object_method" (failed "object_method" [(@F.object_code__0).val,v0.val,v2.val,v3.val] (later (later (later (head bad)))))⟩

theorem reject_0073 : ∃ local0 : E .t_funcbody, local0.val.ok = false ∧ (@F.Some_1 .t_funcbody local0).val = .fault "Some" ∧ ¬ Safe (@F.Some_1 .t_funcbody local0) := by
  obtain ⟨local0,bad⟩ := functionBody
  exact ⟨local0,bad,rejected (@F.Some_1 .t_funcbody local0) "Some" (failed "Some" [local0.val] (head bad))⟩

theorem reject_0074 : ∃ local0 : E .t_funcbody, local0.val.ok = false ∧ (@F.funcbody_empty_1 local0).val = .fault "funcbody_empty" ∧ ¬ Safe (@F.funcbody_empty_1 local0) := by
  obtain ⟨local0,bad⟩ := functionBody
  exact ⟨local0,bad,rejected (@F.funcbody_empty_1 local0) "funcbody_empty" (failed "funcbody_empty" [local0.val] (head bad))⟩

theorem reject_0075 (v4 : E .t_object_loc) : ∃ v2 : E .t_state, v2.val.ok = false ∧ (@F.sym42 .t_object_loc .t_state v4 v2).val = .fault "," ∧ ¬ Safe (@F.sym42 .t_object_loc .t_state v4 v2) := by
  obtain ⟨v2,bad⟩ := state
  exact ⟨v2,bad,rejected (@F.sym42 .t_object_loc .t_state v4 v2) "," (failed "," [v4.val,v2.val] (later (head bad)))⟩

theorem reject_0076 (v3 : E (.seq .t_value)) : ∃ v4 : E .t_value, v4.val.ok = false ∧ (@F.arguments_from_2 v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))).val = .fault "arguments_from" ∧ ¬ Safe (@F.arguments_from_2 v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) := by
  obtain ⟨v4,bad⟩ := value
  exact ⟨v4,bad,rejected (@F.arguments_from_2 v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) "arguments_from" (failed "arguments_from" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] (later (head (propagate "::" [v4.val,(@F.nil_0 .t_value).val] (head bad)))))⟩

theorem reject_0077 : ∃ v4 : E .t_value, v4.val.ok = false ∧ (@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val = .fault "::" ∧ ¬ Safe (@F.sym47 .t_value v4 (@F.nil_0 .t_value)) := by
  obtain ⟨v4,bad⟩ := value
  exact ⟨v4,bad,rejected (@F.sym47 .t_value v4 (@F.nil_0 .t_value)) "::" (failed "::" [v4.val,(@F.nil_0 .t_value).val] (head bad))⟩

theorem reject_0078 (v6 : E (.seq .t_value)) : ∃ v2 : E .t_value, v2.val.ok = false ∧ (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))).val = .fault "arguments_from" ∧ ¬ Safe (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) := by
  obtain ⟨v2,bad⟩ := value
  exact ⟨v2,bad,rejected (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) "arguments_from" (failed "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (later (head (propagate "::" [v2.val,(@F.nil_0 .t_value).val] (head bad)))))⟩

theorem reject_0079 : ∃ v2 : E .t_value, v2.val.ok = false ∧ (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val = .fault "::" ∧ ¬ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) := by
  obtain ⟨v2,bad⟩ := value
  exact ⟨v2,bad,rejected (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) "::" (failed "::" [v2.val,(@F.nil_0 .t_value).val] (head bad))⟩

theorem reject_0080 (v2 : E (.seq .t_value)) : ∃ v3 : E .t_value, v3.val.ok = false ∧ (@F.arguments_from_2 v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val = .fault "arguments_from" ∧ ¬ Safe (@F.arguments_from_2 v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))) := by
  obtain ⟨v3,bad⟩ := value
  exact ⟨v3,bad,rejected (@F.arguments_from_2 v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))) "arguments_from" (failed "arguments_from" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (later (head (propagate "::" [v3.val,(@F.nil_0 .t_value).val] (head bad)))))⟩

theorem reject_0081 : ∃ v3 : E .t_value, v3.val.ok = false ∧ (@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val = .fault "::" ∧ ¬ Safe (@F.sym47 .t_value v3 (@F.nil_0 .t_value)) := by
  obtain ⟨v3,bad⟩ := value
  exact ⟨v3,bad,rejected (@F.sym47 .t_value v3 (@F.nil_0 .t_value)) "::" (failed "::" [v3.val,(@F.nil_0 .t_value).val] (head bad))⟩

theorem reject_0082 (v4 : E .t_object_loc) : ∃ v5 : E .t_state, v5.val.ok = false ∧ (@F.sym42 .t_object_loc .t_state v4 v5).val = .fault "," ∧ ¬ Safe (@F.sym42 .t_object_loc .t_state v4 v5) := by
  obtain ⟨v5,bad⟩ := state
  exact ⟨v5,bad,rejected (@F.sym42 .t_object_loc .t_state v4 v5) "," (failed "," [v4.val,v5.val] (later (head bad)))⟩

theorem reject_0083 (v4 : E (.seq .t_value)) : ∃ v2 : E .t_value, v2.val.ok = false ∧ (@F.arguments_from_2 v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))).val = .fault "arguments_from" ∧ ¬ Safe (@F.arguments_from_2 v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) := by
  obtain ⟨v2,bad⟩ := value
  exact ⟨v2,bad,rejected (@F.arguments_from_2 v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) "arguments_from" (failed "arguments_from" [v4.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (later (head (propagate "::" [v2.val,(@F.nil_0 .t_value).val] (head bad)))))⟩

theorem reject_0084 (v0 : E .t_state) (v2 : E .t_object_loc) : ∃ v3 : E .t_value, v3.val.ok = false ∧ (@F.object_proto_3 v0 v2 v3).val = .fault "object_proto" ∧ ¬ Safe (@F.object_proto_3 v0 v2 v3) := by
  obtain ⟨v3,bad⟩ := value
  exact ⟨v3,bad,rejected (@F.object_proto_3 v0 v2 v3) "object_proto" (failed "object_proto" [v0.val,v2.val,v3.val] (later (later (head bad))))⟩

theorem reject_0085 (v3 : E .t_value) (v6 : E (.seq .t_value)) : ∃ v2 : E .t_value, v2.val.ok = false ∧ (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)))).val = .fault "arguments_from" ∧ ¬ Safe (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)))) := by
  obtain ⟨v2,bad⟩ := value
  exact ⟨v2,bad,rejected (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)))) "arguments_from" (failed "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (later (head (propagate "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (head bad)))))⟩

theorem reject_0086 (v3 : E .t_value) : ∃ v2 : E .t_value, v2.val.ok = false ∧ (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val = .fault "::" ∧ ¬ Safe (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))) := by
  obtain ⟨v2,bad⟩ := value
  exact ⟨v2,bad,rejected (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))) "::" (failed "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (head bad))⟩

theorem reject_0087 (v3 : E .t_value) (v5 : E (.seq .t_value)) : ∃ v2 : E .t_value, v2.val.ok = false ∧ (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)))).val = .fault "arguments_from" ∧ ¬ Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)))) := by
  obtain ⟨v2,bad⟩ := value
  exact ⟨v2,bad,rejected (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)))) "arguments_from" (failed "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (later (head (propagate "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (head bad)))))⟩

theorem reject_0088 (v0 : E .t_state) (v3 : E .t_object_loc) : ∃ v4 : E .t_object, v4.val.ok = false ∧ (@F.object_binds_3 v0 v3 v4).val = .fault "object_binds" ∧ ¬ Safe (@F.object_binds_3 v0 v3 v4) := by
  obtain ⟨v4,bad⟩ := obj
  exact ⟨v4,bad,rejected (@F.object_binds_3 v0 v3 v4) "object_binds" (failed "object_binds" [v0.val,v3.val,v4.val] (later (later (head bad))))⟩

theorem reject_0089 (v3 : E .t_value) (v4 : E .t_value) (v7 : E (.seq .t_value)) : ∃ v2 : E .t_value, v2.val.ok = false ∧ (@F.arguments_from_2 v7 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))))).val = .fault "arguments_from" ∧ ¬ Safe (@F.arguments_from_2 v7 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))))) := by
  obtain ⟨v2,bad⟩ := value
  exact ⟨v2,bad,rejected (@F.arguments_from_2 v7 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))))) "arguments_from" (failed "arguments_from" [v7.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))).val] (later (head (propagate "::" [v2.val,(@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))).val] (head bad)))))⟩

theorem reject_0090 (v3 : E .t_value) (v4 : E .t_value) : ∃ v2 : E .t_value, v2.val.ok = false ∧ (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))).val = .fault "::" ∧ ¬ Safe (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))) := by
  obtain ⟨v2,bad⟩ := value
  exact ⟨v2,bad,rejected (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))) "::" (failed "::" [v2.val,(@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))).val] (head bad))⟩

theorem reject_0091 (v4 : E .t_value) : ∃ v3 : E .t_value, v3.val.ok = false ∧ (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))).val = .fault "::" ∧ ¬ Safe (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) := by
  obtain ⟨v3,bad⟩ := value
  exact ⟨v3,bad,rejected (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) "::" (failed "::" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] (head bad))⟩

theorem reject_0092 (v1 : E .t_state) (v4 : E .t_object_loc) : ∃ v5 : E (.seq .t_string), v5.val.ok = false ∧ (@F.object_properties_enumerable_keys_as_list_3 v1 v4 v5).val = .fault "object_properties_enumerable_keys_as_list" ∧ ¬ Safe (@F.object_properties_enumerable_keys_as_list_3 v1 v4 v5) := by
  obtain ⟨v5,bad⟩ := (singleton text)
  exact ⟨v5,bad,rejected (@F.object_properties_enumerable_keys_as_list_3 v1 v4 v5) "object_properties_enumerable_keys_as_list" (failed "object_properties_enumerable_keys_as_list" [v1.val,v4.val,v5.val] (later (later (head bad))))⟩

theorem reject_0093 (v5 : E (.seq .t_value)) : ∃ v2 : E .t_value, v2.val.ok = false ∧ (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))).val = .fault "arguments_from" ∧ ¬ Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) := by
  obtain ⟨v2,bad⟩ := value
  exact ⟨v2,bad,rejected (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) "arguments_from" (failed "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (later (head (propagate "::" [v2.val,(@F.nil_0 .t_value).val] (head bad)))))⟩

theorem reject_0094 (v0 : E .t_state) (v2 : E .t_object_loc) : ∃ v3 : E (.seq .t_string), v3.val.ok = false ∧ (@F.object_properties_keys_as_list_3 v0 v2 v3).val = .fault "object_properties_keys_as_list" ∧ ¬ Safe (@F.object_properties_keys_as_list_3 v0 v2 v3) := by
  obtain ⟨v3,bad⟩ := (singleton text)
  exact ⟨v3,bad,rejected (@F.object_properties_keys_as_list_3 v0 v2 v3) "object_properties_keys_as_list" (failed "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (later (later (head bad))))⟩

theorem reject_0095 (v0 : E .t_state) (v3 : E .t_object_loc) : ∃ v1 : E .t_state, v1.val.ok = false ∧ (@F.object_heap_set_extensible_4 (@F.false_0) v0 v3 v1).val = .fault "object_heap_set_extensible" ∧ ¬ Safe (@F.object_heap_set_extensible_4 (@F.false_0) v0 v3 v1) := by
  obtain ⟨v1,bad⟩ := state
  exact ⟨v1,bad,rejected (@F.object_heap_set_extensible_4 (@F.false_0) v0 v3 v1) "object_heap_set_extensible" (failed "object_heap_set_extensible" [(@F.false_0).val,v0.val,v3.val,v1.val] (later (later (later (head bad)))))⟩

theorem reject_0096 : ∃ local0 : E .t_attributes_data, local0.val.ok = false ∧ (@F.attributes_data_of_1 (choose (holds (F.attributes_data_writable_1 local0)) (F.attributes_data_with_writable_2 local0 (F.false_0)) local0)).val = .fault "attributes_data_of" ∧ ¬ Safe (@F.attributes_data_of_1 (choose (holds (F.attributes_data_writable_1 local0)) (F.attributes_data_with_writable_2 local0 (F.false_0)) local0)) := by
  obtain ⟨local0,bad⟩ := data
  exact ⟨local0,bad,rejected (@F.attributes_data_of_1 (choose (holds (F.attributes_data_writable_1 local0)) (F.attributes_data_with_writable_2 local0 (F.false_0)) local0)) "attributes_data_of" (failed "attributes_data_of" [(choose (holds (F.attributes_data_writable_1 local0)) (F.attributes_data_with_writable_2 local0 (F.false_0)) local0).val] (head (either (holds (F.attributes_data_writable_1 local0)) (@F.attributes_data_with_writable_2 local0 (@F.false_0)) local0 (propagate "attributes_data_with_writable" [local0.val,(@F.false_0).val] (head bad)) bad)))⟩

theorem reject_0097 : ∃ local0 : E .t_attributes_data, local0.val.ok = false ∧ (@F.attributes_data_writable_1 local0).val = .fault "attributes_data_writable" ∧ ¬ Safe (@F.attributes_data_writable_1 local0) := by
  obtain ⟨local0,bad⟩ := data
  exact ⟨local0,bad,rejected (@F.attributes_data_writable_1 local0) "attributes_data_writable" (failed "attributes_data_writable" [local0.val] (head bad))⟩

theorem reject_0098 : ∃ local0 : E .t_attributes_data, local0.val.ok = false ∧ (@F.attributes_data_with_writable_2 local0 (@F.false_0)).val = .fault "attributes_data_with_writable" ∧ ¬ Safe (@F.attributes_data_with_writable_2 local0 (@F.false_0)) := by
  obtain ⟨local0,bad⟩ := data
  exact ⟨local0,bad,rejected (@F.attributes_data_with_writable_2 local0 (@F.false_0)) "attributes_data_with_writable" (failed "attributes_data_with_writable" [local0.val,(@F.false_0).val] (head bad))⟩

theorem reject_0099 (v0 : E .t_state) (v5 : E .t_object_loc) : ∃ v3 : E .t_object, v3.val.ok = false ∧ (@F.object_binds_3 v0 v5 v3).val = .fault "object_binds" ∧ ¬ Safe (@F.object_binds_3 v0 v5 v3) := by
  obtain ⟨v3,bad⟩ := obj
  exact ⟨v3,bad,rejected (@F.object_binds_3 v0 v5 v3) "object_binds" (failed "object_binds" [v0.val,v5.val,v3.val] (later (later (head bad))))⟩

theorem reject_0100 (v0 : E .t_state) (v2 : E .t_object_loc) : ∃ v3 : E .t_bool, v3.val.ok = false ∧ (@F.object_extensible_3 v0 v2 v3).val = .fault "object_extensible" ∧ ¬ Safe (@F.object_extensible_3 v0 v2 v3) := by
  obtain ⟨v3,bad⟩ := flag
  exact ⟨v3,bad,rejected (@F.object_extensible_3 v0 v2 v3) "object_extensible" (failed "object_extensible" [v0.val,v2.val,v3.val] (later (later (head bad))))⟩

theorem reject_0101 (v1 : E .t_state) (v3 : E .t_object_loc) : ∃ v5 : E .t_string, v5.val.ok = false ∧ (@F.object_class_3 v1 v3 v5).val = .fault "object_class" ∧ ¬ Safe (@F.object_class_3 v1 v3 v5) := by
  obtain ⟨v5,bad⟩ := text
  exact ⟨v5,bad,rejected (@F.object_class_3 v1 v3 v5) "object_class" (failed "object_class" [v1.val,v3.val,v5.val] (later (later (head bad))))⟩

theorem reject_0102 (v0 : E .t_state) (v2 : E .t_object_loc) : ∃ v4 : E .t_value, v4.val.ok = false ∧ (@F.object_proto_3 v0 v2 v4).val = .fault "object_proto" ∧ ¬ Safe (@F.object_proto_3 v0 v2 v4) := by
  obtain ⟨v4,bad⟩ := value
  exact ⟨v4,bad,rejected (@F.object_proto_3 v0 v2 v4) "object_proto" (failed "object_proto" [v0.val,v2.val,v4.val] (later (later (head bad))))⟩

theorem reject_0103 (v5 : E (.seq .t_value)) (v7 : E (.seq .t_value)) : ∃ v6 : E .t_value, v6.val.ok = false ∧ (@F.arguments_first_and_rest_2 v5 (@F.sym42 .t_value (.seq .t_value) v6 v7)).val = .fault "arguments_first_and_rest" ∧ ¬ Safe (@F.arguments_first_and_rest_2 v5 (@F.sym42 .t_value (.seq .t_value) v6 v7)) := by
  obtain ⟨v6,bad⟩ := value
  exact ⟨v6,bad,rejected (@F.arguments_first_and_rest_2 v5 (@F.sym42 .t_value (.seq .t_value) v6 v7)) "arguments_first_and_rest" (failed "arguments_first_and_rest" [v5.val,(@F.sym42 .t_value (.seq .t_value) v6 v7).val] (later (head (propagate "," [v6.val,v7.val] (head bad)))))⟩

theorem reject_0104 (v7 : E (.seq .t_value)) : ∃ v6 : E .t_value, v6.val.ok = false ∧ (@F.sym42 .t_value (.seq .t_value) v6 v7).val = .fault "," ∧ ¬ Safe (@F.sym42 .t_value (.seq .t_value) v6 v7) := by
  obtain ⟨v6,bad⟩ := value
  exact ⟨v6,bad,rejected (@F.sym42 .t_value (.seq .t_value) v6 v7) "," (failed "," [v6.val,v7.val] (head bad))⟩

theorem reject_0105 (v0 : E .t_state) (v3 : E .t_object_loc) : ∃ v4 : E .t_value, v4.val.ok = false ∧ (@F.object_proto_3 v0 v3 v4).val = .fault "object_proto" ∧ ¬ Safe (@F.object_proto_3 v0 v3 v4) := by
  obtain ⟨v4,bad⟩ := value
  exact ⟨v4,bad,rejected (@F.object_proto_3 v0 v3 v4) "object_proto" (failed "object_proto" [v0.val,v3.val,v4.val] (later (later (head bad))))⟩

theorem reject_0106 (v5 : E (.seq .t_value)) (v7 : E .t_value) : ∃ v6 : E .t_value, v6.val.ok = false ∧ (@F.arguments_from_2 v5 (@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value)))).val = .fault "arguments_from" ∧ ¬ Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value)))) := by
  obtain ⟨v6,bad⟩ := value
  exact ⟨v6,bad,rejected (@F.arguments_from_2 v5 (@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value)))) "arguments_from" (failed "arguments_from" [v5.val,(@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))).val] (later (head (propagate "::" [v6.val,(@F.sym47 .t_value v7 (@F.nil_0 .t_value)).val] (head bad)))))⟩

theorem reject_0107 (v7 : E .t_value) : ∃ v6 : E .t_value, v6.val.ok = false ∧ (@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))).val = .fault "::" ∧ ¬ Safe (@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))) := by
  obtain ⟨v6,bad⟩ := value
  exact ⟨v6,bad,rejected (@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))) "::" (failed "::" [v6.val,(@F.sym47 .t_value v7 (@F.nil_0 .t_value)).val] (head bad))⟩

theorem reject_0108 : ∃ v7 : E .t_value, v7.val.ok = false ∧ (@F.sym47 .t_value v7 (@F.nil_0 .t_value)).val = .fault "::" ∧ ¬ Safe (@F.sym47 .t_value v7 (@F.nil_0 .t_value)) := by
  obtain ⟨v7,bad⟩ := value
  exact ⟨v7,bad,rejected (@F.sym47 .t_value v7 (@F.nil_0 .t_value)) "::" (failed "::" [v7.val,(@F.nil_0 .t_value).val] (head bad))⟩

theorem reject_0109 (v5 : E (.seq .t_value)) (v7 : E (.seq .t_value)) : ∃ v4 : E .t_value, v4.val.ok = false ∧ (@F.arguments_first_and_rest_2 v7 (@F.sym42 .t_value (.seq .t_value) v4 v5)).val = .fault "arguments_first_and_rest" ∧ ¬ Safe (@F.arguments_first_and_rest_2 v7 (@F.sym42 .t_value (.seq .t_value) v4 v5)) := by
  obtain ⟨v4,bad⟩ := value
  exact ⟨v4,bad,rejected (@F.arguments_first_and_rest_2 v7 (@F.sym42 .t_value (.seq .t_value) v4 v5)) "arguments_first_and_rest" (failed "arguments_first_and_rest" [v7.val,(@F.sym42 .t_value (.seq .t_value) v4 v5).val] (later (head (propagate "," [v4.val,v5.val] (head bad)))))⟩

theorem reject_0110 (v5 : E (.seq .t_value)) : ∃ v4 : E .t_value, v4.val.ok = false ∧ (@F.sym42 .t_value (.seq .t_value) v4 v5).val = .fault "," ∧ ¬ Safe (@F.sym42 .t_value (.seq .t_value) v4 v5) := by
  obtain ⟨v4,bad⟩ := value
  exact ⟨v4,bad,rejected (@F.sym42 .t_value (.seq .t_value) v4 v5) "," (failed "," [v4.val,v5.val] (head bad))⟩

theorem reject_0111 (v3 : E .t_object_loc) : ∃ v1 : E .t_state, v1.val.ok = false ∧ (@F.sym42 .t_object_loc .t_state v3 v1).val = .fault "," ∧ ¬ Safe (@F.sym42 .t_object_loc .t_state v3 v1) := by
  obtain ⟨v1,bad⟩ := state
  exact ⟨v1,bad,rejected (@F.sym42 .t_object_loc .t_state v3 v1) "," (failed "," [v3.val,v1.val] (later (head bad)))⟩

theorem reject_0112 (v0 : E .t_state) (v3 : E .t_object_loc) (v5 : E .t_attributes) : ∃ v1 : E .t_state, v1.val.ok = false ∧ (@F.object_set_property_5 v0 v3 (@F.lit27) v5 v1).val = .fault "object_set_property" ∧ ¬ Safe (@F.object_set_property_5 v0 v3 (@F.lit27) v5 v1) := by
  obtain ⟨v1,bad⟩ := state
  exact ⟨v1,bad,rejected (@F.object_set_property_5 v0 v3 (@F.lit27) v5 v1) "object_set_property" (failed "object_set_property" [v0.val,v3.val,(@F.lit27).val,v5.val,v1.val] (later (later (later (later (head bad))))))⟩

theorem reject_0113 (v0 : E .t_state) (v2 : E .t_object_loc) : ∃ v6 : E (.seq .t_value), v6.val.ok = false ∧ (@F.object_method_4 (.opt (.seq .t_value)) (@F.object_bound_args__0) v0 v2 (@F.Some_1 (.seq .t_value) v6)).val = .fault "object_method" ∧ ¬ Safe (@F.object_method_4 (.opt (.seq .t_value)) (@F.object_bound_args__0) v0 v2 (@F.Some_1 (.seq .t_value) v6)) := by
  obtain ⟨v6,bad⟩ := (singleton value)
  exact ⟨v6,bad,rejected (@F.object_method_4 (.opt (.seq .t_value)) (@F.object_bound_args__0) v0 v2 (@F.Some_1 (.seq .t_value) v6)) "object_method" (failed "object_method" [(@F.object_bound_args__0).val,v0.val,v2.val,(@F.Some_1 (.seq .t_value) v6).val] (later (later (later (head (propagate "Some" [v6.val] (head bad)))))))⟩

theorem reject_0114 : ∃ v6 : E (.seq .t_value), v6.val.ok = false ∧ (@F.Some_1 (.seq .t_value) v6).val = .fault "Some" ∧ ¬ Safe (@F.Some_1 (.seq .t_value) v6) := by
  obtain ⟨v6,bad⟩ := (singleton value)
  exact ⟨v6,bad,rejected (@F.Some_1 (.seq .t_value) v6) "Some" (failed "Some" [v6.val] (head bad))⟩

theorem reject_0115 (v0 : E .t_state) (v2 : E .t_object_loc) : ∃ v7 : E .t_value, v7.val.ok = false ∧ (@F.object_method_4 (.opt .t_value) (@F.object_bound_this__0) v0 v2 (@F.Some_1 .t_value v7)).val = .fault "object_method" ∧ ¬ Safe (@F.object_method_4 (.opt .t_value) (@F.object_bound_this__0) v0 v2 (@F.Some_1 .t_value v7)) := by
  obtain ⟨v7,bad⟩ := value
  exact ⟨v7,bad,rejected (@F.object_method_4 (.opt .t_value) (@F.object_bound_this__0) v0 v2 (@F.Some_1 .t_value v7)) "object_method" (failed "object_method" [(@F.object_bound_this__0).val,v0.val,v2.val,(@F.Some_1 .t_value v7).val] (later (later (later (head (propagate "Some" [v7.val] (head bad)))))))⟩

theorem reject_0116 : ∃ v7 : E .t_value, v7.val.ok = false ∧ (@F.Some_1 .t_value v7).val = .fault "Some" ∧ ¬ Safe (@F.Some_1 .t_value v7) := by
  obtain ⟨v7,bad⟩ := value
  exact ⟨v7,bad,rejected (@F.Some_1 .t_value v7) "Some" (failed "Some" [v7.val] (head bad))⟩

theorem reject_0117 (v0 : E .t_state) (v2 : E .t_object_loc) : ∃ v7 : E (.seq .t_value), v7.val.ok = false ∧ (@F.object_method_4 (.opt (.seq .t_value)) (@F.object_bound_args__0) v0 v2 (@F.Some_1 (.seq .t_value) v7)).val = .fault "object_method" ∧ ¬ Safe (@F.object_method_4 (.opt (.seq .t_value)) (@F.object_bound_args__0) v0 v2 (@F.Some_1 (.seq .t_value) v7)) := by
  obtain ⟨v7,bad⟩ := (singleton value)
  exact ⟨v7,bad,rejected (@F.object_method_4 (.opt (.seq .t_value)) (@F.object_bound_args__0) v0 v2 (@F.Some_1 (.seq .t_value) v7)) "object_method" (failed "object_method" [(@F.object_bound_args__0).val,v0.val,v2.val,(@F.Some_1 (.seq .t_value) v7).val] (later (later (later (head (propagate "Some" [v7.val] (head bad)))))))⟩

theorem reject_0118 : ∃ v7 : E (.seq .t_value), v7.val.ok = false ∧ (@F.Some_1 (.seq .t_value) v7).val = .fault "Some" ∧ ¬ Safe (@F.Some_1 (.seq .t_value) v7) := by
  obtain ⟨v7,bad⟩ := (singleton value)
  exact ⟨v7,bad,rejected (@F.Some_1 (.seq .t_value) v7) "Some" (failed "Some" [v7.val] (head bad))⟩

theorem reject_0119 (v4 : E .t_value) (v5 : E (.seq .t_value)) : ∃ v3 : E .t_value, v3.val.ok = false ∧ (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 v5)).val = .fault "::" ∧ ¬ Safe (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 v5)) := by
  obtain ⟨v3,bad⟩ := value
  exact ⟨v3,bad,rejected (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 v5)) "::" (failed "::" [v3.val,(@F.sym47 .t_value v4 v5).val] (head bad))⟩

theorem reject_0120 (v5 : E (.seq .t_value)) : ∃ v4 : E .t_value, v4.val.ok = false ∧ (@F.sym47 .t_value v4 v5).val = .fault "::" ∧ ¬ Safe (@F.sym47 .t_value v4 v5) := by
  obtain ⟨v4,bad⟩ := value
  exact ⟨v4,bad,rejected (@F.sym47 .t_value v4 v5) "::" (failed "::" [v4.val,v5.val] (head bad))⟩

theorem reject_0121 (v6 : E .t_object_loc) : ∃ v1 : E .t_state, v1.val.ok = false ∧ (@F.sym42 .t_object_loc .t_state v6 v1).val = .fault "," ∧ ¬ Safe (@F.sym42 .t_object_loc .t_state v6 v1) := by
  obtain ⟨v1,bad⟩ := state
  exact ⟨v1,bad,rejected (@F.sym42 .t_object_loc .t_state v6 v1) "," (failed "," [v6.val,v1.val] (later (head bad)))⟩

theorem reject_0122 (v0 : E .t_state) (v3 : E .t_object_loc) (v4 : E (.seq .t_value)) : ∃ v1 : E .t_state, v1.val.ok = false ∧ (@F.object_set_property_5 v0 v3 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0))) v1).val = .fault "object_set_property" ∧ ¬ Safe (@F.object_set_property_5 v0 v3 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0))) v1) := by
  obtain ⟨v1,bad⟩ := state
  exact ⟨v1,bad,rejected (@F.object_set_property_5 v0 v3 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0))) v1) "object_set_property" (failed "object_set_property" [v0.val,v3.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0))).val,v1.val] (later (later (later (later (head bad))))))⟩

theorem reject_0123 (v0 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (v6 : E .t_int) : ∃ v1 : E .t_state, v1.val.ok = false ∧ (@F.object_set_property_5 v0 v3 (@F.JsNumber_to_string_1 (@F.JsNumber_of_int_1 v6)) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0))) v1).val = .fault "object_set_property" ∧ ¬ Safe (@F.object_set_property_5 v0 v3 (@F.JsNumber_to_string_1 (@F.JsNumber_of_int_1 v6)) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0))) v1) := by
  obtain ⟨v1,bad⟩ := state
  exact ⟨v1,bad,rejected (@F.object_set_property_5 v0 v3 (@F.JsNumber_to_string_1 (@F.JsNumber_of_int_1 v6)) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0))) v1) "object_set_property" (failed "object_set_property" [v0.val,v3.val,(@F.JsNumber_to_string_1 (@F.JsNumber_of_int_1 v6)).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0))).val,v1.val] (later (later (later (later (head bad))))))⟩

theorem reject_0124 : ∃ v6 : E .t_number, v6.val.ok = false ∧ (@F.value_prim_1 (@F.prim_number_1 v6)).val = .fault "value_prim" ∧ ¬ Safe (@F.value_prim_1 (@F.prim_number_1 v6)) := by
  obtain ⟨v6,bad⟩ := number
  exact ⟨v6,bad,rejected (@F.value_prim_1 (@F.prim_number_1 v6)) "value_prim" (failed "value_prim" [(@F.prim_number_1 v6).val] (head (propagate "prim_number" [v6.val] (head bad))))⟩

theorem reject_0125 : ∃ v6 : E .t_number, v6.val.ok = false ∧ (@F.prim_number_1 v6).val = .fault "prim_number" ∧ ¬ Safe (@F.prim_number_1 v6) := by
  obtain ⟨v6,bad⟩ := number
  exact ⟨v6,bad,rejected (@F.prim_number_1 v6) "prim_number" (failed "prim_number" [v6.val] (head bad))⟩

theorem reject_0126 (v0 : E .t_state) (v4 : E .t_object_loc) (v5 : E .t_value) : ∃ v1 : E .t_state, v1.val.ok = false ∧ (@F.object_set_property_5 v0 v4 (@F.lit3) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0))) v1).val = .fault "object_set_property" ∧ ¬ Safe (@F.object_set_property_5 v0 v4 (@F.lit3) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0))) v1) := by
  obtain ⟨v1,bad⟩ := state
  exact ⟨v1,bad,rejected (@F.object_set_property_5 v0 v4 (@F.lit3) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0))) v1) "object_set_property" (failed "object_set_property" [v0.val,v4.val,(@F.lit3).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0))).val,v1.val] (later (later (later (later (head bad))))))⟩

theorem reject_0127 (v1 : E .t_state) (v4 : E .t_object_loc) : ∃ v2 : E .t_state, v2.val.ok = false ∧ (@F.object_set_property_5 v1 v4 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0))) v2).val = .fault "object_set_property" ∧ ¬ Safe (@F.object_set_property_5 v1 v4 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0))) v2) := by
  obtain ⟨v2,bad⟩ := state
  exact ⟨v2,bad,rejected (@F.object_set_property_5 v1 v4 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0))) v2) "object_set_property" (failed "object_set_property" [v1.val,v4.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0))).val,v2.val] (later (later (later (later (head bad))))))⟩

theorem reject_0128 : ∃ v5 : E .t_number, v5.val.ok = false ∧ (@F.value_prim_1 (@F.prim_number_1 v5)).val = .fault "value_prim" ∧ ¬ Safe (@F.value_prim_1 (@F.prim_number_1 v5)) := by
  obtain ⟨v5,bad⟩ := number
  exact ⟨v5,bad,rejected (@F.value_prim_1 (@F.prim_number_1 v5)) "value_prim" (failed "value_prim" [(@F.prim_number_1 v5).val] (head (propagate "prim_number" [v5.val] (head bad))))⟩

theorem reject_0129 : ∃ v5 : E .t_number, v5.val.ok = false ∧ (@F.prim_number_1 v5).val = .fault "prim_number" ∧ ¬ Safe (@F.prim_number_1 v5) := by
  obtain ⟨v5,bad⟩ := number
  exact ⟨v5,bad,rejected (@F.prim_number_1 v5) "prim_number" (failed "prim_number" [v5.val] (head bad))⟩

theorem reject_0130 (v0 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_int) : ∃ v1 : E .t_state, v1.val.ok = false ∧ (@F.object_set_property_5 v0 v3 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0))) v1).val = .fault "object_set_property" ∧ ¬ Safe (@F.object_set_property_5 v0 v3 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0))) v1) := by
  obtain ⟨v1,bad⟩ := state
  exact ⟨v1,bad,rejected (@F.object_set_property_5 v0 v3 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0))) v1) "object_set_property" (failed "object_set_property" [v0.val,v3.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0))).val,v1.val] (later (later (later (later (head bad))))))⟩

theorem reject_0131 (v4 : E (.seq .t_value)) : ∃ v5 : E .t_value, v5.val.ok = false ∧ (@F.arguments_from_2 v4 (@F.sym47 .t_value v5 (@F.nil_0 .t_value))).val = .fault "arguments_from" ∧ ¬ Safe (@F.arguments_from_2 v4 (@F.sym47 .t_value v5 (@F.nil_0 .t_value))) := by
  obtain ⟨v5,bad⟩ := value
  exact ⟨v5,bad,rejected (@F.arguments_from_2 v4 (@F.sym47 .t_value v5 (@F.nil_0 .t_value))) "arguments_from" (failed "arguments_from" [v4.val,(@F.sym47 .t_value v5 (@F.nil_0 .t_value)).val] (later (head (propagate "::" [v5.val,(@F.nil_0 .t_value).val] (head bad)))))⟩

theorem reject_0132 : ∃ v5 : E .t_value, v5.val.ok = false ∧ (@F.sym47 .t_value v5 (@F.nil_0 .t_value)).val = .fault "::" ∧ ¬ Safe (@F.sym47 .t_value v5 (@F.nil_0 .t_value)) := by
  obtain ⟨v5,bad⟩ := value
  exact ⟨v5,bad,rejected (@F.sym47 .t_value v5 (@F.nil_0 .t_value)) "::" (failed "::" [v5.val,(@F.nil_0 .t_value).val] (head bad))⟩

theorem reject_0133 (v0 : E .t_state) (v3 : E .t_object_loc) : ∃ v4 : E .t_string, v4.val.ok = false ∧ (@F.object_method_4 .t_string (@F.object_class__0) v0 v3 v4).val = .fault "object_method" ∧ ¬ Safe (@F.object_method_4 .t_string (@F.object_class__0) v0 v3 v4) := by
  obtain ⟨v4,bad⟩ := text
  exact ⟨v4,bad,rejected (@F.object_method_4 .t_string (@F.object_class__0) v0 v3 v4) "object_method" (failed "object_method" [(@F.object_class__0).val,v0.val,v3.val,v4.val] (later (later (later (head bad)))))⟩

theorem reject_0134 (v6 : E (.seq .t_value)) : ∃ v7 : E .t_value, v7.val.ok = false ∧ (@F.arguments_from_2 v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))).val = .fault "arguments_from" ∧ ¬ Safe (@F.arguments_from_2 v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))) := by
  obtain ⟨v7,bad⟩ := value
  exact ⟨v7,bad,rejected (@F.arguments_from_2 v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))) "arguments_from" (failed "arguments_from" [v6.val,(@F.sym47 .t_value v7 (@F.nil_0 .t_value)).val] (later (head (propagate "::" [v7.val,(@F.nil_0 .t_value).val] (head bad)))))⟩

theorem reject_0135 (v2 : E (.seq .t_value)) : ∃ v5 : E .t_value, v5.val.ok = false ∧ (@F.arguments_from_2 v2 (@F.sym47 .t_value v5 (@F.nil_0 .t_value))).val = .fault "arguments_from" ∧ ¬ Safe (@F.arguments_from_2 v2 (@F.sym47 .t_value v5 (@F.nil_0 .t_value))) := by
  obtain ⟨v5,bad⟩ := value
  exact ⟨v5,bad,rejected (@F.arguments_from_2 v2 (@F.sym47 .t_value v5 (@F.nil_0 .t_value))) "arguments_from" (failed "arguments_from" [v2.val,(@F.sym47 .t_value v5 (@F.nil_0 .t_value)).val] (later (head (propagate "::" [v5.val,(@F.nil_0 .t_value).val] (head bad)))))⟩

theorem reject_0136 (v3 : E (.seq .t_value)) : ∃ v2 : E .t_value, v2.val.ok = false ∧ (@F.arguments_from_2 v3 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))).val = .fault "arguments_from" ∧ ¬ Safe (@F.arguments_from_2 v3 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) := by
  obtain ⟨v2,bad⟩ := value
  exact ⟨v2,bad,rejected (@F.arguments_from_2 v3 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) "arguments_from" (failed "arguments_from" [v3.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (later (head (propagate "::" [v2.val,(@F.nil_0 .t_value).val] (head bad)))))⟩

theorem reject_0137 : ∃ v7 : E .t_object, v7.val.ok = false ∧ (@F.object_proto__1 v7).val = .fault "object_proto_" ∧ ¬ Safe (@F.object_proto__1 v7) := by
  obtain ⟨v7,bad⟩ := obj
  exact ⟨v7,bad,rejected (@F.object_proto__1 v7) "object_proto_" (failed "object_proto_" [v7.val] (head bad))⟩

theorem reject_0138 (v5 : E .t_object_loc) : ∃ v2 : E .t_state, v2.val.ok = false ∧ (@F.sym42 .t_object_loc .t_state v5 v2).val = .fault "," ∧ ¬ Safe (@F.sym42 .t_object_loc .t_state v5 v2) := by
  obtain ⟨v2,bad⟩ := state
  exact ⟨v2,bad,rejected (@F.sym42 .t_object_loc .t_state v5 v2) "," (failed "," [v5.val,v2.val] (later (head bad)))⟩

theorem reject_0139 (v2 : E .t_state) (v5 : E .t_object_loc) (v6 : E .t_string) : ∃ v3 : E .t_state, v3.val.ok = false ∧ (@F.object_set_property_5 v2 v5 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))))) v3).val = .fault "object_set_property" ∧ ¬ Safe (@F.object_set_property_5 v2 v5 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))))) v3) := by
  obtain ⟨v3,bad⟩ := state
  exact ⟨v3,bad,rejected (@F.object_set_property_5 v2 v5 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))))) v3) "object_set_property" (failed "object_set_property" [v2.val,v5.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))))).val,v3.val] (later (later (later (later (head bad))))))⟩

theorem reject_0140 (v0 : E .t_state) (v2 : E .t_object_loc) : ∃ v3 : E .t_value, v3.val.ok = false ∧ (@F.object_prim_value_3 v0 v2 v3).val = .fault "object_prim_value" ∧ ¬ Safe (@F.object_prim_value_3 v0 v2 v3) := by
  obtain ⟨v3,bad⟩ := value
  exact ⟨v3,bad,rejected (@F.object_prim_value_3 v0 v2 v3) "object_prim_value" (failed "object_prim_value" [v0.val,v2.val,v3.val] (later (later (head bad))))⟩

theorem reject_0141 (v1 : E .t_object_loc) : ∃ v3 : E .t_state, v3.val.ok = false ∧ (@F.sym42 .t_object_loc .t_state v1 v3).val = .fault "," ∧ ¬ Safe (@F.sym42 .t_object_loc .t_state v1 v3) := by
  obtain ⟨v3,bad⟩ := state
  exact ⟨v3,bad,rejected (@F.sym42 .t_object_loc .t_state v1 v3) "," (failed "," [v1.val,v3.val] (later (head bad)))⟩

theorem reject_0142 (v0 : E .t_state) (v2 : E .t_value) : ∃ v6 : E .t_bool, v6.val.ok = false ∧ (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 v6)).val = .fault "value_viewable_as" ∧ ¬ Safe (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 v6)) := by
  obtain ⟨v6,bad⟩ := flag
  exact ⟨v6,bad,rejected (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 v6)) "value_viewable_as" (failed "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 v6).val] (later (later (later (head (propagate "prim_bool" [v6.val] (head bad)))))))⟩

theorem reject_0143 : ∃ v6 : E .t_bool, v6.val.ok = false ∧ (@F.prim_bool_1 v6).val = .fault "prim_bool" ∧ ¬ Safe (@F.prim_bool_1 v6) := by
  obtain ⟨v6,bad⟩ := flag
  exact ⟨v6,bad,rejected (@F.prim_bool_1 v6) "prim_bool" (failed "prim_bool" [v6.val] (head bad))⟩

theorem reject_0144 (v0 : E .t_state) (v2 : E .t_value) : ∃ local0 : E .t_bool, local0.val.ok = false ∧ (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 local0)).val = .fault "value_viewable_as" ∧ ¬ Safe (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 local0)) := by
  obtain ⟨local0,bad⟩ := flag
  exact ⟨local0,bad,rejected (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 local0)) "value_viewable_as" (failed "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 local0).val] (later (later (later (head (propagate "prim_bool" [local0.val] (head bad)))))))⟩

theorem reject_0145 : ∃ local0 : E .t_bool, local0.val.ok = false ∧ (@F.prim_bool_1 local0).val = .fault "prim_bool" ∧ ¬ Safe (@F.prim_bool_1 local0) := by
  obtain ⟨local0,bad⟩ := flag
  exact ⟨local0,bad,rejected (@F.prim_bool_1 local0) "prim_bool" (failed "prim_bool" [local0.val] (head bad))⟩

theorem reject_0146 (v0 : E .t_state) (v2 : E .t_value) : ∃ v4 : E .t_bool, v4.val.ok = false ∧ (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 v4)).val = .fault "value_viewable_as" ∧ ¬ Safe (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 v4)) := by
  obtain ⟨v4,bad⟩ := flag
  exact ⟨v4,bad,rejected (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 v4)) "value_viewable_as" (failed "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 v4).val] (later (later (later (head (propagate "prim_bool" [v4.val] (head bad)))))))⟩

theorem reject_0147 : ∃ v4 : E .t_bool, v4.val.ok = false ∧ (@F.prim_bool_1 v4).val = .fault "prim_bool" ∧ ¬ Safe (@F.prim_bool_1 v4) := by
  obtain ⟨v4,bad⟩ := flag
  exact ⟨v4,bad,rejected (@F.prim_bool_1 v4) "prim_bool" (failed "prim_bool" [v4.val] (head bad))⟩

theorem reject_0148 (v0 : E .t_state) (v2 : E .t_value) : ∃ v4 : E .t_number, v4.val.ok = false ∧ (@F.value_viewable_as_4 (@F.lit11) v0 v2 (@F.prim_number_1 v4)).val = .fault "value_viewable_as" ∧ ¬ Safe (@F.value_viewable_as_4 (@F.lit11) v0 v2 (@F.prim_number_1 v4)) := by
  obtain ⟨v4,bad⟩ := number
  exact ⟨v4,bad,rejected (@F.value_viewable_as_4 (@F.lit11) v0 v2 (@F.prim_number_1 v4)) "value_viewable_as" (failed "value_viewable_as" [(@F.lit11).val,v0.val,v2.val,(@F.prim_number_1 v4).val] (later (later (later (head (propagate "prim_number" [v4.val] (head bad)))))))⟩

theorem reject_0149 : ∃ v4 : E .t_number, v4.val.ok = false ∧ (@F.prim_number_1 v4).val = .fault "prim_number" ∧ ¬ Safe (@F.prim_number_1 v4) := by
  obtain ⟨v4,bad⟩ := number
  exact ⟨v4,bad,rejected (@F.prim_number_1 v4) "prim_number" (failed "prim_number" [v4.val] (head bad))⟩

theorem reject_0150 (v0 : E .t_state) (v2 : E .t_value) : ∃ local0 : E .t_number, local0.val.ok = false ∧ (@F.value_viewable_as_4 (@F.lit11) v0 v2 (@F.prim_number_1 local0)).val = .fault "value_viewable_as" ∧ ¬ Safe (@F.value_viewable_as_4 (@F.lit11) v0 v2 (@F.prim_number_1 local0)) := by
  obtain ⟨local0,bad⟩ := number
  exact ⟨local0,bad,rejected (@F.value_viewable_as_4 (@F.lit11) v0 v2 (@F.prim_number_1 local0)) "value_viewable_as" (failed "value_viewable_as" [(@F.lit11).val,v0.val,v2.val,(@F.prim_number_1 local0).val] (later (later (later (head (propagate "prim_number" [local0.val] (head bad)))))))⟩

theorem reject_0151 : ∃ local0 : E .t_number, local0.val.ok = false ∧ (@F.prim_number_1 local0).val = .fault "prim_number" ∧ ¬ Safe (@F.prim_number_1 local0) := by
  obtain ⟨local0,bad⟩ := number
  exact ⟨local0,bad,rejected (@F.prim_number_1 local0) "prim_number" (failed "prim_number" [local0.val] (head bad))⟩

theorem reject_0152 (v5 : E .t_object_loc) : ∃ v6 : E .t_state, v6.val.ok = false ∧ (@F.sym42 .t_object_loc .t_state v5 v6).val = .fault "," ∧ ¬ Safe (@F.sym42 .t_object_loc .t_state v5 v6) := by
  obtain ⟨v6,bad⟩ := state
  exact ⟨v6,bad,rejected (@F.sym42 .t_object_loc .t_state v5 v6) "," (failed "," [v5.val,v6.val] (later (head bad)))⟩

theorem reject_0153 (v1 : E .t_state) (v4 : E .t_object_loc) (v5 : E .t_string) : ∃ v2 : E .t_state, v2.val.ok = false ∧ (@F.object_set_property_5 v1 v4 (@F.lit28) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0))) v2).val = .fault "object_set_property" ∧ ¬ Safe (@F.object_set_property_5 v1 v4 (@F.lit28) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0))) v2) := by
  obtain ⟨v2,bad⟩ := state
  exact ⟨v2,bad,rejected (@F.object_set_property_5 v1 v4 (@F.lit28) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0))) v2) "object_set_property" (failed "object_set_property" [v1.val,v4.val,(@F.lit28).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0))).val,v2.val] (later (later (later (later (head bad))))))⟩

theorem reject_0154 : ∃ v4 : E .t_out, v4.val.ok = false ∧ (@F.Some_1 .t_out v4).val = .fault "Some" ∧ ¬ Safe (@F.Some_1 .t_out v4) := by
  obtain ⟨v4,bad⟩ := outcome
  exact ⟨v4,bad,rejected (@F.Some_1 .t_out v4) "Some" (failed "Some" [v4.val] (head bad))⟩

theorem reject_0155 (v0 : E .t_state) (v2 : E .t_object_loc) : ∃ v4 : E .t_builtin_get_own_prop, v4.val.ok = false ∧ (@F.object_method_4 .t_builtin_get_own_prop (@F.object_get_own_prop__0) v0 v2 v4).val = .fault "object_method" ∧ ¬ Safe (@F.object_method_4 .t_builtin_get_own_prop (@F.object_get_own_prop__0) v0 v2 v4) := by
  obtain ⟨v4,bad⟩ := read
  exact ⟨v4,bad,rejected (@F.object_method_4 .t_builtin_get_own_prop (@F.object_get_own_prop__0) v0 v2 v4) "object_method" (failed "object_method" [(@F.object_get_own_prop__0).val,v0.val,v2.val,v4.val] (later (later (later (head bad)))))⟩

theorem reject_0156 (v0 : E .t_state) (v2 : E .t_object_loc) (v3 : E .t_string) : ∃ v4 : E (.opt .t_attributes), v4.val.ok = false ∧ (@F.object_property_4 v0 v2 v3 v4).val = .fault "object_property" ∧ ¬ Safe (@F.object_property_4 v0 v2 v3 v4) := by
  obtain ⟨v4,bad⟩ := (optional attrs)
  exact ⟨v4,bad,rejected (@F.object_property_4 v0 v2 v3 v4) "object_property" (failed "object_property" [v0.val,v2.val,v3.val,v4.val] (later (later (later (head bad)))))⟩

theorem reject_0157 (v1 : E .t_state) (v3 : E .t_object_loc) : ∃ v4 : E .t_string, v4.val.ok = false ∧ (@F.object_prim_value_3 v1 v3 (@F.value_prim_1 (@F.prim_string_1 v4))).val = .fault "object_prim_value" ∧ ¬ Safe (@F.object_prim_value_3 v1 v3 (@F.value_prim_1 (@F.prim_string_1 v4))) := by
  obtain ⟨v4,bad⟩ := text
  exact ⟨v4,bad,rejected (@F.object_prim_value_3 v1 v3 (@F.value_prim_1 (@F.prim_string_1 v4))) "object_prim_value" (failed "object_prim_value" [v1.val,v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val] (later (later (head (propagate "value_prim" [(@F.prim_string_1 v4).val] (head (propagate "prim_string" [v4.val] (head bad))))))))⟩

theorem reject_0158 : ∃ v4 : E .t_string, v4.val.ok = false ∧ (@F.prim_string_1 v4).val = .fault "prim_string" ∧ ¬ Safe (@F.prim_string_1 v4) := by
  obtain ⟨v4,bad⟩ := text
  exact ⟨v4,bad,rejected (@F.prim_string_1 v4) "prim_string" (failed "prim_string" [v4.val] (head bad))⟩

theorem reject_0159 : ∃ v4 : E .t_string, v4.val.ok = false ∧ (@F.value_prim_1 (@F.prim_string_1 v4)).val = .fault "value_prim" ∧ ¬ Safe (@F.value_prim_1 (@F.prim_string_1 v4)) := by
  obtain ⟨v4,bad⟩ := text
  exact ⟨v4,bad,rejected (@F.value_prim_1 (@F.prim_string_1 v4)) "value_prim" (failed "value_prim" [(@F.prim_string_1 v4).val] (head (propagate "prim_string" [v4.val] (head bad))))⟩

theorem reject_0160 (v1 : E .t_state) (v3 : E .t_object_loc) : ∃ v5 : E .t_value, v5.val.ok = false ∧ (@F.object_proto_3 v1 v3 v5).val = .fault "object_proto" ∧ ¬ Safe (@F.object_proto_3 v1 v3 v5) := by
  obtain ⟨v5,bad⟩ := value
  exact ⟨v5,bad,rejected (@F.object_proto_3 v1 v3 v5) "object_proto" (failed "object_proto" [v1.val,v3.val,v5.val] (later (later (head bad))))⟩

theorem reject_0161 (v0 : E .t_state) (v2 : E .t_object_loc) : ∃ v4 : E .t_string, v4.val.ok = false ∧ (@F.object_method_4 .t_string (@F.object_class__0) v0 v2 v4).val = .fault "object_method" ∧ ¬ Safe (@F.object_method_4 .t_string (@F.object_class__0) v0 v2 v4) := by
  obtain ⟨v4,bad⟩ := text
  exact ⟨v4,bad,rejected (@F.object_method_4 .t_string (@F.object_class__0) v0 v2 v4) "object_method" (failed "object_method" [(@F.object_class__0).val,v0.val,v2.val,v4.val] (later (later (later (head bad)))))⟩

end JsProof.JSCert.Typed.Rejected
