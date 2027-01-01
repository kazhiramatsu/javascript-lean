import JRoute0
import JRoute1
import JRoute2
import JRoute3
import JRoute4
import JRoute5
import JValid
import JSyntaxProof
namespace JsProof.JSCert.Typed.Total
open Concrete
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
open Values Objects
private theorem picked {z : T} {w : Option T} {k : String}
    (ok : z.ok = true) (route : w = some z) : (w.getD (.fault k)).ok = true := by
  rw [route]
  exact ok
theorem total_callable_3 (x0 : E .t_state) (x1 : E .t_value) (x2 : E (.opt .t_call)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.callable_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="callable") (xs:=[x0.val, x1.val, x2.val]) r142 (by simp [h0, h1, h2])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_decl_env_record_binds_4 (x0 : E .t_decl_env_record) (x1 : E .t_string) (x2 : E .t_mutability) (x3 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.decl_env_record_binds_4 x0 x1 x2 x3) := by
  apply safe
  apply calcOp (k:="decl_env_record_binds") (xs:=[x0.val, x1.val, x2.val, x3.val]) r155 (by simp [h0, h1, h2, h3])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_decl_env_record_indom_2 (x0 : E .t_decl_env_record) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.decl_env_record_indom_2 x0 x1) := by
  apply safe
  apply calcOp (k:="decl_env_record_indom") (xs:=[x0.val, x1.val]) r156 (by simp [h0, h1])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_decl_env_record_rem_2 (x0 : E .t_decl_env_record) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.decl_env_record_rem_2 x0 x1) := by
  apply safe
  apply calcOp (k:="decl_env_record_rem") (xs:=[x0.val, x1.val]) r157 (by simp [h0, h1])
  exact okRemove h0 x1.val
theorem total_env_loc_global_env_record_0 : Safe (@F.env_loc_global_env_record_0) := by
  apply safe
  apply calcOp (k:="env_loc_global_env_record") (xs:=[]) r178 (rfl)
  change (T.z _).ok = true
  simp [T.ok]
theorem total_env_record_binds_3 (x0 : E .t_state) (x1 : E .t_env_loc) (x2 : E .t_env_record) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.env_record_binds_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="env_record_binds") (xs:=[x0.val, x1.val, x2.val]) r179 (by simp [h0, h1, h2])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_env_record_write_3 (x0 : E .t_state) (x1 : E .t_env_loc) (x2 : E .t_env_record) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (len : 1 < x0.val.args.length) : Safe (@F.env_record_write_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="env_record_write") (xs:=[x0.val, x1.val, x2.val]) r182 (by simp [h0, h1, h2])
  exact envWriteOK h0 h1 h2 len
theorem total_env_record_write_decl_env_5 (x0 : E .t_state) (x1 : E .t_env_loc) (x2 : E .t_string) (x3 : E .t_mutability) (x4 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (len : 1 < x0.val.args.length) (mapped : Mapped (x0.val.atN 1)) (decl : (getKey (x0.val.atN 1) x1.val).tag = "env_record_decl" → 0 < (getKey (x0.val.atN 1) x1.val).args.length) : Safe (@F.env_record_write_decl_env_5 x0 x1 x2 x3 x4) := by
  apply safe
  apply calcOp (k:="env_record_write_decl_env") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r183 (by simp [h0, h1, h2, h3, h4])
  exact writeDeclOK h0 h1 h2 h3 h4 len mapped decl
theorem total_execution_ctx_intro_same_3 (x0 : E (.seq .t_env_loc)) (x1 : E .t_value) (x2 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.execution_ctx_intro_same_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="execution_ctx_intro_same") (xs:=[x0.val, x1.val, x2.val]) r187 (by simp [h0, h1, h2])
  change (ctx x0.val x0.val x1.val x2.val).ok = true
  simp [ctx,T.ok,h0,h1,h2]
theorem total_execution_ctx_lexical_env_1 (x0 : E .t_execution_ctx) (h0 : x0.val.ok = true) (len0 : 0 < x0.val.args.length) : Safe (@F.execution_ctx_lexical_env_1 x0) := by
  apply safe
  apply calcOp (k:="execution_ctx_lexical_env") (xs:=[x0.val]) r188 (by simp [h0])
  exact (okAt h0 len0)
theorem total_execution_ctx_variable_env_1 (x0 : E .t_execution_ctx) (h0 : x0.val.ok = true) (len0 : 1 < x0.val.args.length) : Safe (@F.execution_ctx_variable_env_1 x0) := by
  apply safe
  apply calcOp (k:="execution_ctx_variable_env") (xs:=[x0.val]) r191 (by simp [h0])
  exact (okAt h0 len0)
theorem total_execution_ctx_strict_1 (x0 : E .t_execution_ctx) (h0 : x0.val.ok = true) (len0 : 3 < x0.val.args.length) : Safe (@F.execution_ctx_strict_1 x0) := by
  apply safe
  apply calcOp (k:="execution_ctx_strict") (xs:=[x0.val]) r189 (by simp [h0])
  exact (okAt h0 len0)
theorem total_execution_ctx_this_binding_1 (x0 : E .t_execution_ctx) (h0 : x0.val.ok = true) (len0 : 2 < x0.val.args.length) : Safe (@F.execution_ctx_this_binding_1 x0) := by
  apply safe
  apply calcOp (k:="execution_ctx_this_binding") (xs:=[x0.val]) r190 (by simp [h0])
  exact (okAt h0 len0)
theorem total_execution_ctx_with_lex_2 (x0 : E .t_execution_ctx) (x1 : E (.seq .t_env_loc)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.execution_ctx_with_lex_2 x0 x1) := by
  apply safe
  apply calcOp (k:="execution_ctx_with_lex") (xs:=[x0.val, x1.val]) r192 (by simp [h0, h1])
  exact setOK 0 h0 h1
theorem total_execution_ctx_with_lex_same_2 (x0 : E .t_execution_ctx) (x1 : E (.seq .t_env_loc)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.execution_ctx_with_lex_same_2 x0 x1) := by
  apply safe
  apply calcOp (k:="execution_ctx_with_lex_same") (xs:=[x0.val, x1.val]) r193 (by simp [h0, h1])
  exact setOK 1 (setOK 0 h0 h1) h1
theorem total_is_callable_2 (x0 : E .t_state) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.is_callable_2 x0 x1) := by
  apply safe
  apply calcOp (k:="is_callable") (xs:=[x0.val, x1.val]) r300 (by simp [h0, h1])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_lexical_env_alloc_decl_2 (x0 : E .t_state) (x1 : E (.seq .t_env_loc)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (len : 2 < x0.val.args.length) (i : Int) (next : x0.val.atN 2 = .z i) : Safe (@F.lexical_env_alloc_decl_2 x0 x1) := by
  apply safe
  apply calcOp (k:="lexical_env_alloc_decl") (xs:=[x0.val, x1.val]) r306 (by simp [h0, h1])
  exact allocOK h0 h1 (e:=envDecl nilV) (by simp [envDecl,T.ok,nilV,goodAtom]) len next
theorem total_lexical_env_alloc_object_4 (x0 : E .t_state) (x1 : E (.seq .t_env_loc)) (x2 : E .t_object_loc) (x3 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (len : 2 < x0.val.args.length) (i : Int) (next : x0.val.atN 2 = .z i) : Safe (@F.lexical_env_alloc_object_4 x0 x1 x2 x3) := by
  apply safe
  apply calcOp (k:="lexical_env_alloc_object") (xs:=[x0.val, x1.val, x2.val, x3.val]) r307 (by simp [h0, h1, h2, h3])
  exact allocOK h0 h1 (e:=envObj x2.val x3.val) (by simp [envObj,T.ok,h2,h3]) len next
theorem total_mutability_is_mutable_1 (x0 : E .t_mutability) (h0 : x0.val.ok = true) : Safe (@F.mutability_is_mutable_1 x0) := by
  apply safe
  apply calcOp (k:="mutability_is_mutable") (xs:=[x0.val]) r312 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_mutability_of_bool_1 (x0 : E .t_bool) (h0 : x0.val.ok = true) : Safe (@F.mutability_of_bool_1 x0) := by
  apply safe
  apply calcOp (k:="mutability_of_bool") (xs:=[x0.val]) r313 (by simp [h0])
  exact goodAtom _
theorem total_object_alloc_2 (x0 : E .t_state) (x1 : E .t_object) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (objs env : T) (i : Int) (e0 : x0.val = .node "state" [objs,env,.z i]) : Safe (@F.object_alloc_2 x0 x1) := by
  apply safe
  apply calcOp (k:="object_alloc") (xs:=[x0.val, x1.val]) r323 (by simp [h0, h1])
  rw [e0]
  rw [e0] at h0
  change (pair (loc (i.toNat+65536)) (store ((T.node "state" [objs,env,.z i]).replaceAt 2 (.z (i+1))) (loc (i.toNat+65536)) x1.val)).ok = true
  have hs := setOK 2 h0 (v:=.z (i+1)) (by simp [T.ok])
  have hl : (loc (i.toNat+65536)).ok = true := by simp [loc,T.ok]
  have hu := storeOK hs hl h1 (by simp [T.replaceAt,T.args])
  simp [pair,T.ok,hu,hl]
theorem total_object_binds_3 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E .t_object) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.object_binds_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="object_binds") (xs:=[x0.val, x1.val, x2.val]) r324 (by simp [h0, h1, h2])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_object_class_3 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.object_class_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="object_class") (xs:=[x0.val, x1.val, x2.val]) r329 (by simp [h0, h1, h2])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_object_extensible_3 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.object_extensible_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="object_extensible") (xs:=[x0.val, x1.val, x2.val]) r337 (by simp [h0, h1, h2])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_object_for_args_object_6 (x0 : E .t_object) (x1 : E .t_object_loc) (x2 : E .t_builtin_get) (x3 : E .t_builtin_get_own_prop) (x4 : E .t_builtin_define_own_prop) (x5 : E .t_builtin_delete) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (obj : IsObj x0.val) : Safe (@F.object_for_args_object_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  apply calcOp (k:="object_for_args_object") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r339 (by simp [h0, h1, h2, h3, h4, h5])
  refine picked ((obj.slots [("object_parameter_map_",present x1.val), ("object_get_",x2.val), ("object_get_own_prop_",x3.val), ("object_define_own_prop_",x4.val), ("object_delete_",x5.val)] (by simp [present,T.ok,h1, h2, h3, h4, h5])).clean) ?_
  rfl
theorem total_object_for_array_2 (x0 : E .t_object) (x1 : E .t_builtin_define_own_prop) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (obj : IsObj x0.val) : Safe (@F.object_for_array_2 x0 x1) := by
  apply safe
  apply calcOp (k:="object_for_array") (xs:=[x0.val, x1.val]) r340 (by simp [h0, h1])
  exact (obj.slotSet "object_define_own_prop_" h1).clean
theorem total_object_heap_set_extensible_4 (x0 : E .t_bool) (x1 : E .t_state) (x2 : E .t_object_loc) (x3 : E .t_state) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.object_heap_set_extensible_4 x0 x1 x2 x3) := by
  apply safe
  apply calcOp (k:="object_heap_set_extensible") (xs:=[x0.val, x1.val, x2.val, x3.val]) r348 (by simp [h0, h1, h2, h3])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_object_method_4 {a : Ty} (x0 : E (.slot a)) (x1 : E .t_state) (x2 : E .t_object_loc) (x3 : E a) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.object_method_4 a x0 x1 x2 x3) := by
  apply safe
  apply calcOp (k:="object_method") (xs:=[x0.val, x1.val, x2.val, x3.val]) r349 (by simp [h0, h1, h2, h3])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_object_new_2 (x0 : E .t_value) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.object_new_2 x0 x1) := by
  apply safe
  apply calcOp (k:="object_new") (xs:=[x0.val, x1.val]) r350 (by simp [h0, h1])
  exact (newOK x0.val h1).clean
theorem total_object_prim_value_3 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.object_prim_value_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="object_prim_value") (xs:=[x0.val, x1.val, x2.val]) r352 (by simp [h0, h1, h2])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_object_proto_3 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.object_proto_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="object_proto") (xs:=[x0.val, x1.val, x2.val]) r357 (by simp [h0, h1, h2])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_object_properties_enumerable_keys_as_list_3 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E (.seq .t_string)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.object_properties_enumerable_keys_as_list_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="object_properties_enumerable_keys_as_list") (xs:=[x0.val, x1.val, x2.val]) r354 (by simp [h0, h1, h2])
  exact ownKeysOK x0.val x1.val x2.val true
theorem total_object_properties_keys_as_list_3 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E (.seq .t_string)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.object_properties_keys_as_list_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="object_properties_keys_as_list") (xs:=[x0.val, x1.val, x2.val]) r355 (by simp [h0, h1, h2])
  exact ownKeysOK x0.val x1.val x2.val false
theorem total_object_property_4 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E (.opt .t_attributes)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (u2 : List Nat) (e2 : x2.val = units u2) : Safe (@F.object_property_4 x0 x1 x2 x3) := by
  apply safe
  apply calcOp (k:="object_property") (xs:=[x0.val, x1.val, x2.val, x3.val]) r356 (by simp [h0, h1, h2, h3])
  rw [e2]
  exact propertyOK _ _ _ _
theorem total_object_rem_property_4 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E .t_state) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (u2 : List Nat) (e2 : x2.val = units u2) : Safe (@F.object_rem_property_4 x0 x1 x2 x3) := by
  apply safe
  apply calcOp (k:="object_rem_property") (xs:=[x0.val, x1.val, x2.val, x3.val]) r360 (by simp [h0, h1, h2, h3])
  rw [e2]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_object_set_class_2 (x0 : E .t_object) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.object_set_class_2 x0 x1) := by
  apply safe
  apply calcOp (k:="object_set_class") (xs:=[x0.val, x1.val]) r362 (by simp [h0, h1])
  exact setOK 1 h0 h1
theorem total_object_set_extensible_2 (x0 : E .t_object) (x1 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (obj : IsObj x0.val) : Safe (@F.object_set_extensible_2 x0 x1) := by
  apply safe
  apply calcOp (k:="object_set_extensible") (xs:=[x0.val, x1.val]) r363 (by simp [h0, h1])
  exact (obj.modified _).clean
theorem total_object_with_extension_2 (x0 : E .t_object) (x1 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (obj : IsObj x0.val) : Safe (@F.object_with_extension_2 x0 x1) := by
  apply safe
  apply calcOp (k:="object_with_extension") (xs:=[x0.val, x1.val]) r368 (by simp [h0, h1])
  exact (obj.modified _).clean
theorem total_object_set_property_5 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E .t_attributes) (x4 : E .t_state) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (u2 : List Nat) (e2 : x2.val = units u2) (u3 : Objects.Descriptor) (e3 : x3.val = .attr u3) : Safe (@F.object_set_property_5 x0 x1 x2 x3 x4) := by
  apply safe
  apply calcOp (k:="object_set_property") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r364 (by simp [h0, h1, h2, h3, h4])
  rw [e2, e3]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_object_set_proto_2 (x0 : E .t_object) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (obj : IsObj x0.val) : Safe (@F.object_set_proto_2 x0 x1) := by
  apply safe
  apply calcOp (k:="object_set_proto") (xs:=[x0.val, x1.val]) r365 (by simp [h0, h1])
  exact (obj.modified _).clean
theorem total_object_with_primitive_value_2 (x0 : E .t_object) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (obj : IsObj x0.val) : Safe (@F.object_with_primitive_value_2 x0 x1) := by
  apply safe
  apply calcOp (k:="object_with_primitive_value") (xs:=[x0.val, x1.val]) r372 (by simp [h0, h1])
  exact (obj.slotSet "object_prim_value_"  (v:=present x1.val) (by simp [present,T.ok,h1])).clean
theorem total_object_with_details_8 (x0 : E .t_object) (x1 : E (.opt (.seq .t_env_loc))) (x2 : E (.opt (.seq .t_string))) (x3 : E (.opt .t_funcbody)) (x4 : E (.opt .t_object_loc)) (x5 : E (.opt .t_value)) (x6 : E (.opt (.seq .t_value))) (x7 : E (.opt .t_object_loc)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) (h7 : x7.val.ok = true) (obj : IsObj x0.val) : Safe (@F.object_with_details_8 x0 x1 x2 x3 x4 x5 x6 x7) := by
  apply safe
  apply calcOp (k:="object_with_details") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val]) r367 (by simp [h0, h1, h2, h3, h4, h5, h6, h7])
  refine picked ((obj.slots [("object_scope_",x1.val), ("object_formal_parameters_",x2.val), ("object_code_",x3.val), ("object_target_function_",x4.val), ("object_bound_this_",x5.val), ("object_bound_args_",x6.val), ("object_parameter_map_",x7.val)] (by simp [h1, h2, h3, h4, h5, h6, h7])).clean) ?_
  rfl
theorem total_object_with_get_2 (x0 : E .t_object) (x1 : E .t_builtin_get) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (obj : IsObj x0.val) : Safe (@F.object_with_get_2 x0 x1) := by
  apply safe
  apply calcOp (k:="object_with_get") (xs:=[x0.val, x1.val]) r369 (by simp [h0, h1])
  exact (obj.slotSet "object_get_" h1).clean
theorem total_object_with_get_own_property_2 (x0 : E .t_object) (x1 : E .t_builtin_get_own_prop) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (obj : IsObj x0.val) : Safe (@F.object_with_get_own_property_2 x0 x1) := by
  apply safe
  apply calcOp (k:="object_with_get_own_property") (xs:=[x0.val, x1.val]) r370 (by simp [h0, h1])
  exact (obj.slotSet "object_get_own_prop_" h1).clean
theorem total_object_with_invokation_4 (x0 : E .t_object) (x1 : E (.opt .t_construct)) (x2 : E (.opt .t_call)) (x3 : E (.opt .t_builtin_has_instance)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (obj : IsObj x0.val) : Safe (@F.object_with_invokation_4 x0 x1 x2 x3) := by
  apply safe
  apply calcOp (k:="object_with_invokation") (xs:=[x0.val, x1.val, x2.val, x3.val]) r371 (by simp [h0, h1, h2, h3])
  refine picked ((obj.slots [("object_construct_",x1.val), ("object_call_",x2.val), ("object_has_instance_",x3.val)] (by simp [h1, h2, h3])).clean) ?_
  rfl
theorem total_object_write_3 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E .t_object) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (len : 0 < x0.val.args.length) : Safe (@F.object_write_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="object_write") (xs:=[x0.val, x1.val, x2.val]) r373 (by simp [h0, h1, h2])
  exact storeOK h0 h1 h2 len
theorem total_ref_base_1 (x0 : E .t_ref) (h0 : x0.val.ok = true) (len0 : 0 < x0.val.args.length) : Safe (@F.ref_base_1 x0) := by
  apply safe
  apply calcOp (k:="ref_base") (xs:=[x0.val]) r453 (by simp [h0])
  exact (okAt h0 len0)
theorem total_ref_create_env_loc_3 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.ref_create_env_loc_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="ref_create_env_loc") (xs:=[x0.val, x1.val, x2.val]) r456 (by simp [h0, h1, h2])
  change (T.node "ref" [.node _ [x0.val],x1.val,x2.val]).ok = true
  simp [T.ok,h0,h1,h2]
theorem total_ref_create_value_3 (x0 : E .t_value) (x1 : E .t_string) (x2 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.ref_create_value_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="ref_create_value") (xs:=[x0.val, x1.val, x2.val]) r457 (by simp [h0, h1, h2])
  change (T.node "ref" [.node _ [x0.val],x1.val,x2.val]).ok = true
  simp [T.ok,h0,h1,h2]
theorem total_ref_has_primitive_base_1 (x0 : E .t_ref) (h0 : x0.val.ok = true) : Safe (@F.ref_has_primitive_base_1 x0) := by
  apply safe
  apply calcOp (k:="ref_has_primitive_base") (xs:=[x0.val]) r458 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_ref_is_property_1 (x0 : E .t_ref) (h0 : x0.val.ok = true) : Safe (@F.ref_is_property_1 x0) := by
  apply safe
  apply calcOp (k:="ref_is_property") (xs:=[x0.val]) r460 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_ref_is_unresolvable_1 (x0 : E .t_ref) (h0 : x0.val.ok = true) : Safe (@F.ref_is_unresolvable_1 x0) := by
  apply safe
  apply calcOp (k:="ref_is_unresolvable") (xs:=[x0.val]) r461 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_ref_strict_1 (x0 : E .t_ref) (h0 : x0.val.ok = true) (len0 : 2 < x0.val.args.length) : Safe (@F.ref_strict_1 x0) := by
  apply safe
  apply calcOp (k:="ref_strict") (xs:=[x0.val]) r464 (by simp [h0])
  exact (okAt h0 len0)
theorem total_ref_is_env_record_2 (x0 : E .t_ref) (x1 : E .t_env_loc) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.ref_is_env_record_2 x0 x1) := by
  apply safe
  apply calcOp (k:="ref_is_env_record") (xs:=[x0.val, x1.val]) r459 (by simp [h0, h1])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_ref_is_value_2 (x0 : E .t_ref) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.ref_is_value_2 x0 x1) := by
  apply safe
  apply calcOp (k:="ref_is_value") (xs:=[x0.val, x1.val]) r462 (by simp [h0, h1])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_ref_name_1 (x0 : E .t_ref) (h0 : x0.val.ok = true) (len0 : 1 < x0.val.args.length) : Safe (@F.ref_name_1 x0) := by
  apply safe
  apply calcOp (k:="ref_name") (xs:=[x0.val]) r463 (by simp [h0])
  exact (okAt h0 len0)
theorem total_spec_function_get_error_case_3 (x0 : E .t_state) (x1 : E .t_string) (x2 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_function_get_error_case_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="spec_function_get_error_case") (xs:=[x0.val, x1.val, x2.val]) r737 (by simp [h0, h1, h2])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_spec_identifier_resolution_2 (x0 : E .t_execution_ctx) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (len : 3 < x0.val.args.length) : Safe (@F.spec_identifier_resolution_2 x0 x1) := by
  apply safe
  apply calcOp (k:="spec_identifier_resolution") (xs:=[x0.val, x1.val]) r765 (by simp [h0, h1])
  change (T.node "spec_lexical_env_get_identifier_ref" [x0.val.atN 0,x1.val,x0.val.atN 3]).ok = true
  simp [T.ok,okAt h0 len,okAt h0 (i:=0) (by omega),h1]
theorem total_typeof_value_2 (x0 : E .t_state) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.typeof_value_2 x0 x1) := by
  apply safe
  apply calcOp (k:="typeof_value") (xs:=[x0.val, x1.val]) r1004 (by simp [h0, h1])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_value_viewable_as_4 (x0 : E .t_string) (x1 : E .t_state) (x2 : E .t_value) (x3 : E .t_prim) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.value_viewable_as_4 x0 x1 x2 x3) := by
  apply safe
  apply calcOp (k:="value_viewable_as") (xs:=[x0.val, x1.val, x2.val, x3.val]) r1017 (by simp [h0, h1, h2, h3])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_object_proto__1 (x0 : E .t_object) (h0 : x0.val.ok = true) (obj : IsObj x0.val) (mapped : Mapped (x0.val.atN 2)) : Safe (@F.object_proto__1 x0) := by
  apply safe
  apply calcOp (k:="object_proto_") (xs:=[x0.val]) r358 (by simp [h0])
  exact slotOK obj mapped "object_proto_"
theorem total_object_class__1 (x0 : E .t_object) (h0 : x0.val.ok = true) (obj : IsObj x0.val) (mapped : Mapped (x0.val.atN 2)) : Safe (@F.object_class__1 x0) := by
  apply safe
  apply calcOp (k:="object_class_") (xs:=[x0.val]) r331 (by simp [h0])
  exact slotOK obj mapped "object_class_"
theorem total_object_extensible__1 (x0 : E .t_object) (h0 : x0.val.ok = true) (obj : IsObj x0.val) (mapped : Mapped (x0.val.atN 2)) : Safe (@F.object_extensible__1 x0) := by
  apply safe
  apply calcOp (k:="object_extensible_") (xs:=[x0.val]) r338 (by simp [h0])
  exact slotOK obj mapped "object_extensible_"
theorem total_object_prim_value__1 (x0 : E .t_object) (h0 : x0.val.ok = true) (obj : IsObj x0.val) (mapped : Mapped (x0.val.atN 2)) : Safe (@F.object_prim_value__1 x0) := by
  apply safe
  apply calcOp (k:="object_prim_value_") (xs:=[x0.val]) r353 (by simp [h0])
  exact slotOK obj mapped "object_prim_value_"
theorem total_object_get_own_prop__1 (x0 : E .t_object) (h0 : x0.val.ok = true) (obj : IsObj x0.val) (mapped : Mapped (x0.val.atN 2)) : Safe (@F.object_get_own_prop__1 x0) := by
  apply safe
  apply calcOp (k:="object_get_own_prop_") (xs:=[x0.val]) r344 (by simp [h0])
  exact slotOK obj mapped "object_get_own_prop_"
end JsProof.JSCert.Typed.Total
