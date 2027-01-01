import JSiteGate

namespace JsProof.JSCert.Typed.Negatives
open Concrete Total Total.Site
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem domain_red_expr_call_3 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_execution_ctx) (v4 : E .t_resvalue) (v5 : E .t_value) (v6 : E .t_bool) (v7 : E (.seq .t_value)) (entry : Invariant.At v0.val v2.val .t_ext_expr (@F.expr_call_3_4 (@F.res_normal_1 v4) v5 v6 (@F.ret_2 (.seq .t_value) v1 v7)).val) :
    (callSlot v1.val v5.val).ok = true ∧ ((((F.type_of_1 v5) ≠ (F.type_object_0)) ∨ (∃ (local0 : E .t_object_loc), ((v5 = (F.value_object_1 local0)) ∧ (¬ (holds (F.is_callable_2 v1 local0)))))) ↔ ((Safe (F.type_of_1 v5) ∧ Safe F.type_object_0 ∧ F.type_of_1 v5 ≠ F.type_object_0) ∨ (∃ local0 : E .t_object_loc, v5 = F.value_object_1 local0 ∧ Safe local0 ∧ Safe (F.value_object_1 local0) ∧ Safe (F.is_callable_2 v1 local0) ∧ (F.is_callable_2 v1 local0).val = no))) := by
  obtain ⟨heap,live,slot⟩ := callInputs (@F.res_normal_1 v4) v5 v6 v1 v7 entry
  exact ⟨slot,callGate v1 v5 (safe _ heap.clean) (safe _ live.clean)⟩

theorem domain_red_spec_call_bool_proto_to_string_not_bool (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (entry : Invariant.At v0.val v1.val .t_ext_expr (@F.spec_call_prealloc_3 (@F.prealloc_bool_proto_to_string_0) v2 v3).val) :
    Safe (@F.lit8) ∧ (v2.val.ty = "object" → (getObj v0.val v2.val).ok = true ∧ (slot (getObj v0.val v2.val) "object_class_").ok = true ∧ (slot (getObj v0.val v2.val) "object_prim_value_").ok = true) ∧ ((∀ (local0 : E .t_bool), (¬ (holds (F.value_viewable_as_4 (F.lit8) v0 v2 local0)))) ↔ ∀ local0 : E .t_bool, Safe local0 → Safe (@F.prim_bool_1 local0) ∧ Safe (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 local0)) ∧ (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 local0)).val = no) := by
  obtain ⟨live,reads⟩ := preallocInputs (@F.prealloc_bool_proto_to_string_0) v2 v3 entry
  exact ⟨total_lit8,reads,boolView v0 v2 (safe _ entry.state.clean) (safe _ live.clean)⟩

theorem domain_red_spec_call_bool_proto_value_of_not_bool (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (entry : Invariant.At v0.val v1.val .t_ext_expr (@F.spec_call_prealloc_3 (@F.prealloc_bool_proto_value_of_0) v2 v3).val) :
    Safe (@F.lit8) ∧ (v2.val.ty = "object" → (getObj v0.val v2.val).ok = true ∧ (slot (getObj v0.val v2.val) "object_class_").ok = true ∧ (slot (getObj v0.val v2.val) "object_prim_value_").ok = true) ∧ ((∀ (local0 : E .t_bool), (¬ (holds (F.value_viewable_as_4 (F.lit8) v0 v2 local0)))) ↔ ∀ local0 : E .t_bool, Safe local0 → Safe (@F.prim_bool_1 local0) ∧ Safe (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 local0)) ∧ (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 local0)).val = no) := by
  obtain ⟨live,reads⟩ := preallocInputs (@F.prealloc_bool_proto_value_of_0) v2 v3 entry
  exact ⟨total_lit8,reads,boolView v0 v2 (safe _ entry.state.clean) (safe _ live.clean)⟩

theorem domain_red_spec_call_number_proto_value_of_not_number (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_value) (v3 : E (.seq .t_value)) (entry : Invariant.At v0.val v1.val .t_ext_expr (@F.spec_call_prealloc_3 (@F.prealloc_number_proto_value_of_0) v2 v3).val) :
    Safe (@F.lit11) ∧ (v2.val.ty = "object" → (getObj v0.val v2.val).ok = true ∧ (slot (getObj v0.val v2.val) "object_class_").ok = true ∧ (slot (getObj v0.val v2.val) "object_prim_value_").ok = true) ∧ ((∀ (local0 : E .t_number), (¬ (holds (F.value_viewable_as_4 (F.lit11) v0 v2 local0)))) ↔ ∀ local0 : E .t_number, Safe local0 → Safe (@F.prim_number_1 local0) ∧ Safe (@F.value_viewable_as_4 (@F.lit11) v0 v2 (@F.prim_number_1 local0)) ∧ (@F.value_viewable_as_4 (@F.lit11) v0 v2 (@F.prim_number_1 local0)).val = no) := by
  obtain ⟨live,reads⟩ := preallocInputs (@F.prealloc_number_proto_value_of_0) v2 v3 entry
  exact ⟨total_lit11,reads,numberView v0 v2 (safe _ entry.state.clean) (safe _ live.clean)⟩

end JsProof.JSCert.Typed.Negatives
