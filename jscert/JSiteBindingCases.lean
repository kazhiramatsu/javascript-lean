import JSiteBinding

namespace JsProof.JSCert.Typed.Arguments
open Concrete Total Total.Site
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem binding_red_spec_call_global_eval (v2 : E .t_bool) (v3 : E (.seq .t_value)) (i3 : (@F.spec_call_global_eval_2 v2 v3).val.ok = true) :
    ∃ (v4 : E .t_value), holds (@F.arguments_from_2 v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v4 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v4 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v3 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v4) := by
  have ok : Safe v3 := safe _ (first (rest (inputs "spec_call_global_eval" [v2.val,v3.val] i3)))
  have found := selected 1 v3 ok
  refine ⟨front v3 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v3 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_global_is_nan (v5 : E .t_value) (v6 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_global_is_nan_0) v5 v6).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v6 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v6 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_global_is_nan_0).val,v5.val,v6.val] i3))))
  have found := selected 1 v6 ok
  refine ⟨front v6 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v6 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_global_is_finite (v5 : E .t_value) (v6 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_global_is_finite_0) v5 v6).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v6 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v6 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_global_is_finite_0).val,v5.val,v6.val] i3))))
  have found := selected 1 v6 ok
  refine ⟨front v6 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v6 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_object_call (v2 : E .t_value) (v3 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_0) v2 v3).val.ok = true) :
    ∃ (v4 : E .t_value), holds (@F.arguments_from_2 v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v4 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v4 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v3 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v4) := by
  have ok : Safe v3 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_0).val,v2.val,v3.val] i3))))
  have found := selected 1 v3 ok
  refine ⟨front v3 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v3 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_object_new (v2 : E (.seq .t_value)) (i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_object_0) v2).val.ok = true) :
    ∃ (v3 : E .t_value), holds (@F.arguments_from_2 v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v3 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v3 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v2 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v3) := by
  have ok : Safe v2 := safe _ (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_object_0).val,v2.val] i3)))
  have found := selected 1 v2 ok
  refine ⟨front v2 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v2 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_object_get_proto_of (v3 : E .t_value) (v4 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_get_proto_of_0) v3 v4).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v4 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v4 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_get_proto_of_0).val,v3.val,v4.val] i3))))
  have found := selected 1 v4 ok
  refine ⟨front v4 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v4 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_object_get_own_prop_descriptor (v5 : E .t_value) (v6 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_get_own_prop_descriptor_0) v5 v6).val.ok = true) :
    ∃ (v2 : E .t_value) (v3 : E .t_value), holds (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)))) ∧ Safe (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)))) ∧ Safe (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v3 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ Safe v3 ∧ (∀ (alternative0 : E .t_value) (alternative1 : E .t_value), holds (@F.arguments_from_2 v6 (@F.sym47 .t_value alternative0 (@F.sym47 .t_value alternative1 (@F.nil_0 .t_value)))) → alternative0 = v2 ∧ alternative1 = v3) := by
  have ok : Safe v6 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_get_own_prop_descriptor_0).val,v5.val,v6.val] i3))))
  have found := selected 2 v6 ok
  let t0 := remaining v6 ok
  have h0 := tailSafe v6 ok
  refine ⟨front v6 ok, front t0 h0, found.1, found.2.1, found.2.2.1, found.2.2.2.2.1, found.2.2.2.2.2.2, found.2.2.2.1, found.2.2.2.2.2.1, ?_⟩
  intro b0 b1 accepted
  have eq := (vector_iff v6 ok [b0,b1]).mp accepted
  exact ⟨(List.cons.inj eq).1, (List.cons.inj (List.cons.inj eq).2).1⟩

theorem binding_red_spec_call_object_object_create (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_create_0) v4 v5).val.ok = true) :
    ∃ (v2 : E .t_value) (v3 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)))) ∧ Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)))) ∧ Safe (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v3 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ Safe v3 ∧ (∀ (alternative0 : E .t_value) (alternative1 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value alternative0 (@F.sym47 .t_value alternative1 (@F.nil_0 .t_value)))) → alternative0 = v2 ∧ alternative1 = v3) := by
  have ok : Safe v5 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_create_0).val,v4.val,v5.val] i3))))
  have found := selected 2 v5 ok
  let t0 := remaining v5 ok
  have h0 := tailSafe v5 ok
  refine ⟨front v5 ok, front t0 h0, found.1, found.2.1, found.2.2.1, found.2.2.2.2.1, found.2.2.2.2.2.2, found.2.2.2.1, found.2.2.2.2.2.1, ?_⟩
  intro b0 b1 accepted
  have eq := (vector_iff v5 ok [b0,b1]).mp accepted
  exact ⟨(List.cons.inj eq).1, (List.cons.inj (List.cons.inj eq).2).1⟩

theorem binding_red_spec_call_object_object_define_prop (v6 : E .t_value) (v7 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_define_prop_0) v6 v7).val.ok = true) :
    ∃ (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_value), holds (@F.arguments_from_2 v7 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))))) ∧ Safe (@F.arguments_from_2 v7 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))))) ∧ Safe (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))) ∧ Safe (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v4 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ Safe v3 ∧ Safe v4 ∧ (∀ (alternative0 : E .t_value) (alternative1 : E .t_value) (alternative2 : E .t_value), holds (@F.arguments_from_2 v7 (@F.sym47 .t_value alternative0 (@F.sym47 .t_value alternative1 (@F.sym47 .t_value alternative2 (@F.nil_0 .t_value))))) → alternative0 = v2 ∧ alternative1 = v3 ∧ alternative2 = v4) := by
  have ok : Safe v7 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_define_prop_0).val,v6.val,v7.val] i3))))
  have found := selected 3 v7 ok
  let t0 := remaining v7 ok
  have h0 := tailSafe v7 ok
  let t1 := remaining t0 h0
  have h1 := tailSafe t0 h0
  refine ⟨front v7 ok, front t0 h0, front t1 h1, found.1, found.2.1, found.2.2.1, found.2.2.2.2.1, found.2.2.2.2.2.2.1, found.2.2.2.2.2.2.2.2, found.2.2.2.1, found.2.2.2.2.2.1, found.2.2.2.2.2.2.2.1, ?_⟩
  intro b0 b1 b2 accepted
  have eq := (vector_iff v7 ok [b0,b1,b2]).mp accepted
  exact ⟨(List.cons.inj eq).1, (List.cons.inj (List.cons.inj eq).2).1, (List.cons.inj (List.cons.inj (List.cons.inj eq).2).2).1⟩

theorem binding_red_spec_call_object_object_define_props (v5 : E .t_value) (v6 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_define_props_0) v5 v6).val.ok = true) :
    ∃ (v2 : E .t_value) (v3 : E .t_value), holds (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)))) ∧ Safe (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)))) ∧ Safe (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v3 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ Safe v3 ∧ (∀ (alternative0 : E .t_value) (alternative1 : E .t_value), holds (@F.arguments_from_2 v6 (@F.sym47 .t_value alternative0 (@F.sym47 .t_value alternative1 (@F.nil_0 .t_value)))) → alternative0 = v2 ∧ alternative1 = v3) := by
  have ok : Safe v6 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_define_props_0).val,v5.val,v6.val] i3))))
  have found := selected 2 v6 ok
  let t0 := remaining v6 ok
  have h0 := tailSafe v6 ok
  refine ⟨front v6 ok, front t0 h0, found.1, found.2.1, found.2.2.1, found.2.2.2.2.1, found.2.2.2.2.2.2, found.2.2.2.1, found.2.2.2.2.2.1, ?_⟩
  intro b0 b1 accepted
  have eq := (vector_iff v6 ok [b0,b1]).mp accepted
  exact ⟨(List.cons.inj eq).1, (List.cons.inj (List.cons.inj eq).2).1⟩

theorem binding_red_spec_call_object_seal (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_seal_0) v4 v5).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v5 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_seal_0).val,v4.val,v5.val] i3))))
  have found := selected 1 v5 ok
  refine ⟨front v5 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v5 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_object_freeze (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_freeze_0) v4 v5).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v5 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_freeze_0).val,v4.val,v5.val] i3))))
  have found := selected 1 v5 ok
  refine ⟨front v5 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v5 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_object_prevent_extensions (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_prevent_extensions_0) v4 v5).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v5 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_prevent_extensions_0).val,v4.val,v5.val] i3))))
  have found := selected 1 v5 ok
  refine ⟨front v5 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v5 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_object_is_sealed (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_is_sealed_0) v4 v5).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v5 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_is_sealed_0).val,v4.val,v5.val] i3))))
  have found := selected 1 v5 ok
  refine ⟨front v5 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v5 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_object_is_frozen (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_is_frozen_0) v4 v5).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v5 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_is_frozen_0).val,v4.val,v5.val] i3))))
  have found := selected 1 v5 ok
  refine ⟨front v5 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v5 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_object_is_extensible (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_is_extensible_0) v4 v5).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v5 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_is_extensible_0).val,v4.val,v5.val] i3))))
  have found := selected 1 v5 ok
  refine ⟨front v5 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v5 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_object_proto_has_own_prop (v3 : E .t_value) (v4 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_has_own_prop_0) v3 v4).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v4 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v4 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_has_own_prop_0).val,v3.val,v4.val] i3))))
  have found := selected 1 v4 ok
  refine ⟨front v4 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v4 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_object_proto_is_prototype_of_not_object (v2 : E .t_value) (v3 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_is_prototype_of_0) v2 v3).val.ok = true) :
    ∃ (v4 : E .t_value), holds (@F.arguments_from_2 v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v4 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v4 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v3 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v4) := by
  have ok : Safe v3 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_is_prototype_of_0).val,v2.val,v3.val] i3))))
  have found := selected 1 v3 ok
  refine ⟨front v3 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v3 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_object_proto_prop_is_enumerable (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_prop_is_enumerable_0) v4 v5).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v5 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_prop_is_enumerable_0).val,v4.val,v5.val] i3))))
  have found := selected 1 v5 ok
  refine ⟨front v5 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v5 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_function_callable (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_call_0) v4 v5).val.ok = true) :
    ∃ (v6 : E .t_value) (v7 : E (.seq .t_value)), holds (@F.arguments_first_and_rest_2 v5 (@F.sym42 .t_value (.seq .t_value) v6 v7)) ∧ Safe (@F.arguments_first_and_rest_2 v5 (@F.sym42 .t_value (.seq .t_value) v6 v7)) ∧ Safe (@F.sym42 .t_value (.seq .t_value) v6 v7) ∧ Safe v6 ∧ Safe v7 ∧ (∀ (alternative0 : E .t_value) (alternative1 : E (.seq .t_value)), holds (@F.arguments_first_and_rest_2 v5 (@F.sym42 .t_value (.seq .t_value) alternative0 alternative1)) → alternative0 = v6 ∧ alternative1 = v7) := by
  have ok : Safe v5 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_call_0).val,v4.val,v5.val] i3))))
  have a := frontSafe v5 ok
  have b := tailSafe v5 ok
  have found := (pair_iff v5 ok (front v5 ok) (remaining v5 ok)).mpr ⟨rfl,rfl⟩
  exact ⟨front v5 ok, remaining v5 ok, found, safe _ (Site.positive found),
    total_sym42 _ _ a.2 b.2, a, b, fun y t => (pair_iff v5 ok y t).mp⟩

theorem binding_red_spec_function_apply_1_2 (v2 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_apply_0) v2 v5).val.ok = true) :
    ∃ (v6 : E .t_value) (v7 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value)))) ∧ Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value)))) ∧ Safe (@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v7 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v6 ∧ Safe v7 ∧ (∀ (alternative0 : E .t_value) (alternative1 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value alternative0 (@F.sym47 .t_value alternative1 (@F.nil_0 .t_value)))) → alternative0 = v6 ∧ alternative1 = v7) := by
  have ok : Safe v5 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_apply_0).val,v2.val,v5.val] i3))))
  have found := selected 2 v5 ok
  let t0 := remaining v5 ok
  have h0 := tailSafe v5 ok
  refine ⟨front v5 ok, front t0 h0, found.1, found.2.1, found.2.2.1, found.2.2.2.2.1, found.2.2.2.2.2.2, found.2.2.2.1, found.2.2.2.2.2.1, ?_⟩
  intro b0 b1 accepted
  have eq := (vector_iff v5 ok [b0,b1]).mp accepted
  exact ⟨(List.cons.inj eq).1, (List.cons.inj (List.cons.inj eq).2).1⟩

theorem binding_red_spec_function_bind_2 (v2 : E .t_value) (v7 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_bind_0) v2 v7).val.ok = true) :
    ∃ (v4 : E .t_value) (v5 : E (.seq .t_value)), holds (@F.arguments_first_and_rest_2 v7 (@F.sym42 .t_value (.seq .t_value) v4 v5)) ∧ Safe (@F.arguments_first_and_rest_2 v7 (@F.sym42 .t_value (.seq .t_value) v4 v5)) ∧ Safe (@F.sym42 .t_value (.seq .t_value) v4 v5) ∧ Safe v4 ∧ Safe v5 ∧ (∀ (alternative0 : E .t_value) (alternative1 : E (.seq .t_value)), holds (@F.arguments_first_and_rest_2 v7 (@F.sym42 .t_value (.seq .t_value) alternative0 alternative1)) → alternative0 = v4 ∧ alternative1 = v5) := by
  have ok : Safe v7 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_bind_0).val,v2.val,v7.val] i3))))
  have a := frontSafe v7 ok
  have b := tailSafe v7 ok
  have found := (pair_iff v7 ok (front v7 ok) (remaining v7 ok)).mpr ⟨rfl,rfl⟩
  exact ⟨front v7 ok, remaining v7 ok, found, safe _ (Site.positive found),
    total_sym42 _ _ a.2 b.2, a, b, fun y t => (pair_iff v7 ok y t).mp⟩

theorem binding_red_spec_call_array_is_array_fetch_arg (v2 : E .t_value) (v4 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_array_is_array_0) v2 v4).val.ok = true) :
    ∃ (v5 : E .t_value), holds (@F.arguments_from_2 v4 (@F.sym47 .t_value v5 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v4 (@F.sym47 .t_value v5 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v5 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v5 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v4 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v5) := by
  have ok : Safe v4 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_is_array_0).val,v2.val,v4.val] i3))))
  have found := selected 1 v4 ok
  refine ⟨front v4 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v4 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_array_proto_join_3 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_int) (v6 : E (.seq .t_value)) (i3 : (@F.spec_call_array_proto_join_2_3 v3 (@F.ret_2 .t_int v1 v4) v6).val.ok = true) :
    ∃ (v7 : E .t_value), holds (@F.arguments_from_2 v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v7 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v7 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v6 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v7) := by
  have ok : Safe v6 := safe _ (first (rest (rest (inputs "spec_call_array_proto_join_2" [v3.val,(@F.ret_2 .t_int v1 v4).val,v6.val] i3))))
  have found := selected 1 v6 ok
  refine ⟨front v6 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v6 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_string_non_empty (v2 : E (.seq .t_value)) (v6 : E .t_value) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_string_0) v6 v2).val.ok = true) :
    ∃ (v5 : E .t_value), holds (@F.arguments_from_2 v2 (@F.sym47 .t_value v5 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v2 (@F.sym47 .t_value v5 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v5 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v5 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v2 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v5) := by
  have ok : Safe v2 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_string_0).val,v6.val,v2.val] i3))))
  have found := selected 1 v2 ok
  refine ⟨front v2 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v2 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_construct_string_non_empty (v3 : E (.seq .t_value)) (i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_string_0) v3).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v3 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v3 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v3 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v3 := safe _ (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_string_0).val,v3.val] i3)))
  have found := selected 1 v3 ok
  refine ⟨front v3 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v3 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_bool (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_bool_0) v4 v5).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v5 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_bool_0).val,v4.val,v5.val] i3))))
  have found := selected 1 v5 ok
  refine ⟨front v5 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v5 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_construct_bool (v5 : E (.seq .t_value)) (i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_bool_0) v5).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v5 := safe _ (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_bool_0).val,v5.val] i3)))
  have found := selected 1 v5 ok
  refine ⟨front v5 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v5 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_number_not_nil (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_number_0) v4 v5).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v5 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_number_0).val,v4.val,v5.val] i3))))
  have found := selected 1 v5 ok
  refine ⟨front v5 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v5 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_construct_number_not_nil (v5 : E (.seq .t_value)) (i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_number_0) v5).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v5 := safe _ (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_number_0).val,v5.val] i3)))
  have found := selected 1 v5 ok
  refine ⟨front v5 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v5 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_error (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_error_0) v4 v5).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v5 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_error_0).val,v4.val,v5.val] i3))))
  have found := selected 1 v5 ok
  refine ⟨front v5 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v5 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_construct_error (v4 : E (.seq .t_value)) (i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_error_0) v4).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v4 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v4 := safe _ (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_error_0).val,v4.val] i3)))
  have found := selected 1 v4 ok
  refine ⟨front v4 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v4 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_call_native_error (v4 : E .t_native_error) (v5 : E .t_value) (v6 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_native_error_1 v4) v5 v6).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v6 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v6 := safe _ (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_native_error_1 v4).val,v5.val,v6.val] i3))))
  have found := selected 1 v6 ok
  refine ⟨front v6 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v6 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

theorem binding_red_spec_construct_native_error (v4 : E .t_native_error) (v5 : E (.seq .t_value)) (i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_native_error_1 v4) v5).val.ok = true) :
    ∃ (v2 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ∧ Safe (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) ∧ Safe (@F.nil_0 .t_value) ∧ Safe v2 ∧ (∀ (alternative0 : E .t_value), holds (@F.arguments_from_2 v5 (@F.sym47 .t_value alternative0 (@F.nil_0 .t_value))) → alternative0 = v2) := by
  have ok : Safe v5 := safe _ (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_native_error_1 v4).val,v5.val] i3)))
  have found := selected 1 v5 ok
  refine ⟨front v5 ok, found.1, found.2.1, found.2.2.1, found.2.2.2.2, found.2.2.2.1, ?_⟩
  intro b0 accepted
  have eq := (vector_iff v5 ok [b0]).mp accepted
  exact (List.cons.inj eq).1

end JsProof.JSCert.Typed.Arguments
