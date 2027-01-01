import JSiteArgDomain

namespace JsProof.JSCert.Typed.Total.Site.Arguments
open Concrete Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem domain_0601 (v2 : E .t_value) (v5 : E .t_value) (v6 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_global_is_finite_0) v5 v6).val.ok = true) : Safe (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av2
    exact safe (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) (@total_arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_global_is_finite_0).val,v5.val,v6.val] i3)))) (@total_sym47 .t_value v2 (@F.nil_0 .t_value) av2 (@total_nil_0 .t_value).2).2).2

theorem domain_0602 (v0 : E .t_state) (v4 : E .t_number) : Safe (@F.spec_call_global_is_finite_1_1 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))))) ↔ v0.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))).val] (first (inputs "spec_call_global_is_finite_1" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val] h.2)))), (first (inputs "prim_number" [v4.val] (first (inputs "value_prim" [(@F.prim_number_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))).val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))).val] (first (inputs "spec_call_global_is_finite_1" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val] h.2)))))))))))))⟩
  · rintro ⟨av0, av4⟩
    exact safe (@F.spec_call_global_is_finite_1_1 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))))) (@total_spec_call_global_is_finite_1_1 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))) (@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) av0 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)) (@total_value_prim_1 (@F.prim_number_1 v4) (@total_prim_number_1 v4 av4).2).2).2).2).2).2

theorem domain_0603 (v2 : E .t_value) (v3 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_object_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_object_0) v2 v3) (@total_spec_call_prealloc_3 (@F.prealloc_object_0) v2 v3 (@total_prealloc_object_0).2 av2 av3).2

theorem domain_0604 (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_value) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_0) v2 v3).val.ok = true) : Safe (@F.arguments_from_2 v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v4.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av4
    exact safe (@F.arguments_from_2 v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) (@total_arguments_from_2 v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_0).val,v2.val,v3.val] i3)))) (@total_sym47 .t_value v4 (@F.nil_0 .t_value) av4 (@total_nil_0 .t_value).2).2).2

theorem domain_0605 (v2 : E .t_value) (v4 : E (.seq .t_value)) : Safe (@F.spec_call_object_call_1_2 v2 v4) ↔ v2.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "spec_call_object_call_1" [v2.val,v4.val] h.2)), (first (rest (inputs "spec_call_object_call_1" [v2.val,v4.val] h.2)))⟩
  · rintro ⟨av2, av4⟩
    exact safe (@F.spec_call_object_call_1_2 v2 v4) (@total_spec_call_object_call_1_2 v2 v4 av2 av4).2

theorem domain_0606 (v2 : E (.seq .t_value)) : Safe (@F.spec_construct_prealloc_2 (@F.prealloc_object_0) v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_object_0).val,v2.val] h.2)))
  · rintro av2
    exact safe (@F.spec_construct_prealloc_2 (@F.prealloc_object_0) v2) (@total_spec_construct_prealloc_2 (@F.prealloc_object_0) v2 (@total_prealloc_object_0).2 av2).2

theorem domain_0607 (v2 : E (.seq .t_value)) (v3 : E .t_value) (i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_object_0) v2).val.ok = true) : Safe (@F.arguments_from_2 v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v3.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av3
    exact safe (@F.arguments_from_2 v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))) (@total_arguments_from_2 v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)) (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_object_0).val,v2.val] i3))) (@total_sym47 .t_value v3 (@F.nil_0 .t_value) av3 (@total_nil_0 .t_value).2).2).2

theorem domain_0608 (v3 : E .t_value) : Safe (@F.sym47 .t_value v3 (@F.nil_0 .t_value)) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v3.val,(@F.nil_0 .t_value).val] h.2))
  · rintro av3
    exact safe (@F.sym47 .t_value v3 (@F.nil_0 .t_value)) (@total_sym47 .t_value v3 (@F.nil_0 .t_value) av3 (@total_nil_0 .t_value).2).2

theorem domain_0609 (v2 : E .t_value) : Safe (@F.spec_call_object_new_1_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_call_object_new_1" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_call_object_new_1_1 v2) (@total_spec_call_object_new_1_1 v2 av2).2

theorem domain_0610 (v4 : E .t_object_loc) (v5 : E .t_state) : Safe (@F.sym42 .t_object_loc .t_state v4 v5) ↔ v5.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "," [v4.val,v5.val] h.2)))
  · rintro av5
    exact safe (@F.sym42 .t_object_loc .t_state v4 v5) (@total_sym42 .t_object_loc .t_state v4 v5 (Witness.total v4 rfl) av5).2

theorem domain_0611 (v3 : E .t_value) (v4 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_object_get_proto_of_0) v3 v4) ↔ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_get_proto_of_0).val,v3.val,v4.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_get_proto_of_0).val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av3, av4⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_object_get_proto_of_0) v3 v4) (@total_spec_call_prealloc_3 (@F.prealloc_object_get_proto_of_0) v3 v4 (@total_prealloc_object_get_proto_of_0).2 av3 av4).2

theorem domain_0612 (v2 : E .t_value) (v3 : E .t_value) (v4 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_get_proto_of_0) v3 v4).val.ok = true) : Safe (@F.arguments_from_2 v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v4.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av2
    exact safe (@F.arguments_from_2 v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) (@total_arguments_from_2 v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_get_proto_of_0).val,v3.val,v4.val] i3)))) (@total_sym47 .t_value v2 (@F.nil_0 .t_value) av2 (@total_nil_0 .t_value).2).2).2

theorem domain_0613 (v2 : E .t_prim) : Safe (@F.spec_call_object_get_proto_of_1_1 (@F.value_prim_1 v2)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "value_prim" [v2.val] (first (inputs "spec_call_object_get_proto_of_1" [(@F.value_prim_1 v2).val] h.2))))
  · rintro av2
    exact safe (@F.spec_call_object_get_proto_of_1_1 (@F.value_prim_1 v2)) (@total_spec_call_object_get_proto_of_1_1 (@F.value_prim_1 v2) (@total_value_prim_1 v2 av2).2).2

theorem domain_0614 (v0 : E .t_state) (v2 : E .t_object_loc) (v3 : E .t_value) (i1 : v0.val.ok = true) : Safe (@F.object_proto_3 v0 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "object_proto" [v0.val,v2.val,v3.val] h.2))))
  · rintro av3
    exact safe (@F.object_proto_3 v0 v2 v3) (@total_object_proto_3 v0 v2 v3 i1 (Witness.total v2 rfl) av3).2

theorem domain_0615 (v5 : E .t_value) (v6 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_object_get_own_prop_descriptor_0) v5 v6) ↔ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_get_own_prop_descriptor_0).val,v5.val,v6.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_get_own_prop_descriptor_0).val,v5.val,v6.val] h.2))))⟩
  · rintro ⟨av5, av6⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_object_get_own_prop_descriptor_0) v5 v6) (@total_spec_call_prealloc_3 (@F.prealloc_object_get_own_prop_descriptor_0) v5 v6 (@total_prealloc_object_get_own_prop_descriptor_0).2 av5 av6).2

theorem domain_0616 (v2 : E .t_value) (v3 : E .t_value) (v5 : E .t_value) (v6 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_get_own_prop_descriptor_0) v5 v6).val.ok = true) : Safe (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)))) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] h.2))))), (first (inputs "::" [v3.val,(@F.nil_0 .t_value).val] (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] h.2))))))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)))) (@total_arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_get_own_prop_descriptor_0).val,v5.val,v6.val] i3)))) (@total_sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)) av2 (@total_sym47 .t_value v3 (@F.nil_0 .t_value) av3 (@total_nil_0 .t_value).2).2).2).2

theorem domain_0617 (v2 : E .t_value) (v3 : E .t_value) : Safe (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] h.2)), (first (inputs "::" [v3.val,(@F.nil_0 .t_value).val] (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] h.2)))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))) (@total_sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)) av2 (@total_sym47 .t_value v3 (@F.nil_0 .t_value) av3 (@total_nil_0 .t_value).2).2).2

theorem domain_0618 (v2 : E .t_value) (v3 : E .t_value) : Safe (@F.spec_call_object_get_own_prop_descriptor_1_2 v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "spec_call_object_get_own_prop_descriptor_1" [v2.val,v3.val] h.2)), (first (rest (inputs "spec_call_object_get_own_prop_descriptor_1" [v2.val,v3.val] h.2)))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_object_get_own_prop_descriptor_1_2 v2 v3) (@total_spec_call_object_get_own_prop_descriptor_1_2 v2 v3 av2 av3).2

theorem domain_0619 (v2 : E .t_object_loc) (v3 : E .t_value) : Safe (@F.spec_call_object_get_own_prop_descriptor_1_2 (@F.value_object_1 v2) v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_call_object_get_own_prop_descriptor_1" [(@F.value_object_1 v2).val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_call_object_get_own_prop_descriptor_1_2 (@F.value_object_1 v2) v3) (@total_spec_call_object_get_own_prop_descriptor_1_2 (@F.value_object_1 v2) v3 (@total_value_object_1 v2 (Witness.total v2 rfl)).2 av3).2

theorem domain_0620 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) : Safe (@F.spec_call_object_get_own_prop_descriptor_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_get_own_prop_descriptor_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2))))), (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_get_own_prop_descriptor_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2))))))))))))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_call_object_get_own_prop_descriptor_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))) (@total_spec_call_object_get_own_prop_descriptor_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) (Witness.total v3 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 av4).2).2).2).2).2).2

theorem domain_0621 (v4 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_object_create_0) v4 v5) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_create_0).val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_create_0).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_object_create_0) v4 v5) (@total_spec_call_prealloc_3 (@F.prealloc_object_create_0) v4 v5 (@total_prealloc_object_create_0).2 av4 av5).2

theorem domain_0622 (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_create_0) v4 v5).val.ok = true) : Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)))) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] h.2))))), (first (inputs "::" [v3.val,(@F.nil_0 .t_value).val] (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] h.2))))))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)))) (@total_arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_create_0).val,v4.val,v5.val] i3)))) (@total_sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)) av2 (@total_sym47 .t_value v3 (@F.nil_0 .t_value) av3 (@total_nil_0 .t_value).2).2).2).2

theorem domain_0623 (v2 : E .t_value) (v3 : E .t_value) : Safe (@F.spec_call_object_create_1_2 v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "spec_call_object_create_1" [v2.val,v3.val] h.2)), (first (rest (inputs "spec_call_object_create_1" [v2.val,v3.val] h.2)))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_object_create_1_2 v2 v3) (@total_spec_call_object_create_1_2 v2 v3 av2 av3).2

theorem domain_0624 (v0 : E .t_state) (v3 : E .t_object_loc) (v7 : E .t_value) (v8 : E .t_value) : Safe (@F.spec_call_object_create_2_3 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v7 v8) ↔ v0.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_object_create_2" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v7.val,v8.val] h.2)))), (first (rest (inputs "spec_call_object_create_2" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v7.val,v8.val] h.2))), (first (rest (rest (inputs "spec_call_object_create_2" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v7.val,v8.val] h.2))))⟩
  · rintro ⟨av0, av7, av8⟩
    exact safe (@F.spec_call_object_create_2_3 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v7 v8) (@total_spec_call_object_create_2_3 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v7 v8 (@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) av0 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2 av7 av8).2

theorem domain_0625 (v0 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_object) (v7 : E .t_value) (v8 : E .t_value) (i3 : (@F.spec_call_object_create_2_3 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v7 v8).val.ok = true) : Safe (@F.object_binds_3 v0 v3 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "object_binds" [v0.val,v3.val,v4.val] h.2))))
  · rintro av4
    exact safe (@F.object_binds_3 v0 v3 v4) (@total_object_binds_3 v0 v3 v4 (first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_object_create_2" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v7.val,v8.val] i3)))) (Witness.total v3 rfl) av4).2

theorem domain_0626 (v2 : E .t_object_loc) (v3 : E .t_value) : Safe (@F.spec_call_object_create_3_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_call_object_create_3" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_call_object_create_3_2 v2 v3) (@total_spec_call_object_create_3_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0627 (v6 : E .t_value) (v7 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_object_define_prop_0) v6 v7) ↔ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_define_prop_0).val,v6.val,v7.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_define_prop_0).val,v6.val,v7.val] h.2))))⟩
  · rintro ⟨av6, av7⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_object_define_prop_0) v6 v7) (@total_spec_call_prealloc_3 (@F.prealloc_object_define_prop_0) v6 v7 (@total_prealloc_object_define_prop_0).2 av6 av7).2

theorem domain_0628 (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_value) (v6 : E .t_value) (v7 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_define_prop_0) v6 v7).val.ok = true) : Safe (@F.arguments_from_2 v7 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))))) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))).val] (first (rest (inputs "arguments_from" [v7.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))).val] h.2))))), (first (inputs "::" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))).val] (first (rest (inputs "arguments_from" [v7.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))).val] h.2)))))))), (first (inputs "::" [v4.val,(@F.nil_0 .t_value).val] (first (rest (inputs "::" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))).val] (first (rest (inputs "arguments_from" [v7.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))).val] h.2)))))))))))⟩
  · rintro ⟨av2, av3, av4⟩
    exact safe (@F.arguments_from_2 v7 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))))) (@total_arguments_from_2 v7 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_define_prop_0).val,v6.val,v7.val] i3)))) (@total_sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) av2 (@total_sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)) av3 (@total_sym47 .t_value v4 (@F.nil_0 .t_value) av4 (@total_nil_0 .t_value).2).2).2).2).2

theorem domain_0629 (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_value) : Safe (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))).val] h.2)), (first (inputs "::" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))).val] h.2))))), (first (inputs "::" [v4.val,(@F.nil_0 .t_value).val] (first (rest (inputs "::" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))).val] h.2))))))))⟩
  · rintro ⟨av2, av3, av4⟩
    exact safe (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))) (@total_sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) av2 (@total_sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)) av3 (@total_sym47 .t_value v4 (@F.nil_0 .t_value) av4 (@total_nil_0 .t_value).2).2).2).2

theorem domain_0630 (v3 : E .t_value) (v4 : E .t_value) : Safe (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) ↔ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "::" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] h.2)), (first (inputs "::" [v4.val,(@F.nil_0 .t_value).val] (first (rest (inputs "::" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] h.2)))))⟩
  · rintro ⟨av3, av4⟩
    exact safe (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) (@total_sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)) av3 (@total_sym47 .t_value v4 (@F.nil_0 .t_value) av4 (@total_nil_0 .t_value).2).2).2

theorem domain_0631 (v2 : E .t_value) (v3 : E .t_value) (v4 : E .t_value) : Safe (@F.spec_call_object_define_prop_1_3 v2 v3 v4) ↔ v2.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "spec_call_object_define_prop_1" [v2.val,v3.val,v4.val] h.2)), (first (rest (inputs "spec_call_object_define_prop_1" [v2.val,v3.val,v4.val] h.2))), (first (rest (rest (inputs "spec_call_object_define_prop_1" [v2.val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av2, av3, av4⟩
    exact safe (@F.spec_call_object_define_prop_1_3 v2 v3 v4) (@total_spec_call_object_define_prop_1_3 v2 v3 v4 av2 av3 av4).2

theorem domain_0632 (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E .t_value) : Safe (@F.spec_call_object_define_prop_1_3 (@F.value_object_1 v2) v3 v4) ↔ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_object_define_prop_1" [(@F.value_object_1 v2).val,v3.val,v4.val] h.2))), (first (rest (rest (inputs "spec_call_object_define_prop_1" [(@F.value_object_1 v2).val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av3, av4⟩
    exact safe (@F.spec_call_object_define_prop_1_3 (@F.value_object_1 v2) v3 v4) (@total_spec_call_object_define_prop_1_3 (@F.value_object_1 v2) v3 v4 (@total_value_object_1 v2 (Witness.total v2 rfl)).2 av3 av4).2

theorem domain_0633 (v0 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_value) : Safe (@F.spec_call_object_define_prop_2_3 v3 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) v5) ↔ v0.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_define_prop_2" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val] h.2))))), (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_define_prop_2" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val] h.2)))))))))))))), (first (rest (rest (inputs "spec_call_object_define_prop_2" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val] h.2))))⟩
  · rintro ⟨av0, av4, av5⟩
    exact safe (@F.spec_call_object_define_prop_2_3 v3 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) v5) (@total_spec_call_object_define_prop_2_3 v3 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) v5 (Witness.total v3 rfl) (@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) av0 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 av4).2).2).2).2).2 av5).2

theorem domain_0634 (v0 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_descriptor) : Safe (@F.spec_call_object_define_prop_3_3 v3 v4 (@F.ret_2 .t_descriptor v0 v5)) ↔ v0.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v0.val,v5.val] (first (rest (rest (inputs "spec_call_object_define_prop_3" [v3.val,v4.val,(@F.ret_2 .t_descriptor v0 v5).val] h.2)))))), (first (rest (inputs "spec_call_object_define_prop_3" [v3.val,v4.val,(@F.ret_2 .t_descriptor v0 v5).val] h.2))), (first (rest (inputs "ret" [v0.val,v5.val] (first (rest (rest (inputs "spec_call_object_define_prop_3" [v3.val,v4.val,(@F.ret_2 .t_descriptor v0 v5).val] h.2)))))))⟩
  · rintro ⟨av0, av4, av5⟩
    exact safe (@F.spec_call_object_define_prop_3_3 v3 v4 (@F.ret_2 .t_descriptor v0 v5)) (@total_spec_call_object_define_prop_3_3 v3 v4 (@F.ret_2 .t_descriptor v0 v5) (Witness.total v3 rfl) av4 (@total_ret_2 .t_descriptor v0 v5 av0 av5).2).2

theorem domain_0635 (v0 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_bool) : Safe (@F.spec_call_object_define_prop_4_2 v3 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))))) ↔ v0.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val] (first (rest (inputs "spec_call_object_define_prop_4" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] h.2))))), (first (inputs "prim_bool" [v4.val] (first (inputs "value_prim" [(@F.prim_bool_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val] (first (rest (inputs "spec_call_object_define_prop_4" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] h.2))))))))))))))⟩
  · rintro ⟨av0, av4⟩
    exact safe (@F.spec_call_object_define_prop_4_2 v3 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))))) (@total_spec_call_object_define_prop_4_2 v3 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))) (Witness.total v3 rfl) (@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) av0 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) (@total_value_prim_1 (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 av4).2).2).2).2).2).2

theorem domain_0636 (v5 : E .t_value) (v6 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_object_define_props_0) v5 v6) ↔ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_define_props_0).val,v5.val,v6.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_define_props_0).val,v5.val,v6.val] h.2))))⟩
  · rintro ⟨av5, av6⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_object_define_props_0) v5 v6) (@total_spec_call_prealloc_3 (@F.prealloc_object_define_props_0) v5 v6 (@total_prealloc_object_define_props_0).2 av5 av6).2

theorem domain_0637 (v2 : E .t_value) (v3 : E .t_value) (v5 : E .t_value) (v6 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_define_props_0) v5 v6).val.ok = true) : Safe (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)))) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] h.2))))), (first (inputs "::" [v3.val,(@F.nil_0 .t_value).val] (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] h.2))))))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)))) (@total_arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_define_props_0).val,v5.val,v6.val] i3)))) (@total_sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)) av2 (@total_sym47 .t_value v3 (@F.nil_0 .t_value) av3 (@total_nil_0 .t_value).2).2).2).2

theorem domain_0638 (v2 : E .t_value) (v3 : E .t_value) : Safe (@F.spec_call_object_define_props_1_2 v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "spec_call_object_define_props_1" [v2.val,v3.val] h.2)), (first (rest (inputs "spec_call_object_define_props_1" [v2.val,v3.val] h.2)))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_object_define_props_1_2 v2 v3) (@total_spec_call_object_define_props_1_2 v2 v3 av2 av3).2

theorem domain_0639 (v2 : E .t_object_loc) (v3 : E .t_value) : Safe (@F.spec_call_object_define_props_1_2 (@F.value_object_1 v2) v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_call_object_define_props_1" [(@F.value_object_1 v2).val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_call_object_define_props_1_2 (@F.value_object_1 v2) v3) (@total_spec_call_object_define_props_1_2 (@F.value_object_1 v2) v3 (@total_value_object_1 v2 (Witness.total v2 rfl)).2 av3).2

theorem domain_0640 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_object_loc) : Safe (@F.spec_call_object_define_props_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))) v3) ↔ v1.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))).val] (first (inputs "spec_call_object_define_props_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val,v3.val] h.2))))
  · rintro av1
    exact safe (@F.spec_call_object_define_props_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))) v3) (@total_spec_call_object_define_props_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))) v3 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)) (@total_resvalue_value_1 (@F.value_object_1 v4) (@total_value_object_1 v4 (Witness.total v4 rfl)).2).2).2).2 (Witness.total v3 rfl)).2

theorem domain_0641 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_object_loc) (v5 : E (.seq .t_string)) (i3 : (@F.spec_call_object_define_props_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))) v3).val.ok = true) : Safe (@F.object_properties_enumerable_keys_as_list_3 v1 v4 v5) ↔ v5.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "object_properties_enumerable_keys_as_list" [v1.val,v4.val,v5.val] h.2))))
  · rintro av5
    exact safe (@F.object_properties_enumerable_keys_as_list_3 v1 v4 v5) (@total_object_properties_enumerable_keys_as_list_3 v1 v4 v5 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))).val] (first (inputs "spec_call_object_define_props_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val,v3.val] i3)))) (Witness.total v4 rfl) av5).2

theorem domain_0642 (v2 : E .t_object_loc) (v3 : E .t_object_loc) (v4 : E (.seq (.pair .t_string .t_descriptor))) : Safe (@F.spec_call_object_define_props_3_4 v2 v3 (@F.nil_0 .t_string) v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (rest (inputs "spec_call_object_define_props_3" [v2.val,v3.val,(@F.nil_0 .t_string).val,v4.val] h.2)))))
  · rintro av4
    exact safe (@F.spec_call_object_define_props_3_4 v2 v3 (@F.nil_0 .t_string) v4) (@total_spec_call_object_define_props_3_4 v2 v3 (@F.nil_0 .t_string) v4 (Witness.total v2 rfl) (Witness.total v3 rfl) (@total_nil_0 .t_string).2 av4).2

theorem domain_0643 (v2 : E .t_object_loc) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E (.seq .t_string)) (v6 : E (.seq (.pair .t_string .t_descriptor))) : Safe (@F.spec_call_object_define_props_3_4 v2 v3 (@F.sym47 .t_string v4 v5) v6) ↔ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "::" [v4.val,v5.val] (first (rest (rest (inputs "spec_call_object_define_props_3" [v2.val,v3.val,(@F.sym47 .t_string v4 v5).val,v6.val] h.2)))))), (first (rest (inputs "::" [v4.val,v5.val] (first (rest (rest (inputs "spec_call_object_define_props_3" [v2.val,v3.val,(@F.sym47 .t_string v4 v5).val,v6.val] h.2))))))), (first (rest (rest (rest (inputs "spec_call_object_define_props_3" [v2.val,v3.val,(@F.sym47 .t_string v4 v5).val,v6.val] h.2)))))⟩
  · rintro ⟨av4, av5, av6⟩
    exact safe (@F.spec_call_object_define_props_3_4 v2 v3 (@F.sym47 .t_string v4 v5) v6) (@total_spec_call_object_define_props_3_4 v2 v3 (@F.sym47 .t_string v4 v5) v6 (Witness.total v2 rfl) (Witness.total v3 rfl) (@total_sym47 .t_string v4 v5 av4 av5).2 av6).2

theorem domain_0644 (v1 : E .t_state) (v3 : E .t_value) (v4 : E .t_object_loc) (v5 : E .t_object_loc) (v8 : E .t_string) (v9 : E (.seq .t_string)) (v10 : E (.seq (.pair .t_string .t_descriptor))) : Safe (@F.spec_call_object_define_props_4_6 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))) v4 v5 v8 v9 v10) ↔ v1.val.ok = true ∧ v10.val.ok = true ∧ v3.val.ok = true ∧ v8.val.ok = true ∧ v9.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] h.2)))), (first (rest (rest (rest (rest (rest (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] h.2))))))), (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] h.2))))))))), (first (rest (rest (rest (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] h.2))))), (first (rest (rest (rest (rest (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] h.2))))))⟩
  · rintro ⟨av1, av10, av3, av8, av9⟩
    exact safe (@F.spec_call_object_define_props_4_6 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))) v4 v5 v8 v9 v10) (@total_spec_call_object_define_props_4_6 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))) v4 v5 v8 v9 v10 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 av3).2).2).2 (Witness.total v4 rfl) (Witness.total v5 rfl) av8 av9 av10).2

theorem domain_0645 (v0 : E .t_state) (v3 : E .t_descriptor) (v4 : E .t_object_loc) (v5 : E .t_object_loc) (v7 : E .t_string) (v8 : E (.seq .t_string)) (v9 : E (.seq (.pair .t_string .t_descriptor))) : Safe (@F.spec_call_object_define_props_5_6 v4 v5 v7 v8 v9 (@F.ret_2 .t_descriptor v0 v3)) ↔ v0.val.ok = true ∧ v3.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true ∧ v9.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v0.val,v3.val] (first (rest (rest (rest (rest (rest (inputs "spec_call_object_define_props_5" [v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val] h.2))))))))), (first (rest (inputs "ret" [v0.val,v3.val] (first (rest (rest (rest (rest (rest (inputs "spec_call_object_define_props_5" [v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val] h.2)))))))))), (first (rest (rest (inputs "spec_call_object_define_props_5" [v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val] h.2)))), (first (rest (rest (rest (inputs "spec_call_object_define_props_5" [v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val] h.2))))), (first (rest (rest (rest (rest (inputs "spec_call_object_define_props_5" [v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val] h.2))))))⟩
  · rintro ⟨av0, av3, av7, av8, av9⟩
    exact safe (@F.spec_call_object_define_props_5_6 v4 v5 v7 v8 v9 (@F.ret_2 .t_descriptor v0 v3)) (@total_spec_call_object_define_props_5_6 v4 v5 v7 v8 v9 (@F.ret_2 .t_descriptor v0 v3) (Witness.total v4 rfl) (Witness.total v5 rfl) av7 av8 av9 (@total_ret_2 .t_descriptor v0 v3 av0 av3).2).2

theorem domain_0646 (v2 : E .t_object_loc) (v3 : E .t_string) (v4 : E .t_descriptor) (v5 : E (.seq (.pair .t_string .t_descriptor))) : Safe (@F.spec_call_object_define_props_6_2 v2 (@F.sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5)) ↔ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "," [v3.val,v4.val] (first (inputs "::" [(@F.sym42 .t_string .t_descriptor v3 v4).val,v5.val] (first (rest (inputs "spec_call_object_define_props_6" [v2.val,(@F.sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5).val] h.2))))))), (first (rest (inputs "," [v3.val,v4.val] (first (inputs "::" [(@F.sym42 .t_string .t_descriptor v3 v4).val,v5.val] (first (rest (inputs "spec_call_object_define_props_6" [v2.val,(@F.sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5).val] h.2)))))))), (first (rest (inputs "::" [(@F.sym42 .t_string .t_descriptor v3 v4).val,v5.val] (first (rest (inputs "spec_call_object_define_props_6" [v2.val,(@F.sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5).val] h.2))))))⟩
  · rintro ⟨av3, av4, av5⟩
    exact safe (@F.spec_call_object_define_props_6_2 v2 (@F.sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5)) (@total_spec_call_object_define_props_6_2 v2 (@F.sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5) (Witness.total v2 rfl) (@total_sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5 (@total_sym42 .t_string .t_descriptor v3 v4 av3 av4).2 av5).2).2

theorem domain_0647 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E (.seq (.pair .t_string .t_descriptor))) (v5 : E .t_bool) : Safe (@F.spec_call_object_define_props_7_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))) v3 v4) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] (first (inputs "spec_call_object_define_props_7" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v3.val,v4.val] h.2)))), (first (rest (rest (inputs "spec_call_object_define_props_7" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v3.val,v4.val] h.2)))), (first (inputs "prim_bool" [v5.val] (first (inputs "value_prim" [(@F.prim_bool_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] (first (inputs "spec_call_object_define_props_7" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v3.val,v4.val] h.2)))))))))))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.spec_call_object_define_props_7_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))) v3 v4) (@total_spec_call_object_define_props_7_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))) v3 v4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)) (@total_value_prim_1 (@F.prim_bool_1 v5) (@total_prim_bool_1 v5 av5).2).2).2).2).2 (Witness.total v3 rfl) av4).2

theorem domain_0648 (v4 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_object_seal_0) v4 v5) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_seal_0).val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_seal_0).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_object_seal_0) v4 v5) (@total_spec_call_prealloc_3 (@F.prealloc_object_seal_0) v4 v5 (@total_prealloc_object_seal_0).2 av4 av5).2

theorem domain_0649 (v2 : E .t_value) (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_seal_0) v4 v5).val.ok = true) : Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av2
    exact safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) (@total_arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_seal_0).val,v4.val,v5.val] i3)))) (@total_sym47 .t_value v2 (@F.nil_0 .t_value) av2 (@total_nil_0 .t_value).2).2).2

theorem domain_0650 (v2 : E .t_value) : Safe (@F.spec_call_object_seal_1_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_call_object_seal_1" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_call_object_seal_1_1 v2) (@total_spec_call_object_seal_1_1 v2 av2).2

theorem domain_0651 (v0 : E .t_state) (v2 : E .t_object_loc) (v3 : E (.seq .t_string)) (i1 : v0.val.ok = true) : Safe (@F.object_properties_keys_as_list_3 v0 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] h.2))))
  · rintro av3
    exact safe (@F.object_properties_keys_as_list_3 v0 v2 v3) (@total_object_properties_keys_as_list_3 v0 v2 v3 i1 (Witness.total v2 rfl) av3).2

theorem domain_0652 (v2 : E .t_object_loc) (v3 : E (.seq .t_string)) (v4 : E .t_string) : Safe (@F.spec_call_object_seal_2_2 v2 (@F.sym47 .t_string v4 v3)) ↔ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_seal_2" [v2.val,(@F.sym47 .t_string v4 v3).val] h.2)))))), (first (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_seal_2" [v2.val,(@F.sym47 .t_string v4 v3).val] h.2)))))⟩
  · rintro ⟨av3, av4⟩
    exact safe (@F.spec_call_object_seal_2_2 v2 (@F.sym47 .t_string v4 v3)) (@total_spec_call_object_seal_2_2 v2 (@F.sym47 .t_string v4 v3) (Witness.total v2 rfl) (@total_sym47 .t_string v4 v3 av4 av3).2).2

theorem domain_0653 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E (.seq .t_string)) (v5 : E .t_string) (v6 : E .t_attributes) : Safe (@F.spec_call_object_seal_3_4 v3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v6))) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] h.2))))))), (first (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] h.2)))), (first (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] h.2))), (first (inputs "full_descriptor_some" [v6.val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] h.2))))))))))⟩
  · rintro ⟨av1, av4, av5, av6⟩
    exact safe (@F.spec_call_object_seal_3_4 v3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v6))) (@total_spec_call_object_seal_3_4 v3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v6)) (Witness.total v3 rfl) av5 av4 (@total_dret_2 v1 (@F.full_descriptor_some_1 v6) av1 (@total_full_descriptor_some_1 v6 av6).2).2).2

theorem domain_0654 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E (.seq .t_string)) (v5 : E .t_bool) : Safe (@F.spec_call_object_seal_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))))) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] (first (rest (rest (inputs "spec_call_object_seal_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] h.2)))))), (first (rest (inputs "spec_call_object_seal_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] h.2))), (first (inputs "prim_bool" [v5.val] (first (inputs "value_prim" [(@F.prim_bool_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] (first (rest (rest (inputs "spec_call_object_seal_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] h.2)))))))))))))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.spec_call_object_seal_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))))) (@total_spec_call_object_seal_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))) (Witness.total v3 rfl) av4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)) (@total_value_prim_1 (@F.prim_bool_1 v5) (@total_prim_bool_1 v5 av5).2).2).2).2).2).2

theorem domain_0655 (v0 : E .t_state) (v1 : E .t_state) (v3 : E .t_object_loc) (i1 : v0.val.ok = true) : Safe (@F.object_heap_set_extensible_4 (@F.false_0) v0 v3 v1) ↔ v1.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (rest (inputs "object_heap_set_extensible" [(@F.false_0).val,v0.val,v3.val,v1.val] h.2)))))
  · rintro av1
    exact safe (@F.object_heap_set_extensible_4 (@F.false_0) v0 v3 v1) (@total_object_heap_set_extensible_4 (@F.false_0) v0 v3 v1 (@total_false_0).2 i1 (Witness.total v3 rfl) av1).2

theorem domain_0656 (v4 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_object_freeze_0) v4 v5) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_freeze_0).val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_freeze_0).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_object_freeze_0) v4 v5) (@total_spec_call_prealloc_3 (@F.prealloc_object_freeze_0) v4 v5 (@total_prealloc_object_freeze_0).2 av4 av5).2

theorem domain_0657 (v2 : E .t_value) (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_freeze_0) v4 v5).val.ok = true) : Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av2
    exact safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) (@total_arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_freeze_0).val,v4.val,v5.val] i3)))) (@total_sym47 .t_value v2 (@F.nil_0 .t_value) av2 (@total_nil_0 .t_value).2).2).2

theorem domain_0658 (v2 : E .t_value) : Safe (@F.spec_call_object_freeze_1_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_call_object_freeze_1" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_call_object_freeze_1_1 v2) (@total_spec_call_object_freeze_1_1 v2 av2).2

theorem domain_0659 (v2 : E .t_object_loc) (v3 : E (.seq .t_string)) (v4 : E .t_string) : Safe (@F.spec_call_object_freeze_2_2 v2 (@F.sym47 .t_string v4 v3)) ↔ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_freeze_2" [v2.val,(@F.sym47 .t_string v4 v3).val] h.2)))))), (first (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_freeze_2" [v2.val,(@F.sym47 .t_string v4 v3).val] h.2)))))⟩
  · rintro ⟨av3, av4⟩
    exact safe (@F.spec_call_object_freeze_2_2 v2 (@F.sym47 .t_string v4 v3)) (@total_spec_call_object_freeze_2_2 v2 (@F.sym47 .t_string v4 v3) (Witness.total v2 rfl) (@total_sym47 .t_string v4 v3 av4 av3).2).2

theorem domain_0660 (v1 : E .t_state) (v3 : E .t_attributes) (v5 : E (.seq .t_string)) (v6 : E .t_object_loc) (v7 : E .t_string) : Safe (@F.spec_call_object_freeze_3_4 v6 v7 v5 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v5.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (rest (inputs "spec_call_object_freeze_3" [v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] h.2))))))), (first (inputs "full_descriptor_some" [v3.val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (rest (inputs "spec_call_object_freeze_3" [v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] h.2)))))))))), (first (rest (rest (inputs "spec_call_object_freeze_3" [v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] h.2)))), (first (rest (inputs "spec_call_object_freeze_3" [v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] h.2)))⟩
  · rintro ⟨av1, av3, av5, av7⟩
    exact safe (@F.spec_call_object_freeze_3_4 v6 v7 v5 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))) (@total_spec_call_object_freeze_3_4 v6 v7 v5 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3)) (Witness.total v6 rfl) av7 av5 (@total_dret_2 v1 (@F.full_descriptor_some_1 v3) av1 (@total_full_descriptor_some_1 v3 av3).2).2).2

theorem domain_0661 (local0 : E .t_attributes_data) : Safe (@F.attributes_data_of_1 (choose (holds (F.attributes_data_writable_1 local0)) (F.attributes_data_with_writable_2 local0 (F.false_0)) local0)) ↔ local0.val.ok = true := by
  constructor
  · intro h; exact (chosen (first (inputs "attributes_data_of" [(choose (holds (F.attributes_data_writable_1 local0)) (F.attributes_data_with_writable_2 local0 (F.false_0)) local0).val] h.2)) (fun l => (first (inputs "attributes_data_with_writable" [local0.val,(@F.false_0).val] l))) (fun r => r))
  · rintro alocal0
    exact safe (@F.attributes_data_of_1 (choose (holds (F.attributes_data_writable_1 local0)) (F.attributes_data_with_writable_2 local0 (F.false_0)) local0)) (@total_attributes_data_of_1 (choose (holds (F.attributes_data_writable_1 local0)) (F.attributes_data_with_writable_2 local0 (F.false_0)) local0) (alternatives (holds (F.attributes_data_writable_1 local0)) (@F.attributes_data_with_writable_2 local0 (@F.false_0)) local0 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeData local0 (Stored.dataFits local0 alocal0); exact (@total_attributes_data_with_writable_2 local0 (@F.false_0) alocal0 (@total_false_0).2 w_0_0 w_0_1 w_0_2 w_0_3 w_0_4).2) alocal0)).2

theorem domain_0662 (local0 : E .t_attributes_data) : Safe (@F.attributes_data_writable_1 local0) ↔ local0.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "attributes_data_writable" [local0.val] h.2))
  · rintro alocal0
    exact safe (@F.attributes_data_writable_1 local0) (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeData local0 (Stored.dataFits local0 alocal0); exact (@total_attributes_data_writable_1 local0 alocal0 w_0_0 w_0_1 w_0_2 w_0_3 w_0_4).2)

theorem domain_0663 (local0 : E .t_attributes_data) : Safe (@F.attributes_data_with_writable_2 local0 (@F.false_0)) ↔ local0.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "attributes_data_with_writable" [local0.val,(@F.false_0).val] h.2))
  · rintro alocal0
    exact safe (@F.attributes_data_with_writable_2 local0 (@F.false_0)) (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeData local0 (Stored.dataFits local0 alocal0); exact (@total_attributes_data_with_writable_2 local0 (@F.false_0) alocal0 (@total_false_0).2 w_0_0 w_0_1 w_0_2 w_0_3 w_0_4).2)

theorem domain_0664 (v2 : E .t_attributes) (v4 : E (.seq .t_string)) (v5 : E .t_object_loc) (v6 : E .t_string) : Safe (@F.spec_call_object_freeze_4_4 v5 v6 v4 (@F.full_descriptor_some_1 v2)) ↔ v2.val.ok = true ∧ v4.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "full_descriptor_some" [v2.val] (first (rest (rest (rest (inputs "spec_call_object_freeze_4" [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] h.2))))))), (first (rest (rest (inputs "spec_call_object_freeze_4" [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] h.2)))), (first (rest (inputs "spec_call_object_freeze_4" [v5.val,v6.val,v4.val,(@F.full_descriptor_some_1 v2).val] h.2)))⟩
  · rintro ⟨av2, av4, av6⟩
    exact safe (@F.spec_call_object_freeze_4_4 v5 v6 v4 (@F.full_descriptor_some_1 v2)) (@total_spec_call_object_freeze_4_4 v5 v6 v4 (@F.full_descriptor_some_1 v2) (Witness.total v5 rfl) av6 av4 (@total_full_descriptor_some_1 v2 av2).2).2

theorem domain_0665 (v1 : E .t_state) (v3 : E (.seq .t_string)) (v4 : E .t_object_loc) (v5 : E .t_bool) : Safe (@F.spec_call_object_freeze_5_3 v4 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] (first (rest (rest (inputs "spec_call_object_freeze_5" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] h.2)))))), (first (rest (inputs "spec_call_object_freeze_5" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] h.2))), (first (inputs "prim_bool" [v5.val] (first (inputs "value_prim" [(@F.prim_bool_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] (first (rest (rest (inputs "spec_call_object_freeze_5" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] h.2)))))))))))))))⟩
  · rintro ⟨av1, av3, av5⟩
    exact safe (@F.spec_call_object_freeze_5_3 v4 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))))) (@total_spec_call_object_freeze_5_3 v4 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))) (Witness.total v4 rfl) av3 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)) (@total_value_prim_1 (@F.prim_bool_1 v5) (@total_prim_bool_1 v5 av5).2).2).2).2).2).2

theorem domain_0666 (v4 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_object_prevent_extensions_0) v4 v5) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_prevent_extensions_0).val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_prevent_extensions_0).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_object_prevent_extensions_0) v4 v5) (@total_spec_call_prealloc_3 (@F.prealloc_object_prevent_extensions_0) v4 v5 (@total_prealloc_object_prevent_extensions_0).2 av4 av5).2

theorem domain_0667 (v2 : E .t_value) (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_prevent_extensions_0) v4 v5).val.ok = true) : Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av2
    exact safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) (@total_arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_prevent_extensions_0).val,v4.val,v5.val] i3)))) (@total_sym47 .t_value v2 (@F.nil_0 .t_value) av2 (@total_nil_0 .t_value).2).2).2

theorem domain_0668 (v2 : E .t_value) : Safe (@F.spec_call_object_prevent_extensions_1_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_call_object_prevent_extensions_1" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_call_object_prevent_extensions_1_1 v2) (@total_spec_call_object_prevent_extensions_1_1 v2 av2).2

theorem domain_0669 (v0 : E .t_state) (v3 : E .t_object) (v5 : E .t_object_loc) (i1 : v0.val.ok = true) : Safe (@F.object_binds_3 v0 v5 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "object_binds" [v0.val,v5.val,v3.val] h.2))))
  · rintro av3
    exact safe (@F.object_binds_3 v0 v5 v3) (@total_object_binds_3 v0 v5 v3 i1 (Witness.total v5 rfl) av3).2

theorem domain_0670 (v4 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_object_is_sealed_0) v4 v5) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_is_sealed_0).val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_is_sealed_0).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_object_is_sealed_0) v4 v5) (@total_spec_call_prealloc_3 (@F.prealloc_object_is_sealed_0) v4 v5 (@total_prealloc_object_is_sealed_0).2 av4 av5).2

theorem domain_0671 (v2 : E .t_value) (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_is_sealed_0) v4 v5).val.ok = true) : Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av2
    exact safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) (@total_arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_is_sealed_0).val,v4.val,v5.val] i3)))) (@total_sym47 .t_value v2 (@F.nil_0 .t_value) av2 (@total_nil_0 .t_value).2).2).2

theorem domain_0672 (v2 : E .t_value) : Safe (@F.spec_call_object_is_sealed_1_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_call_object_is_sealed_1" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_call_object_is_sealed_1_1 v2) (@total_spec_call_object_is_sealed_1_1 v2 av2).2

theorem domain_0673 (v2 : E .t_object_loc) (v3 : E (.seq .t_string)) (v4 : E .t_string) : Safe (@F.spec_call_object_is_sealed_2_2 v2 (@F.sym47 .t_string v4 v3)) ↔ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_is_sealed_2" [v2.val,(@F.sym47 .t_string v4 v3).val] h.2)))))), (first (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_is_sealed_2" [v2.val,(@F.sym47 .t_string v4 v3).val] h.2)))))⟩
  · rintro ⟨av3, av4⟩
    exact safe (@F.spec_call_object_is_sealed_2_2 v2 (@F.sym47 .t_string v4 v3)) (@total_spec_call_object_is_sealed_2_2 v2 (@F.sym47 .t_string v4 v3) (Witness.total v2 rfl) (@total_sym47 .t_string v4 v3 av4 av3).2).2

theorem domain_0674 (v1 : E .t_state) (v3 : E .t_attributes) (v4 : E (.seq .t_string)) (v5 : E .t_object_loc) : Safe (@F.spec_call_object_is_sealed_3_3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (inputs "spec_call_object_is_sealed_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] h.2)))))), (first (inputs "full_descriptor_some" [v3.val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (inputs "spec_call_object_is_sealed_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] h.2))))))))), (first (rest (inputs "spec_call_object_is_sealed_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] h.2)))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.spec_call_object_is_sealed_3_3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))) (@total_spec_call_object_is_sealed_3_3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3)) (Witness.total v5 rfl) av4 (@total_dret_2 v1 (@F.full_descriptor_some_1 v3) av1 (@total_full_descriptor_some_1 v3 av3).2).2).2

theorem domain_0675 (v0 : E .t_state) (v2 : E .t_object_loc) (v3 : E .t_bool) (i1 : v0.val.ok = true) : Safe (@F.object_extensible_3 v0 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "object_extensible" [v0.val,v2.val,v3.val] h.2))))
  · rintro av3
    exact safe (@F.object_extensible_3 v0 v2 v3) (@total_object_extensible_3 v0 v2 v3 i1 (Witness.total v2 rfl) av3).2

theorem domain_0676 (v4 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_object_is_frozen_0) v4 v5) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_is_frozen_0).val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_is_frozen_0).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_object_is_frozen_0) v4 v5) (@total_spec_call_prealloc_3 (@F.prealloc_object_is_frozen_0) v4 v5 (@total_prealloc_object_is_frozen_0).2 av4 av5).2

theorem domain_0677 (v2 : E .t_value) (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_is_frozen_0) v4 v5).val.ok = true) : Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av2
    exact safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) (@total_arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_is_frozen_0).val,v4.val,v5.val] i3)))) (@total_sym47 .t_value v2 (@F.nil_0 .t_value) av2 (@total_nil_0 .t_value).2).2).2

theorem domain_0678 (v2 : E .t_value) : Safe (@F.spec_call_object_is_frozen_1_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_call_object_is_frozen_1" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_call_object_is_frozen_1_1 v2) (@total_spec_call_object_is_frozen_1_1 v2 av2).2

theorem domain_0679 (v2 : E .t_object_loc) (v3 : E (.seq .t_string)) (v4 : E .t_string) : Safe (@F.spec_call_object_is_frozen_2_2 v2 (@F.sym47 .t_string v4 v3)) ↔ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_is_frozen_2" [v2.val,(@F.sym47 .t_string v4 v3).val] h.2)))))), (first (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_is_frozen_2" [v2.val,(@F.sym47 .t_string v4 v3).val] h.2)))))⟩
  · rintro ⟨av3, av4⟩
    exact safe (@F.spec_call_object_is_frozen_2_2 v2 (@F.sym47 .t_string v4 v3)) (@total_spec_call_object_is_frozen_2_2 v2 (@F.sym47 .t_string v4 v3) (Witness.total v2 rfl) (@total_sym47 .t_string v4 v3 av4 av3).2).2

theorem domain_0680 (v1 : E .t_state) (v3 : E .t_attributes) (v4 : E (.seq .t_string)) (v5 : E .t_object_loc) : Safe (@F.spec_call_object_is_frozen_3_3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] h.2)))))), (first (inputs "full_descriptor_some" [v3.val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (rest (rest (inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] h.2))))))))), (first (rest (inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] h.2)))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.spec_call_object_is_frozen_3_3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))) (@total_spec_call_object_is_frozen_3_3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3)) (Witness.total v5 rfl) av4 (@total_dret_2 v1 (@F.full_descriptor_some_1 v3) av1 (@total_full_descriptor_some_1 v3 av3).2).2).2

theorem domain_0681 (v2 : E .t_attributes) (v3 : E (.seq .t_string)) (v4 : E .t_object_loc) : Safe (@F.spec_call_object_is_frozen_4_3 v4 v3 (@F.full_descriptor_some_1 v2)) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "full_descriptor_some" [v2.val] (first (rest (rest (inputs "spec_call_object_is_frozen_4" [v4.val,v3.val,(@F.full_descriptor_some_1 v2).val] h.2)))))), (first (rest (inputs "spec_call_object_is_frozen_4" [v4.val,v3.val,(@F.full_descriptor_some_1 v2).val] h.2)))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_object_is_frozen_4_3 v4 v3 (@F.full_descriptor_some_1 v2)) (@total_spec_call_object_is_frozen_4_3 v4 v3 (@F.full_descriptor_some_1 v2) (Witness.total v4 rfl) av3 (@total_full_descriptor_some_1 v2 av2).2).2

theorem domain_0682 (v2 : E .t_attributes) (v3 : E (.seq .t_string)) (v4 : E .t_object_loc) : Safe (@F.spec_call_object_is_frozen_5_3 v4 v3 (@F.full_descriptor_some_1 v2)) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "full_descriptor_some" [v2.val] (first (rest (rest (inputs "spec_call_object_is_frozen_5" [v4.val,v3.val,(@F.full_descriptor_some_1 v2).val] h.2)))))), (first (rest (inputs "spec_call_object_is_frozen_5" [v4.val,v3.val,(@F.full_descriptor_some_1 v2).val] h.2)))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_object_is_frozen_5_3 v4 v3 (@F.full_descriptor_some_1 v2)) (@total_spec_call_object_is_frozen_5_3 v4 v3 (@F.full_descriptor_some_1 v2) (Witness.total v4 rfl) av3 (@total_full_descriptor_some_1 v2 av2).2).2

theorem domain_0683 (v4 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_object_is_extensible_0) v4 v5) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_is_extensible_0).val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_is_extensible_0).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_object_is_extensible_0) v4 v5) (@total_spec_call_prealloc_3 (@F.prealloc_object_is_extensible_0) v4 v5 (@total_prealloc_object_is_extensible_0).2 av4 av5).2

theorem domain_0684 (v2 : E .t_value) (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_is_extensible_0) v4 v5).val.ok = true) : Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av2
    exact safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) (@total_arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_is_extensible_0).val,v4.val,v5.val] i3)))) (@total_sym47 .t_value v2 (@F.nil_0 .t_value) av2 (@total_nil_0 .t_value).2).2).2

theorem domain_0685 (v2 : E .t_value) : Safe (@F.spec_call_object_is_extensible_1_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_call_object_is_extensible_1" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_call_object_is_extensible_1_1 v2) (@total_spec_call_object_is_extensible_1_1 v2 av2).2

theorem domain_0686 (v2 : E .t_value) (v3 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_to_string_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_to_string_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_to_string_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_to_string_0) v2 v3) (@total_spec_call_prealloc_3 (@F.prealloc_object_proto_to_string_0) v2 v3 (@total_prealloc_object_proto_to_string_0).2 av2 av3).2

theorem domain_0687 (v2 : E .t_value) : Safe (@F.spec_call_object_proto_to_string_1_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_call_object_proto_to_string_1" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_call_object_proto_to_string_1_1 v2) (@total_spec_call_object_proto_to_string_1_1 v2 av2).2

theorem domain_0688 (v1 : E .t_state) (v3 : E .t_object_loc) : Safe (@F.spec_call_object_proto_to_string_2_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))) ↔ v1.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_object_proto_to_string_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] h.2))))
  · rintro av1
    exact safe (@F.spec_call_object_proto_to_string_2_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))) (@total_spec_call_object_proto_to_string_2_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2).2

theorem domain_0689 (v1 : E .t_state) (v3 : E .t_object_loc) (v5 : E .t_string) (i3 : (@F.spec_call_object_proto_to_string_2_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))).val.ok = true) : Safe (@F.object_class_3 v1 v3 v5) ↔ v5.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "object_class" [v1.val,v3.val,v5.val] h.2))))
  · rintro av5
    exact safe (@F.object_class_3 v1 v3 v5) (@total_object_class_3 v1 v3 v5 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_object_proto_to_string_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))) (Witness.total v3 rfl) av5).2

theorem domain_0690 (v2 : E .t_value) (v3 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_value_of_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_value_of_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_value_of_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_value_of_0) v2 v3) (@total_spec_call_prealloc_3 (@F.prealloc_object_proto_value_of_0) v2 v3 (@total_prealloc_object_proto_value_of_0).2 av2 av3).2

theorem domain_0691 (v3 : E .t_value) (v4 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_has_own_prop_0) v3 v4) ↔ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_has_own_prop_0).val,v3.val,v4.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_has_own_prop_0).val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av3, av4⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_has_own_prop_0) v3 v4) (@total_spec_call_prealloc_3 (@F.prealloc_object_proto_has_own_prop_0) v3 v4 (@total_prealloc_object_proto_has_own_prop_0).2 av3 av4).2

theorem domain_0692 (v2 : E .t_value) (v3 : E .t_value) (v4 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_has_own_prop_0) v3 v4).val.ok = true) : Safe (@F.arguments_from_2 v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v4.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av2
    exact safe (@F.arguments_from_2 v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) (@total_arguments_from_2 v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_has_own_prop_0).val,v3.val,v4.val] i3)))) (@total_sym47 .t_value v2 (@F.nil_0 .t_value) av2 (@total_nil_0 .t_value).2).2).2

theorem domain_0693 (v1 : E .t_state) (v3 : E .t_value) (v4 : E .t_string) : Safe (@F.spec_call_object_proto_has_own_prop_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) v3) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_object_proto_has_own_prop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val] h.2)))), (first (rest (inputs "spec_call_object_proto_has_own_prop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val] h.2))), (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (inputs "spec_call_object_proto_has_own_prop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val] h.2)))))))))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.spec_call_object_proto_has_own_prop_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) v3) (@total_spec_call_object_proto_has_own_prop_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) v3 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 av4).2).2).2).2).2 av3).2

theorem domain_0694 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) : Safe (@F.spec_call_object_proto_has_own_prop_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_object_proto_has_own_prop_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] h.2)))), (first (rest (inputs "spec_call_object_proto_has_own_prop_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] h.2)))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_call_object_proto_has_own_prop_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4) (@total_spec_call_object_proto_has_own_prop_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2 av4).2

theorem domain_0695 (v1 : E .t_state) : Safe (@F.spec_call_object_proto_has_own_prop_3_1 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))) ↔ v1.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "ret" [v1.val,(@F.full_descriptor_undef_0).val] (first (inputs "spec_call_object_proto_has_own_prop_3" [(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] h.2))))
  · rintro av1
    exact safe (@F.spec_call_object_proto_has_own_prop_3_1 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))) (@total_spec_call_object_proto_has_own_prop_3_1 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)) (@total_ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0) av1 (@total_full_descriptor_undef_0).2).2).2

theorem domain_0696 (v1 : E .t_state) (v3 : E .t_attributes) : Safe (@F.spec_call_object_proto_has_own_prop_3_1 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (inputs "spec_call_object_proto_has_own_prop_3" [(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] h.2)))), (first (inputs "full_descriptor_some" [v3.val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v3).val] (first (inputs "spec_call_object_proto_has_own_prop_3" [(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] h.2)))))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.spec_call_object_proto_has_own_prop_3_1 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))) (@total_spec_call_object_proto_has_own_prop_3_1 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3)) (@total_dret_2 v1 (@F.full_descriptor_some_1 v3) av1 (@total_full_descriptor_some_1 v3 av3).2).2).2

theorem domain_0697 (v2 : E .t_value) (v3 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_is_prototype_of_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_is_prototype_of_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_is_prototype_of_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_is_prototype_of_0) v2 v3) (@total_spec_call_prealloc_3 (@F.prealloc_object_proto_is_prototype_of_0) v2 v3 (@total_prealloc_object_proto_is_prototype_of_0).2 av2 av3).2

theorem domain_0698 (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_value) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_is_prototype_of_0) v2 v3).val.ok = true) : Safe (@F.arguments_from_2 v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v4.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av4
    exact safe (@F.arguments_from_2 v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) (@total_arguments_from_2 v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_is_prototype_of_0).val,v2.val,v3.val] i3)))) (@total_sym47 .t_value v4 (@F.nil_0 .t_value) av4 (@total_nil_0 .t_value).2).2).2

theorem domain_0699 (v2 : E .t_value) (v3 : E .t_value) : Safe (@F.spec_call_object_proto_is_prototype_of_2_1_2 v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "spec_call_object_proto_is_prototype_of_2_1" [v2.val,v3.val] h.2)), (first (rest (inputs "spec_call_object_proto_is_prototype_of_2_1" [v2.val,v3.val] h.2)))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_object_proto_is_prototype_of_2_1_2 v2 v3) (@total_spec_call_object_proto_is_prototype_of_2_1_2 v2 v3 av2 av3).2

theorem domain_0700 (v2 : E .t_object_loc) (v3 : E .t_value) : Safe (@F.spec_call_object_proto_is_prototype_of_2_1_2 (@F.value_object_1 v2) v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_call_object_proto_is_prototype_of_2_1" [(@F.value_object_1 v2).val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_call_object_proto_is_prototype_of_2_1_2 (@F.value_object_1 v2) v3) (@total_spec_call_object_proto_is_prototype_of_2_1_2 (@F.value_object_1 v2) v3 (@total_value_object_1 v2 (Witness.total v2 rfl)).2 av3).2

theorem domain_0701 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_object_loc) : Safe (@F.spec_call_object_proto_is_prototype_of_2_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))) v3) ↔ v1.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))).val] (first (inputs "spec_call_object_proto_is_prototype_of_2_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val,v3.val] h.2))))
  · rintro av1
    exact safe (@F.spec_call_object_proto_is_prototype_of_2_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))) v3) (@total_spec_call_object_proto_is_prototype_of_2_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))) v3 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)) (@total_resvalue_value_1 (@F.value_object_1 v4) (@total_value_object_1 v4 (Witness.total v4 rfl)).2).2).2).2 (Witness.total v3 rfl)).2

theorem domain_0702 (v0 : E .t_state) (v2 : E .t_object_loc) (v4 : E .t_value) (i1 : v0.val.ok = true) : Safe (@F.object_proto_3 v0 v2 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "object_proto" [v0.val,v2.val,v4.val] h.2))))
  · rintro av4
    exact safe (@F.object_proto_3 v0 v2 v4) (@total_object_proto_3 v0 v2 v4 i1 (Witness.total v2 rfl) av4).2

theorem domain_0703 (v4 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_prop_is_enumerable_0) v4 v5) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_prop_is_enumerable_0).val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_prop_is_enumerable_0).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_prop_is_enumerable_0) v4 v5) (@total_spec_call_prealloc_3 (@F.prealloc_object_proto_prop_is_enumerable_0) v4 v5 (@total_prealloc_object_proto_prop_is_enumerable_0).2 av4 av5).2

theorem domain_0704 (v2 : E .t_value) (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_prop_is_enumerable_0) v4 v5).val.ok = true) : Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av2
    exact safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) (@total_arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_prop_is_enumerable_0).val,v4.val,v5.val] i3)))) (@total_sym47 .t_value v2 (@F.nil_0 .t_value) av2 (@total_nil_0 .t_value).2).2).2

theorem domain_0705 (v2 : E .t_value) (v3 : E .t_value) : Safe (@F.spec_call_object_proto_prop_is_enumerable_1_2 v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "spec_call_object_proto_prop_is_enumerable_1" [v2.val,v3.val] h.2)), (first (rest (inputs "spec_call_object_proto_prop_is_enumerable_1" [v2.val,v3.val] h.2)))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_object_proto_prop_is_enumerable_1_2 v2 v3) (@total_spec_call_object_proto_prop_is_enumerable_1_2 v2 v3 av2 av3).2

theorem domain_0706 (v1 : E .t_state) (v3 : E .t_value) (v4 : E .t_string) : Safe (@F.spec_call_object_proto_prop_is_enumerable_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_proto_prop_is_enumerable_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2))))), (first (inputs "spec_call_object_proto_prop_is_enumerable_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2)), (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_proto_prop_is_enumerable_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2))))))))))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.spec_call_object_proto_prop_is_enumerable_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))) (@total_spec_call_object_proto_prop_is_enumerable_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) av3 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 av4).2).2).2).2).2).2

theorem domain_0707 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) : Safe (@F.spec_call_object_proto_prop_is_enumerable_3_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_object_proto_prop_is_enumerable_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] h.2)))), (first (rest (inputs "spec_call_object_proto_prop_is_enumerable_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] h.2)))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_call_object_proto_prop_is_enumerable_3_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4) (@total_spec_call_object_proto_prop_is_enumerable_3_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2 av4).2

theorem domain_0708 (v0 : E .t_state) : Safe (@F.spec_call_object_proto_prop_is_enumerable_4_1 (@F.dret_2 v0 (@F.full_descriptor_undef_0))) ↔ v0.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "dret" [v0.val,(@F.full_descriptor_undef_0).val] (first (inputs "spec_call_object_proto_prop_is_enumerable_4" [(@F.dret_2 v0 (@F.full_descriptor_undef_0)).val] h.2))))
  · rintro av0
    exact safe (@F.spec_call_object_proto_prop_is_enumerable_4_1 (@F.dret_2 v0 (@F.full_descriptor_undef_0))) (@total_spec_call_object_proto_prop_is_enumerable_4_1 (@F.dret_2 v0 (@F.full_descriptor_undef_0)) (@total_dret_2 v0 (@F.full_descriptor_undef_0) av0 (@total_full_descriptor_undef_0).2).2).2

theorem domain_0709 (v0 : E .t_state) (v3 : E .t_attributes) : Safe (@F.spec_call_object_proto_prop_is_enumerable_4_1 (@F.dret_2 v0 (@F.full_descriptor_some_1 v3))) ↔ v0.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "dret" [v0.val,(@F.full_descriptor_some_1 v3).val] (first (inputs "spec_call_object_proto_prop_is_enumerable_4" [(@F.dret_2 v0 (@F.full_descriptor_some_1 v3)).val] h.2)))), (first (inputs "full_descriptor_some" [v3.val] (first (rest (inputs "dret" [v0.val,(@F.full_descriptor_some_1 v3).val] (first (inputs "spec_call_object_proto_prop_is_enumerable_4" [(@F.dret_2 v0 (@F.full_descriptor_some_1 v3)).val] h.2)))))))⟩
  · rintro ⟨av0, av3⟩
    exact safe (@F.spec_call_object_proto_prop_is_enumerable_4_1 (@F.dret_2 v0 (@F.full_descriptor_some_1 v3))) (@total_spec_call_object_proto_prop_is_enumerable_4_1 (@F.dret_2 v0 (@F.full_descriptor_some_1 v3)) (@total_dret_2 v0 (@F.full_descriptor_some_1 v3) av0 (@total_full_descriptor_some_1 v3 av3).2).2).2

theorem domain_0710 (v2 : E .t_value) (v3 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_0) v2 v3) (@total_spec_call_prealloc_3 (@F.prealloc_function_proto_0) v2 v3 (@total_prealloc_function_proto_0).2 av2 av3).2

theorem domain_0711 (v2 : E .t_value) (v3 : E .t_object_loc) (v4 : E .t_string) : Safe (@F.spec_object_get_1_4 (@F.builtin_get_function_0) v2 v3 v4) ↔ v2.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_object_get_1" [(@F.builtin_get_function_0).val,v2.val,v3.val,v4.val] h.2))), (first (rest (rest (rest (inputs "spec_object_get_1" [(@F.builtin_get_function_0).val,v2.val,v3.val,v4.val] h.2)))))⟩
  · rintro ⟨av2, av4⟩
    exact safe (@F.spec_object_get_1_4 (@F.builtin_get_function_0) v2 v3 v4) (@total_spec_object_get_1_4 (@F.builtin_get_function_0) v2 v3 v4 (@total_builtin_get_function_0).2 av2 (Witness.total v3 rfl) av4).2

theorem domain_0712 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_value) : Safe (@F.spec_function_get_1_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_function_get_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2)))))), (first (rest (inputs "spec_function_get_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2))), (first (inputs "resvalue_value" [v5.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v5).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_function_get_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2)))))))))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.spec_function_get_1_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))) (@total_spec_function_get_1_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))) (Witness.total v3 rfl) av4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v5) (@total_resvalue_value_1 v5 av5).2).2).2).2

theorem domain_0713 (v3 : E .t_value) (v4 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_call_0) v3 v4) ↔ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_call_0).val,v3.val,v4.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_call_0).val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av3, av4⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_call_0) v3 v4) (@total_spec_call_prealloc_3 (@F.prealloc_function_proto_call_0) v3 v4 (@total_prealloc_function_proto_call_0).2 av3 av4).2

theorem domain_0714 (v4 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_call_0) v4 v5) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_call_0).val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_call_0).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_call_0) v4 v5) (@total_spec_call_prealloc_3 (@F.prealloc_function_proto_call_0) v4 v5 (@total_prealloc_function_proto_call_0).2 av4 av5).2

theorem domain_0715 (v4 : E .t_value) (v5 : E (.seq .t_value)) (v6 : E .t_value) (v7 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_call_0) v4 v5).val.ok = true) : Safe (@F.arguments_first_and_rest_2 v5 (@F.sym42 .t_value (.seq .t_value) v6 v7)) ↔ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "," [v6.val,v7.val] (first (rest (inputs "arguments_first_and_rest" [v5.val,(@F.sym42 .t_value (.seq .t_value) v6 v7).val] h.2))))), (first (rest (inputs "," [v6.val,v7.val] (first (rest (inputs "arguments_first_and_rest" [v5.val,(@F.sym42 .t_value (.seq .t_value) v6 v7).val] h.2))))))⟩
  · rintro ⟨av6, av7⟩
    exact safe (@F.arguments_first_and_rest_2 v5 (@F.sym42 .t_value (.seq .t_value) v6 v7)) (@total_arguments_first_and_rest_2 v5 (@F.sym42 .t_value (.seq .t_value) v6 v7) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_call_0).val,v4.val,v5.val] i3)))) (@total_sym42 .t_value (.seq .t_value) v6 v7 av6 av7).2).2

theorem domain_0716 (v6 : E .t_value) (v7 : E (.seq .t_value)) : Safe (@F.sym42 .t_value (.seq .t_value) v6 v7) ↔ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "," [v6.val,v7.val] h.2)), (first (rest (inputs "," [v6.val,v7.val] h.2)))⟩
  · rintro ⟨av6, av7⟩
    exact safe (@F.sym42 .t_value (.seq .t_value) v6 v7) (@total_sym42 .t_value (.seq .t_value) v6 v7 av6 av7).2

theorem domain_0717 (v2 : E .t_object_loc) (v3 : E .t_prim) : Safe (@F.spec_object_has_instance_1_3 (@F.builtin_has_instance_function_0) v2 (@F.value_prim_1 v3)) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "value_prim" [v3.val] (first (rest (rest (inputs "spec_object_has_instance_1" [(@F.builtin_has_instance_function_0).val,v2.val,(@F.value_prim_1 v3).val] h.2))))))
  · rintro av3
    exact safe (@F.spec_object_has_instance_1_3 (@F.builtin_has_instance_function_0) v2 (@F.value_prim_1 v3)) (@total_spec_object_has_instance_1_3 (@F.builtin_has_instance_function_0) v2 (@F.value_prim_1 v3) (@total_builtin_has_instance_function_0).2 (Witness.total v2 rfl) (@total_value_prim_1 v3 av3).2).2

theorem domain_0718 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) : Safe (@F.spec_function_has_instance_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_function_has_instance_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2))))), (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_function_has_instance_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2))))))))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_function_has_instance_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))) (@total_spec_function_has_instance_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) (Witness.total v3 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v4) (@total_resvalue_value_1 v4 av4).2).2).2).2

theorem domain_0719 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_object_loc) : Safe (@F.spec_function_has_instance_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))))) ↔ v1.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))).val] (first (rest (inputs "spec_function_has_instance_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] h.2)))))
  · rintro av1
    exact safe (@F.spec_function_has_instance_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))))) (@total_spec_function_has_instance_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))) (Witness.total v3 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)) (@total_resvalue_value_1 (@F.value_object_1 v4) (@total_value_object_1 v4 (Witness.total v4 rfl)).2).2).2).2).2

theorem domain_0720 (v0 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (i1 : v0.val.ok = true) : Safe (@F.object_proto_3 v0 v3 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "object_proto" [v0.val,v3.val,v4.val] h.2))))
  · rintro av4
    exact safe (@F.object_proto_3 v0 v3 v4) (@total_object_proto_3 v0 v3 v4 i1 (Witness.total v3 rfl) av4).2

theorem domain_0721 (v2 : E .t_object_loc) (v3 : E .t_value) : Safe (@F.spec_function_has_instance_3_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_function_has_instance_3" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_function_has_instance_3_2 v2 v3) (@total_spec_function_has_instance_3_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0722 (v2 : E .t_value) (v3 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_to_string_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_to_string_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_to_string_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_to_string_0) v2 v3) (@total_spec_call_prealloc_3 (@F.prealloc_function_proto_to_string_0) v2 v3 (@total_prealloc_function_proto_to_string_0).2 av2 av3).2

theorem domain_0723 (v2 : E .t_value) (v4 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_apply_0) v2 v4) ↔ v2.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_apply_0).val,v2.val,v4.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_apply_0).val,v2.val,v4.val] h.2))))⟩
  · rintro ⟨av2, av4⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_apply_0) v2 v4) (@total_spec_call_prealloc_3 (@F.prealloc_function_proto_apply_0) v2 v4 (@total_prealloc_function_proto_apply_0).2 av2 av4).2

theorem domain_0724 (v2 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_apply_0) v2 v5) ↔ v2.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_apply_0).val,v2.val,v5.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_apply_0).val,v2.val,v5.val] h.2))))⟩
  · rintro ⟨av2, av5⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_apply_0) v2 v5) (@total_spec_call_prealloc_3 (@F.prealloc_function_proto_apply_0) v2 v5 (@total_prealloc_function_proto_apply_0).2 av2 av5).2

theorem domain_0725 (v2 : E .t_value) (v5 : E (.seq .t_value)) (v6 : E .t_value) (v7 : E .t_value) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_apply_0) v2 v5).val.ok = true) : Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value)))) ↔ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "::" [v6.val,(@F.sym47 .t_value v7 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))).val] h.2))))), (first (inputs "::" [v7.val,(@F.nil_0 .t_value).val] (first (rest (inputs "::" [v6.val,(@F.sym47 .t_value v7 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))).val] h.2))))))))⟩
  · rintro ⟨av6, av7⟩
    exact safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value)))) (@total_arguments_from_2 v5 (@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_apply_0).val,v2.val,v5.val] i3)))) (@total_sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value)) av6 (@total_sym47 .t_value v7 (@F.nil_0 .t_value) av7 (@total_nil_0 .t_value).2).2).2).2

theorem domain_0726 (v6 : E .t_value) (v7 : E .t_value) : Safe (@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))) ↔ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "::" [v6.val,(@F.sym47 .t_value v7 (@F.nil_0 .t_value)).val] h.2)), (first (inputs "::" [v7.val,(@F.nil_0 .t_value).val] (first (rest (inputs "::" [v6.val,(@F.sym47 .t_value v7 (@F.nil_0 .t_value)).val] h.2)))))⟩
  · rintro ⟨av6, av7⟩
    exact safe (@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))) (@total_sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value)) av6 (@total_sym47 .t_value v7 (@F.nil_0 .t_value) av7 (@total_nil_0 .t_value).2).2).2

theorem domain_0727 (v7 : E .t_value) : Safe (@F.sym47 .t_value v7 (@F.nil_0 .t_value)) ↔ v7.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v7.val,(@F.nil_0 .t_value).val] h.2))
  · rintro av7
    exact safe (@F.sym47 .t_value v7 (@F.nil_0 .t_value)) (@total_sym47 .t_value v7 (@F.nil_0 .t_value) av7 (@total_nil_0 .t_value).2).2

theorem domain_0728 (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E .t_value) : Safe (@F.spec_function_proto_apply_3 v2 v3 v4) ↔ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_function_proto_apply" [v2.val,v3.val,v4.val] h.2))), (first (rest (rest (inputs "spec_function_proto_apply" [v2.val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av3, av4⟩
    exact safe (@F.spec_function_proto_apply_3 v2 v3 v4) (@total_spec_function_proto_apply_3 v2 v3 v4 (Witness.total v2 rfl) av3 av4).2

theorem domain_0729 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_object_loc) (v6 : E .t_value) : Safe (@F.spec_function_proto_apply_1_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)))) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] h.2))))))), (first (rest (inputs "spec_function_proto_apply_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] h.2))), (first (inputs "resvalue_value" [v6.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v6).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] h.2))))))))))))⟩
  · rintro ⟨av1, av4, av6⟩
    exact safe (@F.spec_function_proto_apply_1_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)))) (@total_spec_function_proto_apply_1_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))) (Witness.total v3 rfl) av4 (Witness.total v5 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v6) (@total_resvalue_value_1 v6 av6).2).2).2).2

theorem domain_0730 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_object_loc) (v6 : E .t_int) : Safe (@F.spec_function_proto_apply_2_4 v3 v4 v5 (@F.ret_2 .t_int v1 v6)) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "spec_function_proto_apply_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_int v1 v6).val] h.2))))))), (first (rest (inputs "spec_function_proto_apply_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_int v1 v6).val] h.2))), (first (rest (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "spec_function_proto_apply_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_int v1 v6).val] h.2))))))))⟩
  · rintro ⟨av1, av4, av6⟩
    exact safe (@F.spec_function_proto_apply_2_4 v3 v4 v5 (@F.ret_2 .t_int v1 v6)) (@total_spec_function_proto_apply_2_4 v3 v4 v5 (@F.ret_2 .t_int v1 v6) (Witness.total v3 rfl) av4 (Witness.total v5 rfl) (@total_ret_2 .t_int v1 v6 av1 av6).2).2

theorem domain_0731 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.spec_function_proto_apply_3_3 v3 v4 (@F.ret_2 (.seq .t_value) v1 v5)) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_function_proto_apply_3" [v3.val,v4.val,(@F.ret_2 (.seq .t_value) v1 v5).val] h.2)))))), (first (rest (inputs "spec_function_proto_apply_3" [v3.val,v4.val,(@F.ret_2 (.seq .t_value) v1 v5).val] h.2))), (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_function_proto_apply_3" [v3.val,v4.val,(@F.ret_2 (.seq .t_value) v1 v5).val] h.2)))))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.spec_function_proto_apply_3_3 v3 v4 (@F.ret_2 (.seq .t_value) v1 v5)) (@total_spec_function_proto_apply_3_3 v3 v4 (@F.ret_2 (.seq .t_value) v1 v5) (Witness.total v3 rfl) av4 (@total_ret_2 (.seq .t_value) v1 v5 av1 av5).2).2

theorem domain_0732 (v2 : E .t_value) (v4 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_bind_0) v2 v4) ↔ v2.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_bind_0).val,v2.val,v4.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_bind_0).val,v2.val,v4.val] h.2))))⟩
  · rintro ⟨av2, av4⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_bind_0) v2 v4) (@total_spec_call_prealloc_3 (@F.prealloc_function_proto_bind_0) v2 v4 (@total_prealloc_function_proto_bind_0).2 av2 av4).2

theorem domain_0733 (v2 : E .t_value) (v7 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_bind_0) v2 v7) ↔ v2.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_bind_0).val,v2.val,v7.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_bind_0).val,v2.val,v7.val] h.2))))⟩
  · rintro ⟨av2, av7⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_bind_0) v2 v7) (@total_spec_call_prealloc_3 (@F.prealloc_function_proto_bind_0) v2 v7 (@total_prealloc_function_proto_bind_0).2 av2 av7).2

theorem domain_0734 (v2 : E .t_value) (v4 : E .t_value) (v5 : E (.seq .t_value)) (v7 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_bind_0) v2 v7).val.ok = true) : Safe (@F.arguments_first_and_rest_2 v7 (@F.sym42 .t_value (.seq .t_value) v4 v5)) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "," [v4.val,v5.val] (first (rest (inputs "arguments_first_and_rest" [v7.val,(@F.sym42 .t_value (.seq .t_value) v4 v5).val] h.2))))), (first (rest (inputs "," [v4.val,v5.val] (first (rest (inputs "arguments_first_and_rest" [v7.val,(@F.sym42 .t_value (.seq .t_value) v4 v5).val] h.2))))))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.arguments_first_and_rest_2 v7 (@F.sym42 .t_value (.seq .t_value) v4 v5)) (@total_arguments_first_and_rest_2 v7 (@F.sym42 .t_value (.seq .t_value) v4 v5) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_function_proto_bind_0).val,v2.val,v7.val] i3)))) (@total_sym42 .t_value (.seq .t_value) v4 v5 av4 av5).2).2

theorem domain_0735 (v4 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.sym42 .t_value (.seq .t_value) v4 v5) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "," [v4.val,v5.val] h.2)), (first (rest (inputs "," [v4.val,v5.val] h.2)))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.sym42 .t_value (.seq .t_value) v4 v5) (@total_sym42 .t_value (.seq .t_value) v4 v5 av4 av5).2

theorem domain_0736 (v4 : E .t_object_loc) (v5 : E .t_value) (v6 : E (.seq .t_value)) : Safe (@F.spec_function_proto_bind_1_3 v4 v5 v6) ↔ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_function_proto_bind_1" [v4.val,v5.val,v6.val] h.2))), (first (rest (rest (inputs "spec_function_proto_bind_1" [v4.val,v5.val,v6.val] h.2))))⟩
  · rintro ⟨av5, av6⟩
    exact safe (@F.spec_function_proto_bind_1_3 v4 v5 v6) (@total_spec_function_proto_bind_1_3 v4 v5 v6 (Witness.total v4 rfl) av5 av6).2

theorem domain_0737 (v1 : E .t_state) (v3 : E .t_object_loc) : Safe (@F.sym42 .t_object_loc .t_state v3 v1) ↔ v1.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "," [v3.val,v1.val] h.2)))
  · rintro av1
    exact safe (@F.sym42 .t_object_loc .t_state v3 v1) (@total_sym42 .t_object_loc .t_state v3 v1 (Witness.total v3 rfl) av1).2

theorem domain_0738 (v2 : E .t_object_loc) (v3 : E .t_object_loc) (v4 : E (.seq .t_value)) : Safe (@F.spec_function_proto_bind_2_3 v2 (@F.value_object_1 v3) v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "spec_function_proto_bind_2" [v2.val,(@F.value_object_1 v3).val,v4.val] h.2))))
  · rintro av4
    exact safe (@F.spec_function_proto_bind_2_3 v2 (@F.value_object_1 v3) v4) (@total_spec_function_proto_bind_2_3 v2 (@F.value_object_1 v3) v4 (Witness.total v2 rfl) (@total_value_object_1 v3 (Witness.total v3 rfl)).2 av4).2

theorem domain_0739 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_int) : Safe (@F.spec_function_proto_bind_3_2 v3 (@F.ret_2 .t_int v1 v4)) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_function_proto_bind_3" [v3.val,(@F.ret_2 .t_int v1 v4).val] h.2))))), (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_function_proto_bind_3" [v3.val,(@F.ret_2 .t_int v1 v4).val] h.2))))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_function_proto_bind_3_2 v3 (@F.ret_2 .t_int v1 v4)) (@total_spec_function_proto_bind_3_2 v3 (@F.ret_2 .t_int v1 v4) (Witness.total v3 rfl) (@total_ret_2 .t_int v1 v4 av1 av4).2).2

theorem domain_0740 (v3 : E .t_object_loc) (v4 : E .t_int) : Safe (@F.spec_function_proto_bind_4_2 v3 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_function_proto_bind_4" [v3.val,v4.val] h.2)))
  · rintro av4
    exact safe (@F.spec_function_proto_bind_4_2 v3 v4) (@total_spec_function_proto_bind_4_2 v3 v4 (Witness.total v3 rfl) av4).2

theorem domain_0741 (v0 : E .t_state) (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_attributes) (g1 : (v5 = (F.attributes_data_intro_4 (F.JsNumber_of_int_1 v4) (F.false_0) (F.false_0) (F.false_0)))) (i1 : v0.val.ok = true) (i3 : (@F.spec_function_proto_bind_4_2 v3 v4).val.ok = true) : Safe (@F.object_set_property_5 v0 v3 (@F.lit27) v5 v1) ↔ v1.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.lit27).val,v5.val,v1.val] h.2))))))
  · rintro av1
    exact safe (@F.object_set_property_5 v0 v3 (@F.lit27) v5 v1) (by obtain ⟨w_2_0, w_2_1⟩ := shapeString (@F.lit27) (literalRep r27 (@total_lit27).2); obtain ⟨w_3_0, w_3_1⟩ := shapeAttr v5 (Stored.attrFits v5 (transfer g1 (SiteModel.Rep.clean (dataField (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.false_0) (@F.false_0) (@F.false_0)) (dataIntro (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.false_0) (@F.false_0) (@F.false_0) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) (primNumber (@F.JsNumber_of_int_1 v4) (numberOfInt v4 (Stored.integerFits v4 (first (rest (inputs "spec_function_proto_bind_4" [v3.val,v4.val] i3))))))) (@total_false_0).2 (@total_false_0).2 (@total_false_0).2))))); exact (@total_object_set_property_5 v0 v3 (@F.lit27) v5 v1 i1 (Witness.total v3 rfl) (@total_lit27).2 (transfer g1 (SiteModel.Rep.clean (dataField (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.false_0) (@F.false_0) (@F.false_0)) (dataIntro (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.false_0) (@F.false_0) (@F.false_0) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) (primNumber (@F.JsNumber_of_int_1 v4) (numberOfInt v4 (Stored.integerFits v4 (first (rest (inputs "spec_function_proto_bind_4" [v3.val,v4.val] i3))))))) (@total_false_0).2 (@total_false_0).2 (@total_false_0).2)))) av1 w_2_0 w_2_1 w_3_0 w_3_1).2)

theorem domain_0742 (v1 : E .t_state) (v3 : E .t_object_loc) (v8 : E .t_bool) : Safe (@F.spec_function_proto_bind_6_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)))))) ↔ v1.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)))).val] (first (rest (inputs "spec_function_proto_bind_6" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8))))).val] h.2))))), (first (inputs "prim_bool" [v8.val] (first (inputs "value_prim" [(@F.prim_bool_1 v8).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v8)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)))).val] (first (rest (inputs "spec_function_proto_bind_6" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8))))).val] h.2))))))))))))))⟩
  · rintro ⟨av1, av8⟩
    exact safe (@F.spec_function_proto_bind_6_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)))))) (@total_spec_function_proto_bind_6_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8))))) (Witness.total v3 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)) (@total_value_prim_1 (@F.prim_bool_1 v8) (@total_prim_bool_1 v8 av8).2).2).2).2).2).2

theorem domain_0743 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_bool) : Safe (@F.spec_function_proto_bind_7_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))))) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val] (first (rest (inputs "spec_function_proto_bind_7" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] h.2))))), (first (inputs "prim_bool" [v4.val] (first (inputs "value_prim" [(@F.prim_bool_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val] (first (rest (inputs "spec_function_proto_bind_7" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] h.2))))))))))))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_function_proto_bind_7_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))))) (@total_spec_function_proto_bind_7_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))) (Witness.total v3 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) (@total_value_prim_1 (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 av4).2).2).2).2).2).2

theorem domain_0744 (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E (.seq .t_value)) : Safe (@F.spec_call_1_4 (@F.call_after_bind_0) v2 v3 v4) ↔ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (rest (inputs "spec_call_1" [(@F.call_after_bind_0).val,v2.val,v3.val,v4.val] h.2)))), (first (rest (rest (rest (inputs "spec_call_1" [(@F.call_after_bind_0).val,v2.val,v3.val,v4.val] h.2)))))⟩
  · rintro ⟨av3, av4⟩
    exact safe (@F.spec_call_1_4 (@F.call_after_bind_0) v2 v3 v4) (@total_spec_call_1_4 (@F.call_after_bind_0) v2 v3 v4 (@total_call_after_bind_0).2 (Witness.total v2 rfl) av3 av4).2

theorem domain_0745 (v0 : E .t_state) (v2 : E .t_object_loc) (v6 : E (.seq .t_value)) (i1 : v0.val.ok = true) : Safe (@F.object_method_4 (.opt (.seq .t_value)) (@F.object_bound_args__0) v0 v2 (@F.Some_1 (.seq .t_value) v6)) ↔ v6.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "Some" [v6.val] (first (rest (rest (rest (inputs "object_method" [(@F.object_bound_args__0).val,v0.val,v2.val,(@F.Some_1 (.seq .t_value) v6).val] h.2)))))))
  · rintro av6
    exact safe (@F.object_method_4 (.opt (.seq .t_value)) (@F.object_bound_args__0) v0 v2 (@F.Some_1 (.seq .t_value) v6)) (@total_object_method_4 (.opt (.seq .t_value)) (@F.object_bound_args__0) v0 v2 (@F.Some_1 (.seq .t_value) v6) (@total_object_bound_args__0).2 i1 (Witness.total v2 rfl) (@total_Some_1 (.seq .t_value) v6 av6).2).2

theorem domain_0746 (v6 : E (.seq .t_value)) : Safe (@F.Some_1 (.seq .t_value) v6) ↔ v6.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "Some" [v6.val] h.2))
  · rintro av6
    exact safe (@F.Some_1 (.seq .t_value) v6) (@total_Some_1 (.seq .t_value) v6 av6).2

theorem domain_0747 (v0 : E .t_state) (v2 : E .t_object_loc) (v6 : E (.seq .t_value)) (v7 : E .t_value) (g1 : (holds (F.object_method_4 (F.object_bound_args__0) v0 v2 (F.Some_1 v6)))) : Safe (@F.object_method_4 (.opt .t_value) (@F.object_bound_this__0) v0 v2 (@F.Some_1 .t_value v7)) ↔ v7.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "Some" [v7.val] (first (rest (rest (rest (inputs "object_method" [(@F.object_bound_this__0).val,v0.val,v2.val,(@F.Some_1 .t_value v7).val] h.2)))))))
  · rintro av7
    exact safe (@F.object_method_4 (.opt .t_value) (@F.object_bound_this__0) v0 v2 (@F.Some_1 .t_value v7)) (@total_object_method_4 (.opt .t_value) (@F.object_bound_this__0) v0 v2 (@F.Some_1 .t_value v7) (@total_object_bound_this__0).2 (first (rest (inputs "object_method" [(@F.object_bound_args__0).val,v0.val,v2.val,(@F.Some_1 (.seq .t_value) v6).val] (positive g1)))) (Witness.total v2 rfl) (@total_Some_1 .t_value v7 av7).2).2

theorem domain_0748 (v7 : E .t_value) : Safe (@F.Some_1 .t_value v7) ↔ v7.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "Some" [v7.val] h.2))
  · rintro av7
    exact safe (@F.Some_1 .t_value v7) (@total_Some_1 .t_value v7 av7).2

theorem domain_0749 (v2 : E .t_object_loc) (v3 : E (.seq .t_value)) : Safe (@F.spec_construct_1_3 (@F.construct_after_bind_0) v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "spec_construct_1" [(@F.construct_after_bind_0).val,v2.val,v3.val] h.2))))
  · rintro av3
    exact safe (@F.spec_construct_1_3 (@F.construct_after_bind_0) v2 v3) (@total_spec_construct_1_3 (@F.construct_after_bind_0) v2 v3 (@total_construct_after_bind_0).2 (Witness.total v2 rfl) av3).2

theorem domain_0750 (v2 : E .t_object_loc) (v3 : E (.seq .t_value)) (v6 : E .t_object_loc) : Safe (@F.spec_construct_1_after_bind_3 v2 v3 v6) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_construct_1_after_bind" [v2.val,v3.val,v6.val] h.2)))
  · rintro av3
    exact safe (@F.spec_construct_1_after_bind_3 v2 v3 v6) (@total_spec_construct_1_after_bind_3 v2 v3 v6 (Witness.total v2 rfl) av3 (Witness.total v6 rfl)).2

end JsProof.JSCert.Typed.Total.Site.Arguments
