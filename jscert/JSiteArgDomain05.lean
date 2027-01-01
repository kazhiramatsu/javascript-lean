import JSiteArgDomain

namespace JsProof.JSCert.Typed.Total.Site.Arguments
open Concrete Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem domain_0751 (v0 : E .t_state) (v2 : E .t_object_loc) (v4 : E .t_construct) (v6 : E .t_object_loc) (v7 : E (.seq .t_value)) (g1 : (holds (F.object_method_4 (F.object_construct__0) v0 v6 (F.Some_1 v4)))) : Safe (@F.object_method_4 (.opt (.seq .t_value)) (@F.object_bound_args__0) v0 v2 (@F.Some_1 (.seq .t_value) v7)) ↔ v7.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "Some" [v7.val] (first (rest (rest (rest (inputs "object_method" [(@F.object_bound_args__0).val,v0.val,v2.val,(@F.Some_1 (.seq .t_value) v7).val] h.2)))))))
  · rintro av7
    exact safe (@F.object_method_4 (.opt (.seq .t_value)) (@F.object_bound_args__0) v0 v2 (@F.Some_1 (.seq .t_value) v7)) (@total_object_method_4 (.opt (.seq .t_value)) (@F.object_bound_args__0) v0 v2 (@F.Some_1 (.seq .t_value) v7) (@total_object_bound_args__0).2 (first (rest (inputs "object_method" [(@F.object_construct__0).val,v0.val,v6.val,(@F.Some_1 .t_construct v4).val] (positive g1)))) (Witness.total v2 rfl) (@total_Some_1 (.seq .t_value) v7 av7).2).2

theorem domain_0752 (v7 : E (.seq .t_value)) : Safe (@F.Some_1 (.seq .t_value) v7) ↔ v7.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "Some" [v7.val] h.2))
  · rintro av7
    exact safe (@F.Some_1 (.seq .t_value) v7) (@total_Some_1 (.seq .t_value) v7 av7).2

theorem domain_0753 (v2 : E .t_object_loc) (v3 : E (.seq .t_value)) (v4 : E .t_object_loc) : Safe (@F.spec_construct_1_after_bind_3 v2 v3 v4) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_construct_1_after_bind" [v2.val,v3.val,v4.val] h.2)))
  · rintro av3
    exact safe (@F.spec_construct_1_after_bind_3 v2 v3 v4) (@total_spec_construct_1_after_bind_3 v2 v3 v4 (Witness.total v2 rfl) av3 (Witness.total v4 rfl)).2

theorem domain_0754 (v2 : E .t_object_loc) (v3 : E .t_value) : Safe (@F.spec_object_has_instance_1_3 (@F.builtin_has_instance_after_bind_0) v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "spec_object_has_instance_1" [(@F.builtin_has_instance_after_bind_0).val,v2.val,v3.val] h.2))))
  · rintro av3
    exact safe (@F.spec_object_has_instance_1_3 (@F.builtin_has_instance_after_bind_0) v2 v3) (@total_spec_object_has_instance_1_3 (@F.builtin_has_instance_after_bind_0) v2 v3 (@total_builtin_has_instance_after_bind_0).2 (Witness.total v2 rfl) av3).2

theorem domain_0755 (v2 : E .t_object_loc) (v4 : E .t_value) : Safe (@F.spec_function_has_instance_after_bind_1_2 v2 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_function_has_instance_after_bind_1" [v2.val,v4.val] h.2)))
  · rintro av4
    exact safe (@F.spec_function_has_instance_after_bind_1_2 v2 v4) (@total_spec_function_has_instance_after_bind_1_2 v2 v4 (Witness.total v2 rfl) av4).2

theorem domain_0756 (v2 : E .t_object_loc) (v3 : E .t_value) : Safe (@F.spec_function_has_instance_after_bind_2_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_function_has_instance_after_bind_2" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_function_has_instance_after_bind_2_2 v2 v3) (@total_spec_function_has_instance_after_bind_2_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0757 (v3 : E .t_object_loc) (v4 : E .t_value) : Safe (@F.spec_function_has_instance_after_bind_2_2 v3 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_function_has_instance_after_bind_2" [v3.val,v4.val] h.2)))
  · rintro av4
    exact safe (@F.spec_function_has_instance_after_bind_2_2 v3 v4) (@total_spec_function_has_instance_after_bind_2_2 v3 v4 (Witness.total v3 rfl) av4).2

theorem domain_0758 (v2 : E .t_value) (v3 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_array_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_array_0) v2 v3) (@total_spec_call_prealloc_3 (@F.prealloc_array_0) v2 v3 (@total_prealloc_array_0).2 av2 av3).2

theorem domain_0759 (v2 : E (.seq .t_value)) : Safe (@F.spec_construct_prealloc_2 (@F.prealloc_array_0) v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_array_0).val,v2.val] h.2)))
  · rintro av2
    exact safe (@F.spec_construct_prealloc_2 (@F.prealloc_array_0) v2) (@total_spec_construct_prealloc_2 (@F.prealloc_array_0) v2 (@total_prealloc_array_0).2 av2).2

theorem domain_0760 (v3 : E .t_value) (v4 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 v5)) ↔ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "::" [v3.val,(@F.sym47 .t_value v4 v5).val] h.2)), (first (inputs "::" [v4.val,v5.val] (first (rest (inputs "::" [v3.val,(@F.sym47 .t_value v4 v5).val] h.2))))), (first (rest (inputs "::" [v4.val,v5.val] (first (rest (inputs "::" [v3.val,(@F.sym47 .t_value v4 v5).val] h.2))))))⟩
  · rintro ⟨av3, av4, av5⟩
    exact safe (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 v5)) (@total_sym47 .t_value v3 (@F.sym47 .t_value v4 v5) av3 (@total_sym47 .t_value v4 v5 av4 av5).2).2

theorem domain_0761 (v4 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.sym47 .t_value v4 v5) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "::" [v4.val,v5.val] h.2)), (first (rest (inputs "::" [v4.val,v5.val] h.2)))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.sym47 .t_value v4 v5) (@total_sym47 .t_value v4 v5 av4 av5).2

theorem domain_0762 (v3 : E (.seq .t_value)) : Safe (@F.spec_call_array_new_1_1 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_call_array_new_1" [v3.val] h.2))
  · rintro av3
    exact safe (@F.spec_call_array_new_1_1 v3) (@total_spec_call_array_new_1_1 v3 av3).2

theorem domain_0763 (v1 : E .t_state) (v6 : E .t_object_loc) : Safe (@F.sym42 .t_object_loc .t_state v6 v1) ↔ v1.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "," [v6.val,v1.val] h.2)))
  · rintro av1
    exact safe (@F.sym42 .t_object_loc .t_state v6 v1) (@total_sym42 .t_object_loc .t_state v6 v1 (Witness.total v6 rfl) av1).2

theorem domain_0764 (v3 : E .t_object_loc) (v4 : E (.seq .t_value)) : Safe (@F.spec_call_array_new_2_2 v3 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_call_array_new_2" [v3.val,v4.val] h.2)))
  · rintro av4
    exact safe (@F.spec_call_array_new_2_2 v3 v4) (@total_spec_call_array_new_2_2 v3 v4 (Witness.total v3 rfl) av4).2

theorem domain_0765 (v0 : E .t_state) (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E (.seq .t_value)) (i1 : v0.val.ok = true) (i3 : (@F.spec_call_array_new_2_2 v3 v4).val.ok = true) : Safe (@F.object_set_property_5 v0 v3 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0))) v1) ↔ v1.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0))).val,v1.val] h.2))))))
  · rintro av1
    exact safe (@F.object_set_property_5 v0 v3 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0))) v1) (by obtain ⟨w_2_0, w_2_1⟩ := shapeString (@F.lit27) (literalRep r27 (@total_lit27).2); obtain ⟨w_3_0, w_3_1⟩ := shapeAttr (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0))) (dataField (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0)) (dataIntro (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4))) (primNumber (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)) (numberOfInt (@F.length_1 .t_value v4) (widthRep v4 (first (rest (inputs "spec_call_array_new_2" [v3.val,v4.val] i3))))))) (@total_true_0).2 (@total_false_0).2 (@total_false_0).2)); exact (@total_object_set_property_5 v0 v3 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0))) v1 i1 (Witness.total v3 rfl) (@total_lit27).2 (SiteModel.Rep.clean (dataField (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0)) (dataIntro (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)))) (@F.true_0) (@F.false_0) (@F.false_0) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4))) (primNumber (@F.JsNumber_of_int_1 (@F.length_1 .t_value v4)) (numberOfInt (@F.length_1 .t_value v4) (widthRep v4 (first (rest (inputs "spec_call_array_new_2" [v3.val,v4.val] i3))))))) (@total_true_0).2 (@total_false_0).2 (@total_false_0).2))) av1 w_2_0 w_2_1 w_3_0 w_3_1).2)

theorem domain_0766 (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E (.seq .t_value)) (v6 : E .t_int) : Safe (@F.spec_call_array_new_3_3 v3 (@F.sym47 .t_value v4 v5) v6) ↔ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "::" [v4.val,v5.val] (first (rest (inputs "spec_call_array_new_3" [v3.val,(@F.sym47 .t_value v4 v5).val,v6.val] h.2))))), (first (rest (inputs "::" [v4.val,v5.val] (first (rest (inputs "spec_call_array_new_3" [v3.val,(@F.sym47 .t_value v4 v5).val,v6.val] h.2)))))), (first (rest (rest (inputs "spec_call_array_new_3" [v3.val,(@F.sym47 .t_value v4 v5).val,v6.val] h.2))))⟩
  · rintro ⟨av4, av5, av6⟩
    exact safe (@F.spec_call_array_new_3_3 v3 (@F.sym47 .t_value v4 v5) v6) (@total_spec_call_array_new_3_3 v3 (@F.sym47 .t_value v4 v5) v6 (Witness.total v3 rfl) (@total_sym47 .t_value v4 v5 av4 av5).2 av6).2

theorem domain_0767 (v0 : E .t_state) (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E (.seq .t_value)) (v6 : E .t_int) (i1 : v0.val.ok = true) (i3 : (@F.spec_call_array_new_3_3 v3 (@F.sym47 .t_value v4 v5) v6).val.ok = true) : Safe (@F.object_set_property_5 v0 v3 (@F.JsNumber_to_string_1 (@F.JsNumber_of_int_1 v6)) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0))) v1) ↔ v1.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.JsNumber_to_string_1 (@F.JsNumber_of_int_1 v6)).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0))).val,v1.val] h.2))))))
  · rintro av1
    exact safe (@F.object_set_property_5 v0 v3 (@F.JsNumber_to_string_1 (@F.JsNumber_of_int_1 v6)) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0))) v1) (by obtain ⟨w_2_0, w_2_1⟩ := shapeString (@F.JsNumber_to_string_1 (@F.JsNumber_of_int_1 v6)) (Stored.stringFits (@F.JsNumber_to_string_1 (@F.JsNumber_of_int_1 v6)) (by obtain ⟨w_0_0, w_0_1⟩ := shapeNumber (@F.JsNumber_of_int_1 v6) (numberOfInt v6 (Stored.integerFits v6 (first (rest (rest (inputs "spec_call_array_new_3" [v3.val,(@F.sym47 .t_value v4 v5).val,v6.val] i3)))))); exact (@total_JsNumber_to_string_1 (@F.JsNumber_of_int_1 v6) (SiteModel.Rep.clean (numberOfInt v6 (Stored.integerFits v6 (first (rest (rest (inputs "spec_call_array_new_3" [v3.val,(@F.sym47 .t_value v4 v5).val,v6.val] i3))))))) w_0_0 w_0_1).2)); obtain ⟨w_3_0, w_3_1⟩ := shapeAttr (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0))) (dataField (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0)) (dataIntro v4 (@F.true_0) (@F.true_0) (@F.true_0) (Stored.valueFits v4 (first (inputs "::" [v4.val,v5.val] (first (rest (inputs "spec_call_array_new_3" [v3.val,(@F.sym47 .t_value v4 v5).val,v6.val] i3)))))) (@total_true_0).2 (@total_true_0).2 (@total_true_0).2)); exact (@total_object_set_property_5 v0 v3 (@F.JsNumber_to_string_1 (@F.JsNumber_of_int_1 v6)) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0))) v1 i1 (Witness.total v3 rfl) (by obtain ⟨w_0_0, w_0_1⟩ := shapeNumber (@F.JsNumber_of_int_1 v6) (numberOfInt v6 (Stored.integerFits v6 (first (rest (rest (inputs "spec_call_array_new_3" [v3.val,(@F.sym47 .t_value v4 v5).val,v6.val] i3)))))); exact (@total_JsNumber_to_string_1 (@F.JsNumber_of_int_1 v6) (SiteModel.Rep.clean (numberOfInt v6 (Stored.integerFits v6 (first (rest (rest (inputs "spec_call_array_new_3" [v3.val,(@F.sym47 .t_value v4 v5).val,v6.val] i3))))))) w_0_0 w_0_1).2) (SiteModel.Rep.clean (dataField (@F.attributes_data_intro_4 v4 (@F.true_0) (@F.true_0) (@F.true_0)) (dataIntro v4 (@F.true_0) (@F.true_0) (@F.true_0) (Stored.valueFits v4 (first (inputs "::" [v4.val,v5.val] (first (rest (inputs "spec_call_array_new_3" [v3.val,(@F.sym47 .t_value v4 v5).val,v6.val] i3)))))) (@total_true_0).2 (@total_true_0).2 (@total_true_0).2))) av1 w_2_0 w_2_1 w_3_0 w_3_1).2)

theorem domain_0768 (v2 : E .t_object_loc) (v3 : E .t_int) : Safe (@F.spec_call_array_new_3_3 v2 (@F.nil_0 .t_value) v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "spec_call_array_new_3" [v2.val,(@F.nil_0 .t_value).val,v3.val] h.2))))
  · rintro av3
    exact safe (@F.spec_call_array_new_3_3 v2 (@F.nil_0 .t_value) v3) (@total_spec_call_array_new_3_3 v2 (@F.nil_0 .t_value) v3 (Witness.total v2 rfl) (@total_nil_0 .t_value).2 av3).2

theorem domain_0769 (v3 : E .t_value) : Safe (@F.spec_call_array_new_single_1_1 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_call_array_new_single_1" [v3.val] h.2))
  · rintro av3
    exact safe (@F.spec_call_array_new_single_1_1 v3) (@total_spec_call_array_new_single_1_1 v3 av3).2

theorem domain_0770 (v4 : E .t_object_loc) (v5 : E .t_value) : Safe (@F.spec_call_array_new_single_2_2 v4 v5) ↔ v5.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_call_array_new_single_2" [v4.val,v5.val] h.2)))
  · rintro av5
    exact safe (@F.spec_call_array_new_single_2_2 v4 v5) (@total_spec_call_array_new_single_2_2 v4 v5 (Witness.total v4 rfl) av5).2

theorem domain_0771 (v0 : E .t_state) (v1 : E .t_state) (v4 : E .t_object_loc) (v5 : E .t_value) (i1 : v0.val.ok = true) (i3 : (@F.spec_call_array_new_single_2_2 v4 v5).val.ok = true) : Safe (@F.object_set_property_5 v0 v4 (@F.lit3) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0))) v1) ↔ v1.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v4.val,(@F.lit3).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0))).val,v1.val] h.2))))))
  · rintro av1
    exact safe (@F.object_set_property_5 v0 v4 (@F.lit3) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0))) v1) (by obtain ⟨w_2_0, w_2_1⟩ := shapeString (@F.lit3) (literalRep r3 (@total_lit3).2); obtain ⟨w_3_0, w_3_1⟩ := shapeAttr (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0))) (dataField (@F.attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0)) (dataIntro v5 (@F.true_0) (@F.true_0) (@F.true_0) (Stored.valueFits v5 (first (rest (inputs "spec_call_array_new_single_2" [v4.val,v5.val] i3)))) (@total_true_0).2 (@total_true_0).2 (@total_true_0).2)); exact (@total_object_set_property_5 v0 v4 (@F.lit3) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0))) v1 i1 (Witness.total v4 rfl) (@total_lit3).2 (SiteModel.Rep.clean (dataField (@F.attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0)) (dataIntro v5 (@F.true_0) (@F.true_0) (@F.true_0) (Stored.valueFits v5 (first (rest (inputs "spec_call_array_new_single_2" [v4.val,v5.val] i3)))) (@total_true_0).2 (@total_true_0).2 (@total_true_0).2))) av1 w_2_0 w_2_1 w_3_0 w_3_1).2)

theorem domain_0772 (v0 : E .t_state) (v1 : E .t_state) (v2 : E .t_state) (v4 : E .t_object_loc) (v5 : E .t_value) (g2 : (holds (F.object_set_property_5 v0 v4 (F.lit3) (F.attributes_data_intro_4 v5 (F.true_0) (F.true_0) (F.true_0)) v1))) : Safe (@F.object_set_property_5 v1 v4 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0))) v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (rest (rest (inputs "object_set_property" [v1.val,v4.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0))).val,v2.val] h.2))))))
  · rintro av2
    exact safe (@F.object_set_property_5 v1 v4 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0))) v2) (by obtain ⟨w_2_0, w_2_1⟩ := shapeString (@F.lit27) (literalRep r27 (@total_lit27).2); obtain ⟨w_3_0, w_3_1⟩ := shapeAttr (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0))) (dataField (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0)) (dataIntro (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45))) (primNumber (@F.JsNumber_of_int_1 (@F.sym45)) (numberOfInt (@F.sym45) (oneRep)))) (@total_true_0).2 (@total_false_0).2 (@total_false_0).2)); exact (@total_object_set_property_5 v1 v4 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0))) v2 (first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v4.val,(@F.lit3).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 v5 (@F.true_0) (@F.true_0) (@F.true_0))).val,v1.val] (positive g2))))))) (Witness.total v4 rfl) (@total_lit27).2 (SiteModel.Rep.clean (dataField (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0)) (dataIntro (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45)))) (@F.true_0) (@F.false_0) (@F.false_0) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym45))) (primNumber (@F.JsNumber_of_int_1 (@F.sym45)) (numberOfInt (@F.sym45) (oneRep)))) (@total_true_0).2 (@total_false_0).2 (@total_false_0).2))) av2 w_2_0 w_2_1 w_3_0 w_3_1).2)

theorem domain_0773 (v2 : E .t_object_loc) (v3 : E .t_value) : Safe (@F.spec_call_array_new_single_2_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_call_array_new_single_2" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_call_array_new_single_2_2 v2 v3) (@total_spec_call_array_new_single_2_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0774 (v5 : E .t_number) : Safe (@F.value_prim_1 (@F.prim_number_1 v5)) ↔ v5.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prim_number" [v5.val] (first (inputs "value_prim" [(@F.prim_number_1 v5).val] h.2))))
  · rintro av5
    exact safe (@F.value_prim_1 (@F.prim_number_1 v5)) (@total_value_prim_1 (@F.prim_number_1 v5) (@total_prim_number_1 v5 av5).2).2

theorem domain_0775 (v5 : E .t_number) : Safe (@F.prim_number_1 v5) ↔ v5.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prim_number" [v5.val] h.2))
  · rintro av5
    exact safe (@F.prim_number_1 v5) (@total_prim_number_1 v5 av5).2

theorem domain_0776 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_number) (v5 : E .t_int) : Safe (@F.spec_call_array_new_single_3_3 v3 v4 (@F.ret_2 .t_int v1 v5)) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_call_array_new_single_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] h.2)))))), (first (rest (inputs "spec_call_array_new_single_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] h.2))), (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_call_array_new_single_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] h.2)))))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.spec_call_array_new_single_3_3 v3 v4 (@F.ret_2 .t_int v1 v5)) (@total_spec_call_array_new_single_3_3 v3 v4 (@F.ret_2 .t_int v1 v5) (Witness.total v3 rfl) av4 (@total_ret_2 .t_int v1 v5 av1 av5).2).2

theorem domain_0777 (v3 : E .t_object_loc) (v4 : E .t_int) : Safe (@F.spec_call_array_new_single_4_2 v3 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_call_array_new_single_4" [v3.val,v4.val] h.2)))
  · rintro av4
    exact safe (@F.spec_call_array_new_single_4_2 v3 v4) (@total_spec_call_array_new_single_4_2 v3 v4 (Witness.total v3 rfl) av4).2

theorem domain_0778 (v0 : E .t_state) (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_int) (i1 : v0.val.ok = true) (i3 : (@F.spec_call_array_new_single_4_2 v3 v4).val.ok = true) : Safe (@F.object_set_property_5 v0 v3 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0))) v1) ↔ v1.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0))).val,v1.val] h.2))))))
  · rintro av1
    exact safe (@F.object_set_property_5 v0 v3 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0))) v1) (by obtain ⟨w_2_0, w_2_1⟩ := shapeString (@F.lit27) (literalRep r27 (@total_lit27).2); obtain ⟨w_3_0, w_3_1⟩ := shapeAttr (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0))) (dataField (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0)) (dataIntro (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) (primNumber (@F.JsNumber_of_int_1 v4) (numberOfInt v4 (Stored.integerFits v4 (first (rest (inputs "spec_call_array_new_single_4" [v3.val,v4.val] i3))))))) (@total_true_0).2 (@total_false_0).2 (@total_false_0).2)); exact (@total_object_set_property_5 v0 v3 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0))) v1 i1 (Witness.total v3 rfl) (@total_lit27).2 (SiteModel.Rep.clean (dataField (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0)) (dataIntro (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.true_0) (@F.false_0) (@F.false_0) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) (primNumber (@F.JsNumber_of_int_1 v4) (numberOfInt v4 (Stored.integerFits v4 (first (rest (inputs "spec_call_array_new_single_4" [v3.val,v4.val] i3))))))) (@total_true_0).2 (@total_false_0).2 (@total_false_0).2))) av1 w_2_0 w_2_1 w_3_0 w_3_1).2)

theorem domain_0779 (v2 : E .t_value) (v4 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_array_is_array_0) v2 v4) ↔ v2.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_is_array_0).val,v2.val,v4.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_is_array_0).val,v2.val,v4.val] h.2))))⟩
  · rintro ⟨av2, av4⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_array_is_array_0) v2 v4) (@total_spec_call_prealloc_3 (@F.prealloc_array_is_array_0) v2 v4 (@total_prealloc_array_is_array_0).2 av2 av4).2

theorem domain_0780 (v2 : E .t_value) (v4 : E (.seq .t_value)) (v5 : E .t_value) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_array_is_array_0) v2 v4).val.ok = true) : Safe (@F.arguments_from_2 v4 (@F.sym47 .t_value v5 (@F.nil_0 .t_value))) ↔ v5.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v5.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v4.val,(@F.sym47 .t_value v5 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av5
    exact safe (@F.arguments_from_2 v4 (@F.sym47 .t_value v5 (@F.nil_0 .t_value))) (@total_arguments_from_2 v4 (@F.sym47 .t_value v5 (@F.nil_0 .t_value)) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_is_array_0).val,v2.val,v4.val] i3)))) (@total_sym47 .t_value v5 (@F.nil_0 .t_value) av5 (@total_nil_0 .t_value).2).2).2

theorem domain_0781 (v5 : E .t_value) : Safe (@F.sym47 .t_value v5 (@F.nil_0 .t_value)) ↔ v5.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v5.val,(@F.nil_0 .t_value).val] h.2))
  · rintro av5
    exact safe (@F.sym47 .t_value v5 (@F.nil_0 .t_value)) (@total_sym47 .t_value v5 (@F.nil_0 .t_value) av5 (@total_nil_0 .t_value).2).2

theorem domain_0782 (v2 : E .t_value) : Safe (@F.spec_call_array_is_array_1_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_call_array_is_array_1" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_call_array_is_array_1_1 v2) (@total_spec_call_array_is_array_1_1 v2 av2).2

theorem domain_0783 (v0 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) (i1 : v0.val.ok = true) : Safe (@F.object_method_4 .t_string (@F.object_class__0) v0 v3 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (rest (inputs "object_method" [(@F.object_class__0).val,v0.val,v3.val,v4.val] h.2)))))
  · rintro av4
    exact safe (@F.object_method_4 .t_string (@F.object_class__0) v0 v3 v4) (@total_object_method_4 .t_string (@F.object_class__0) v0 v3 v4 (@total_object_class__0).2 i1 (Witness.total v3 rfl) av4).2

theorem domain_0784 (v2 : E .t_string) : Safe (@F.spec_call_array_is_array_2_3_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_call_array_is_array_2_3" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_call_array_is_array_2_3_1 v2) (@total_spec_call_array_is_array_2_3_1 v2 av2).2

theorem domain_0785 (v2 : E .t_value) (v3 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_array_proto_to_string_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_to_string_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_to_string_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_array_proto_to_string_0) v2 v3) (@total_spec_call_prealloc_3 (@F.prealloc_array_proto_to_string_0) v2 v3 (@total_prealloc_array_proto_to_string_0).2 av2 av3).2

theorem domain_0786 (v1 : E .t_state) (v3 : E .t_object_loc) : Safe (@F.spec_call_array_proto_to_string_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))) ↔ v1.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_to_string" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] h.2))))
  · rintro av1
    exact safe (@F.spec_call_array_proto_to_string_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))) (@total_spec_call_array_proto_to_string_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2).2

theorem domain_0787 (v1 : E .t_state) (v3 : E .t_object_loc) (v5 : E .t_value) : Safe (@F.spec_call_array_proto_to_string_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))) ↔ v1.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (inputs "spec_call_array_proto_to_string_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2))))), (first (inputs "resvalue_value" [v5.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v5).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (inputs "spec_call_array_proto_to_string_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2))))))))))⟩
  · rintro ⟨av1, av5⟩
    exact safe (@F.spec_call_array_proto_to_string_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))) (@total_spec_call_array_proto_to_string_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))) (Witness.total v3 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v5) (@total_resvalue_value_1 v5 av5).2).2).2).2

theorem domain_0788 (v2 : E .t_value) (v3 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_array_proto_join_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_join_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_join_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_array_proto_join_0) v2 v3) (@total_spec_call_prealloc_3 (@F.prealloc_array_proto_join_0) v2 v3 (@total_prealloc_array_proto_join_0).2 av2 av3).2

theorem domain_0789 (v1 : E .t_state) (v3 : E .t_object_loc) (v6 : E (.seq .t_value)) : Safe (@F.spec_call_array_proto_join_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v6) ↔ v1.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_join" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v6.val] h.2)))), (first (rest (inputs "spec_call_array_proto_join" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v6.val] h.2)))⟩
  · rintro ⟨av1, av6⟩
    exact safe (@F.spec_call_array_proto_join_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v6) (@total_spec_call_array_proto_join_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v6 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2 av6).2

theorem domain_0790 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (v7 : E (.seq .t_value)) : Safe (@F.spec_call_array_proto_join_1_3 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v7) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val] h.2))))), (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_join_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val] h.2)))))))))), (first (rest (rest (inputs "spec_call_array_proto_join_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v7.val] h.2))))⟩
  · rintro ⟨av1, av4, av7⟩
    exact safe (@F.spec_call_array_proto_join_1_3 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v7) (@total_spec_call_array_proto_join_1_3 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v7 (Witness.total v3 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v4) (@total_resvalue_value_1 v4 av4).2).2).2 av7).2

theorem domain_0791 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_int) (v6 : E (.seq .t_value)) : Safe (@F.spec_call_array_proto_join_2_3 v3 (@F.ret_2 .t_int v1 v4) v6) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_join_2" [v3.val,(@F.ret_2 .t_int v1 v4).val,v6.val] h.2))))), (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_join_2" [v3.val,(@F.ret_2 .t_int v1 v4).val,v6.val] h.2)))))), (first (rest (rest (inputs "spec_call_array_proto_join_2" [v3.val,(@F.ret_2 .t_int v1 v4).val,v6.val] h.2))))⟩
  · rintro ⟨av1, av4, av6⟩
    exact safe (@F.spec_call_array_proto_join_2_3 v3 (@F.ret_2 .t_int v1 v4) v6) (@total_spec_call_array_proto_join_2_3 v3 (@F.ret_2 .t_int v1 v4) v6 (Witness.total v3 rfl) (@total_ret_2 .t_int v1 v4 av1 av4).2 av6).2

theorem domain_0792 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_int) (v6 : E (.seq .t_value)) (v7 : E .t_value) (i3 : (@F.spec_call_array_proto_join_2_3 v3 (@F.ret_2 .t_int v1 v4) v6).val.ok = true) : Safe (@F.arguments_from_2 v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))) ↔ v7.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v7.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v7 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av7
    exact safe (@F.arguments_from_2 v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))) (@total_arguments_from_2 v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value)) (first (rest (rest (inputs "spec_call_array_proto_join_2" [v3.val,(@F.ret_2 .t_int v1 v4).val,v6.val] i3)))) (@total_sym47 .t_value v7 (@F.nil_0 .t_value) av7 (@total_nil_0 .t_value).2).2).2

theorem domain_0793 (v3 : E .t_object_loc) (v4 : E .t_int) (v7 : E .t_value) : Safe (@F.spec_call_array_proto_join_3_3 v3 v4 v7) ↔ v4.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_array_proto_join_3" [v3.val,v4.val,v7.val] h.2))), (first (rest (rest (inputs "spec_call_array_proto_join_3" [v3.val,v4.val,v7.val] h.2))))⟩
  · rintro ⟨av4, av7⟩
    exact safe (@F.spec_call_array_proto_join_3_3 v3 v4 v7) (@total_spec_call_array_proto_join_3_3 v3 v4 v7 (Witness.total v3 rfl) av4 av7).2

theorem domain_0794 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_string) : Safe (@F.spec_call_array_proto_join_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] h.2)))))), (first (rest (inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] h.2))), (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_array_proto_join_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] h.2)))))))))))))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.spec_call_array_proto_join_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))) (@total_spec_call_array_proto_join_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))) (Witness.total v3 rfl) av4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)) (@total_value_prim_1 (@F.prim_string_1 v5) (@total_prim_string_1 v5 av5).2).2).2).2).2).2

theorem domain_0795 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_string) (v6 : E .t_string) : Safe (@F.spec_call_array_proto_join_5_4 v3 v4 v5 (@F.ret_2 .t_string v1 v6)) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "spec_call_array_proto_join_5" [v3.val,v4.val,v5.val,(@F.ret_2 .t_string v1 v6).val] h.2))))))), (first (rest (inputs "spec_call_array_proto_join_5" [v3.val,v4.val,v5.val,(@F.ret_2 .t_string v1 v6).val] h.2))), (first (rest (rest (inputs "spec_call_array_proto_join_5" [v3.val,v4.val,v5.val,(@F.ret_2 .t_string v1 v6).val] h.2)))), (first (rest (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "spec_call_array_proto_join_5" [v3.val,v4.val,v5.val,(@F.ret_2 .t_string v1 v6).val] h.2))))))))⟩
  · rintro ⟨av1, av4, av5, av6⟩
    exact safe (@F.spec_call_array_proto_join_5_4 v3 v4 v5 (@F.ret_2 .t_string v1 v6)) (@total_spec_call_array_proto_join_5_4 v3 v4 v5 (@F.ret_2 .t_string v1 v6) (Witness.total v3 rfl) av4 av5 (@total_ret_2 .t_string v1 v6 av1 av6).2).2

theorem domain_0796 (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_int) (v5 : E .t_string) (v6 : E .t_string) : Safe (@F.spec_call_array_proto_join_elements_5 v2 v3 v4 v5 v6) ↔ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_array_proto_join_elements" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))), (first (rest (rest (inputs "spec_call_array_proto_join_elements" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2)))), (first (rest (rest (rest (inputs "spec_call_array_proto_join_elements" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))), (first (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))))⟩
  · rintro ⟨av3, av4, av5, av6⟩
    exact safe (@F.spec_call_array_proto_join_elements_5 v2 v3 v4 v5 v6) (@total_spec_call_array_proto_join_elements_5 v2 v3 v4 v5 v6 (Witness.total v2 rfl) av3 av4 av5 av6).2

theorem domain_0797 (v2 : E .t_object_loc) (v3 : E .t_int) (v4 : E .t_int) (v5 : E .t_string) (v6 : E .t_string) : Safe (@F.spec_call_array_proto_join_elements_1_5 v2 v3 v4 v5 v6) ↔ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_array_proto_join_elements_1" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))), (first (rest (rest (inputs "spec_call_array_proto_join_elements_1" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2)))), (first (rest (rest (rest (inputs "spec_call_array_proto_join_elements_1" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))), (first (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements_1" [v2.val,v3.val,v4.val,v5.val,v6.val] h.2))))))⟩
  · rintro ⟨av3, av4, av5, av6⟩
    exact safe (@F.spec_call_array_proto_join_elements_1_5 v2 v3 v4 v5 v6) (@total_spec_call_array_proto_join_elements_1_5 v2 v3 v4 v5 v6 (Witness.total v2 rfl) av3 av4 av5 av6).2

theorem domain_0798 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_int) (v5 : E .t_int) (v6 : E .t_string) (v7 : E .t_string) (v8 : E .t_string) : Safe (@F.spec_call_array_proto_join_elements_2_6 v3 v4 v5 v6 v7 (@F.ret_2 .t_string v1 v8)) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v8.val] (first (rest (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] h.2))))))))), (first (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] h.2))), (first (rest (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] h.2)))), (first (rest (rest (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] h.2))))), (first (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] h.2)))))), (first (rest (inputs "ret" [v1.val,v8.val] (first (rest (rest (rest (rest (rest (inputs "spec_call_array_proto_join_elements_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_string v1 v8).val] h.2))))))))))⟩
  · rintro ⟨av1, av4, av5, av6, av7, av8⟩
    exact safe (@F.spec_call_array_proto_join_elements_2_6 v3 v4 v5 v6 v7 (@F.ret_2 .t_string v1 v8)) (@total_spec_call_array_proto_join_elements_2_6 v3 v4 v5 v6 v7 (@F.ret_2 .t_string v1 v8) (Witness.total v3 rfl) av4 av5 av6 av7 (@total_ret_2 .t_string v1 v8 av1 av8).2).2

theorem domain_0799 (v2 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_array_proto_pop_0) v2 v5) ↔ v2.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_pop_0).val,v2.val,v5.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_pop_0).val,v2.val,v5.val] h.2))))⟩
  · rintro ⟨av2, av5⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_array_proto_pop_0) v2 v5) (@total_spec_call_prealloc_3 (@F.prealloc_array_proto_pop_0) v2 v5 (@total_prealloc_array_proto_pop_0).2 av2 av5).2

theorem domain_0800 (v1 : E .t_state) (v3 : E .t_object_loc) : Safe (@F.spec_call_array_proto_pop_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))) ↔ v1.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_pop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] h.2))))
  · rintro av1
    exact safe (@F.spec_call_array_proto_pop_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))) (@total_spec_call_array_proto_pop_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2).2

theorem domain_0801 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) : Safe (@F.spec_call_array_proto_pop_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_pop_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2))))), (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_array_proto_pop_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2))))))))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_call_array_proto_pop_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))) (@total_spec_call_array_proto_pop_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) (Witness.total v3 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v4) (@total_resvalue_value_1 v4 av4).2).2).2).2

theorem domain_0802 (v1 : E .t_state) (v3 : E .t_object_loc) : Safe (@F.spec_call_array_proto_pop_3_2 v3 (@F.ret_2 .t_int v1 (show E .t_int from (F.sym44)))) ↔ v1.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "ret" [v1.val,(show E .t_int from (F.sym44)).val] (first (rest (inputs "spec_call_array_proto_pop_3" [v3.val,(@F.ret_2 .t_int v1 (show E .t_int from (F.sym44))).val] h.2)))))
  · rintro av1
    exact safe (@F.spec_call_array_proto_pop_3_2 v3 (@F.ret_2 .t_int v1 (show E .t_int from (F.sym44)))) (@total_spec_call_array_proto_pop_3_2 v3 (@F.ret_2 .t_int v1 (show E .t_int from (F.sym44))) (Witness.total v3 rfl) (@total_ret_2 .t_int v1 (show E .t_int from (F.sym44)) av1 (@total_sym44).2).2).2

theorem domain_0803 (v1 : E .t_state) (v3 : E .t_res) : Safe (@F.spec_call_array_proto_pop_3_empty_2_1 (@F.out_ter_2 v1 v3)) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,v3.val] (first (inputs "spec_call_array_proto_pop_3_empty_2" [(@F.out_ter_2 v1 v3).val] h.2)))), (first (rest (inputs "out_ter" [v1.val,v3.val] (first (inputs "spec_call_array_proto_pop_3_empty_2" [(@F.out_ter_2 v1 v3).val] h.2)))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.spec_call_array_proto_pop_3_empty_2_1 (@F.out_ter_2 v1 v3)) (@total_spec_call_array_proto_pop_3_empty_2_1 (@F.out_ter_2 v1 v3) (@total_out_ter_2 v1 v3 av1 av3).2).2

theorem domain_0804 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_int) : Safe (@F.spec_call_array_proto_pop_3_2 v3 (@F.ret_2 .t_int v1 v4)) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_pop_3" [v3.val,(@F.ret_2 .t_int v1 v4).val] h.2))))), (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_pop_3" [v3.val,(@F.ret_2 .t_int v1 v4).val] h.2))))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_call_array_proto_pop_3_2 v3 (@F.ret_2 .t_int v1 v4)) (@total_spec_call_array_proto_pop_3_2 v3 (@F.ret_2 .t_int v1 v4) (Witness.total v3 rfl) (@total_ret_2 .t_int v1 v4 av1 av4).2).2

theorem domain_0805 (v2 : E .t_object_loc) (v3 : E .t_int) : Safe (@F.spec_call_array_proto_pop_3_nonempty_1_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_1" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_call_array_proto_pop_3_nonempty_1_2 v2 v3) (@total_spec_call_array_proto_pop_3_nonempty_1_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0806 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) : Safe (@F.spec_call_array_proto_pop_3_nonempty_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2))))), (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2))))))))))))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_call_array_proto_pop_3_nonempty_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))) (@total_spec_call_array_proto_pop_3_nonempty_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) (Witness.total v3 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 av4).2).2).2).2).2).2

theorem domain_0807 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_value) : Safe (@F.spec_call_array_proto_pop_3_nonempty_3_3 v3 (@F.value_prim_1 (@F.prim_string_1 v4)) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2)))))), (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2))))))), (first (inputs "resvalue_value" [v5.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v5).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2)))))))))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.spec_call_array_proto_pop_3_nonempty_3_3 v3 (@F.value_prim_1 (@F.prim_string_1 v4)) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))) (@total_spec_call_array_proto_pop_3_nonempty_3_3 v3 (@F.value_prim_1 (@F.prim_string_1 v4)) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))) (Witness.total v3 rfl) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 av4).2).2 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v5) (@total_resvalue_value_1 v5 av5).2).2).2).2

theorem domain_0808 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E .t_value) (v8 : E .t_res) : Safe (@F.spec_call_array_proto_pop_3_nonempty_4_4 v3 v4 v5 (@F.out_ter_2 v1 v8)) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,v8.val] (first (rest (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_4" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 v8).val] h.2))))))), (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_4" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 v8).val] h.2))), (first (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_4" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 v8).val] h.2)))), (first (rest (inputs "out_ter" [v1.val,v8.val] (first (rest (rest (rest (inputs "spec_call_array_proto_pop_3_nonempty_4" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 v8).val] h.2))))))))⟩
  · rintro ⟨av1, av4, av5, av8⟩
    exact safe (@F.spec_call_array_proto_pop_3_nonempty_4_4 v3 v4 v5 (@F.out_ter_2 v1 v8)) (@total_spec_call_array_proto_pop_3_nonempty_4_4 v3 v4 v5 (@F.out_ter_2 v1 v8) (Witness.total v3 rfl) av4 av5 (@total_out_ter_2 v1 v8 av1 av8).2).2

theorem domain_0809 (v1 : E .t_state) (v3 : E .t_value) (v4 : E .t_res) : Safe (@F.spec_call_array_proto_pop_3_nonempty_5_2 v3 (@F.out_ter_2 v1 v4)) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_5" [v3.val,(@F.out_ter_2 v1 v4).val] h.2))))), (first (inputs "spec_call_array_proto_pop_3_nonempty_5" [v3.val,(@F.out_ter_2 v1 v4).val] h.2)), (first (rest (inputs "out_ter" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_pop_3_nonempty_5" [v3.val,(@F.out_ter_2 v1 v4).val] h.2))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.spec_call_array_proto_pop_3_nonempty_5_2 v3 (@F.out_ter_2 v1 v4)) (@total_spec_call_array_proto_pop_3_nonempty_5_2 v3 (@F.out_ter_2 v1 v4) av3 (@total_out_ter_2 v1 v4 av1 av4).2).2

theorem domain_0810 (v2 : E .t_value) (v3 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_array_proto_push_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_push_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_array_proto_push_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_array_proto_push_0) v2 v3) (@total_spec_call_prealloc_3 (@F.prealloc_array_proto_push_0) v2 v3 (@total_prealloc_array_proto_push_0).2 av2 av3).2

theorem domain_0811 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E (.seq .t_value)) : Safe (@F.spec_call_array_proto_push_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_array_proto_push_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] h.2)))), (first (rest (inputs "spec_call_array_proto_push_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] h.2)))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_call_array_proto_push_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4) (@total_spec_call_array_proto_push_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2 av4).2

theorem domain_0812 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E (.seq .t_value)) (v5 : E .t_value) : Safe (@F.spec_call_array_proto_push_2_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_push_2" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2)))))), (first (rest (inputs "spec_call_array_proto_push_2" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2))), (first (inputs "resvalue_value" [v5.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v5).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_array_proto_push_2" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2)))))))))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.spec_call_array_proto_push_2_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))) (@total_spec_call_array_proto_push_2_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))) (Witness.total v3 rfl) av4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v5) (@total_resvalue_value_1 v5 av5).2).2).2).2

theorem domain_0813 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E (.seq .t_value)) (v5 : E .t_int) : Safe (@F.spec_call_array_proto_push_3_3 v3 v4 (@F.ret_2 .t_int v1 v5)) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_call_array_proto_push_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] h.2)))))), (first (rest (inputs "spec_call_array_proto_push_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] h.2))), (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_call_array_proto_push_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] h.2)))))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.spec_call_array_proto_push_3_3 v3 v4 (@F.ret_2 .t_int v1 v5)) (@total_spec_call_array_proto_push_3_3 v3 v4 (@F.ret_2 .t_int v1 v5) (Witness.total v3 rfl) av4 (@total_ret_2 .t_int v1 v5 av1 av5).2).2

theorem domain_0814 (v2 : E .t_object_loc) (v3 : E .t_int) : Safe (@F.spec_call_array_proto_push_4_3 v2 (@F.nil_0 .t_value) v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "spec_call_array_proto_push_4" [v2.val,(@F.nil_0 .t_value).val,v3.val] h.2))))
  · rintro av3
    exact safe (@F.spec_call_array_proto_push_4_3 v2 (@F.nil_0 .t_value) v3) (@total_spec_call_array_proto_push_4_3 v2 (@F.nil_0 .t_value) v3 (Witness.total v2 rfl) (@total_nil_0 .t_value).2 av3).2

theorem domain_0815 (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E (.seq .t_value)) (v5 : E .t_int) : Safe (@F.spec_call_array_proto_push_4_3 v2 (@F.sym47 .t_value v3 v4) v5) ↔ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "::" [v3.val,v4.val] (first (rest (inputs "spec_call_array_proto_push_4" [v2.val,(@F.sym47 .t_value v3 v4).val,v5.val] h.2))))), (first (rest (inputs "::" [v3.val,v4.val] (first (rest (inputs "spec_call_array_proto_push_4" [v2.val,(@F.sym47 .t_value v3 v4).val,v5.val] h.2)))))), (first (rest (rest (inputs "spec_call_array_proto_push_4" [v2.val,(@F.sym47 .t_value v3 v4).val,v5.val] h.2))))⟩
  · rintro ⟨av3, av4, av5⟩
    exact safe (@F.spec_call_array_proto_push_4_3 v2 (@F.sym47 .t_value v3 v4) v5) (@total_spec_call_array_proto_push_4_3 v2 (@F.sym47 .t_value v3 v4) v5 (Witness.total v2 rfl) (@total_sym47 .t_value v3 v4 av3 av4).2 av5).2

theorem domain_0816 (v2 : E .t_object_loc) (v3 : E .t_value) (v4 : E (.seq .t_value)) (v5 : E .t_int) : Safe (@F.spec_call_array_proto_push_4_nonempty_1_4 v2 v4 v5 v3) ↔ v3.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_1" [v2.val,v4.val,v5.val,v3.val] h.2))))), (first (rest (inputs "spec_call_array_proto_push_4_nonempty_1" [v2.val,v4.val,v5.val,v3.val] h.2))), (first (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_1" [v2.val,v4.val,v5.val,v3.val] h.2))))⟩
  · rintro ⟨av3, av4, av5⟩
    exact safe (@F.spec_call_array_proto_push_4_nonempty_1_4 v2 v4 v5 v3) (@total_spec_call_array_proto_push_4_nonempty_1_4 v2 v4 v5 v3 (Witness.total v2 rfl) av4 av5 av3).2

theorem domain_0817 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_value) (v6 : E (.seq .t_value)) (v7 : E .t_int) : Safe (@F.spec_call_array_proto_push_4_nonempty_2_5 v3 v6 v7 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v7.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2)))))))), (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2))))))))))))))))), (first (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2))))), (first (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2))), (first (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2))))⟩
  · rintro ⟨av1, av4, av5, av6, av7⟩
    exact safe (@F.spec_call_array_proto_push_4_nonempty_2_5 v3 v6 v7 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))) (@total_spec_call_array_proto_push_4_nonempty_2_5 v3 v6 v7 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) (Witness.total v3 rfl) av6 av7 av5 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 av4).2).2).2).2).2).2

theorem domain_0818 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) (v5 : E (.seq .t_value)) (v6 : E .t_int) (v8 : E .t_res) : Safe (@F.spec_call_array_proto_push_4_nonempty_3_5 v3 v5 v6 v4 (@F.out_ter_2 v1 v8)) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true ∧ v6.val.ok = true ∧ v8.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,v8.val] (first (rest (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_3" [v3.val,v5.val,v6.val,v4.val,(@F.out_ter_2 v1 v8).val] h.2)))))))), (first (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_3" [v3.val,v5.val,v6.val,v4.val,(@F.out_ter_2 v1 v8).val] h.2))))), (first (rest (inputs "spec_call_array_proto_push_4_nonempty_3" [v3.val,v5.val,v6.val,v4.val,(@F.out_ter_2 v1 v8).val] h.2))), (first (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_3" [v3.val,v5.val,v6.val,v4.val,(@F.out_ter_2 v1 v8).val] h.2)))), (first (rest (inputs "out_ter" [v1.val,v8.val] (first (rest (rest (rest (rest (inputs "spec_call_array_proto_push_4_nonempty_3" [v3.val,v5.val,v6.val,v4.val,(@F.out_ter_2 v1 v8).val] h.2)))))))))⟩
  · rintro ⟨av1, av4, av5, av6, av8⟩
    exact safe (@F.spec_call_array_proto_push_4_nonempty_3_5 v3 v5 v6 v4 (@F.out_ter_2 v1 v8)) (@total_spec_call_array_proto_push_4_nonempty_3_5 v3 v5 v6 v4 (@F.out_ter_2 v1 v8) (Witness.total v3 rfl) av5 av6 av4 (@total_out_ter_2 v1 v8 av1 av8).2).2

theorem domain_0819 (v2 : E .t_object_loc) (v3 : E .t_value) : Safe (@F.spec_call_array_proto_push_5_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_call_array_proto_push_5" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_call_array_proto_push_5_2 v2 v3) (@total_spec_call_array_proto_push_5_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0820 (v1 : E .t_state) (v3 : E .t_value) (v4 : E .t_res) : Safe (@F.spec_call_array_proto_push_6_2 v3 (@F.out_ter_2 v1 v4)) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_push_6" [v3.val,(@F.out_ter_2 v1 v4).val] h.2))))), (first (inputs "spec_call_array_proto_push_6" [v3.val,(@F.out_ter_2 v1 v4).val] h.2)), (first (rest (inputs "out_ter" [v1.val,v4.val] (first (rest (inputs "spec_call_array_proto_push_6" [v3.val,(@F.out_ter_2 v1 v4).val] h.2))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.spec_call_array_proto_push_6_2 v3 (@F.out_ter_2 v1 v4)) (@total_spec_call_array_proto_push_6_2 v3 (@F.out_ter_2 v1 v4) av3 (@total_out_ter_2 v1 v4 av1 av4).2).2

theorem domain_0821 (v2 : E (.seq .t_value)) (v6 : E .t_value) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_string_0) v6 v2) ↔ v2.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_string_0).val,v6.val,v2.val] h.2)))), (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_string_0).val,v6.val,v2.val] h.2)))⟩
  · rintro ⟨av2, av6⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_string_0) v6 v2) (@total_spec_call_prealloc_3 (@F.prealloc_string_0) v6 v2 (@total_prealloc_string_0).2 av6 av2).2

theorem domain_0822 (v2 : E (.seq .t_value)) (v5 : E .t_value) (v6 : E .t_value) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_string_0) v6 v2).val.ok = true) : Safe (@F.arguments_from_2 v2 (@F.sym47 .t_value v5 (@F.nil_0 .t_value))) ↔ v5.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v5.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v2.val,(@F.sym47 .t_value v5 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av5
    exact safe (@F.arguments_from_2 v2 (@F.sym47 .t_value v5 (@F.nil_0 .t_value))) (@total_arguments_from_2 v2 (@F.sym47 .t_value v5 (@F.nil_0 .t_value)) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_string_0).val,v6.val,v2.val] i3)))) (@total_sym47 .t_value v5 (@F.nil_0 .t_value) av5 (@total_nil_0 .t_value).2).2).2

theorem domain_0823 (v1 : E .t_state) (v3 : E .t_string) : Safe (@F.spec_call_string_non_empty_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))).val] (first (inputs "spec_call_string_non_empty" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))))).val] h.2)))), (first (inputs "prim_string" [v3.val] (first (inputs "value_prim" [(@F.prim_string_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))).val] (first (inputs "spec_call_string_non_empty" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))))).val] h.2)))))))))))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.spec_call_string_non_empty_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))))) (@total_spec_call_string_non_empty_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)) (@total_value_prim_1 (@F.prim_string_1 v3) (@total_prim_string_1 v3 av3).2).2).2).2).2).2

theorem domain_0824 (v2 : E .t_value) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_string_0) v2 (@F.nil_0 .t_value)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_string_0).val,v2.val,(@F.nil_0 .t_value).val] h.2)))
  · rintro av2
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_string_0) v2 (@F.nil_0 .t_value)) (@total_spec_call_prealloc_3 (@F.prealloc_string_0) v2 (@F.nil_0 .t_value) (@total_prealloc_string_0).2 av2 (@total_nil_0 .t_value).2).2

theorem domain_0825 (v3 : E (.seq .t_value)) : Safe (@F.spec_construct_prealloc_2 (@F.prealloc_string_0) v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_string_0).val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_construct_prealloc_2 (@F.prealloc_string_0) v3) (@total_spec_construct_prealloc_2 (@F.prealloc_string_0) v3 (@total_prealloc_string_0).2 av3).2

theorem domain_0826 (v2 : E .t_value) (v3 : E (.seq .t_value)) (i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_string_0) v3).val.ok = true) : Safe (@F.arguments_from_2 v3 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v3.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av2
    exact safe (@F.arguments_from_2 v3 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) (@total_arguments_from_2 v3 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_string_0).val,v3.val] i3))) (@total_sym47 .t_value v2 (@F.nil_0 .t_value) av2 (@total_nil_0 .t_value).2).2).2

theorem domain_0827 (v2 : E .t_value) : Safe (@F.spec_construct_string_1_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_construct_string_1" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_construct_string_1_1 v2) (@total_spec_construct_string_1_1 v2 av2).2

theorem domain_0828 (v1 : E .t_state) (v6 : E .t_string) : Safe (@F.spec_construct_string_2_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))))) ↔ v1.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (inputs "spec_construct_string_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] h.2)))), (first (inputs "prim_string" [v6.val] (first (inputs "value_prim" [(@F.prim_string_1 v6).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v6)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (inputs "spec_construct_string_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] h.2)))))))))))))⟩
  · rintro ⟨av1, av6⟩
    exact safe (@F.spec_construct_string_2_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))))) (@total_spec_construct_string_2_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)) (@total_value_prim_1 (@F.prim_string_1 v6) (@total_prim_string_1 v6 av6).2).2).2).2).2).2

theorem domain_0829 (v7 : E .t_object) : Safe (@F.object_proto__1 v7) ↔ v7.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "object_proto_" [v7.val] h.2))
  · rintro av7
    exact safe (@F.object_proto__1 v7) (Stored.readPrototype v7 av7).2

theorem domain_0830 (v2 : E .t_state) (v5 : E .t_object_loc) : Safe (@F.sym42 .t_object_loc .t_state v5 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "," [v5.val,v2.val] h.2)))
  · rintro av2
    exact safe (@F.sym42 .t_object_loc .t_state v5 v2) (@total_sym42 .t_object_loc .t_state v5 v2 (Witness.total v5 rfl) av2).2

theorem domain_0831 (v1 : E .t_state) (v2 : E .t_state) (v3 : E .t_state) (v5 : E .t_object_loc) (v6 : E .t_string) (v7 : E .t_object) (g2 : ((F.object_class__1 v7) = (F.lit13))) (g4 : ((F.object_prim_value__1 v7) = (F.Some_1 (show E .t_value from v6)))) (g6 : ((F.sym42 v5 v2) = (F.object_alloc_2 v1 v7))) (i3 : (@F.spec_construct_string_2_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))))).val.ok = true) : Safe (@F.object_set_property_5 v2 v5 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))))) v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (rest (rest (inputs "object_set_property" [v2.val,v5.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))))).val,v3.val] h.2))))))
  · rintro av3
    exact safe (@F.object_set_property_5 v2 v5 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))))) v3) (by obtain ⟨w_2_0, w_2_1⟩ := shapeString (@F.lit27) (literalRep r27 (@total_lit27).2); obtain ⟨w_3_0, w_3_1⟩ := shapeAttr (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))))) (dataField (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6))))) (dataConstant (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6))) (primNumber (@F.JsNumber_of_int_1 (@F.String_length_1 v6)) (numberOfInt (@F.String_length_1 v6) (sizeRep v6 (Stored.stringFits v6 (first (inputs "prim_string" [v6.val] (first (inputs "value_prim" [(@F.prim_string_1 v6).val] (first (inputs "Some" [(show E .t_value from v6).val] (transfer g4.symm (Stored.readPrimitive v7 (first (inputs "object_class_" [v7.val] (transfer g2 (@total_lit13).2)))).2)))))))))))))); exact (@total_object_set_property_5 v2 v5 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))))) v3 (first (rest (inputs "," [v5.val,v2.val] (transfer g6 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v1 (Stored.stateFits v1 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (inputs "spec_construct_string_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3))))); exact (@total_object_alloc_2 v1 v7 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (inputs "spec_construct_string_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3)))) (first (inputs "object_class_" [v7.val] (transfer g2 (@total_lit13).2))) w_0_0 w_0_1 w_0_2 w_0_3).2))))) (Witness.total v5 rfl) (@total_lit27).2 (SiteModel.Rep.clean (dataField (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6))))) (dataConstant (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))) (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6))) (primNumber (@F.JsNumber_of_int_1 (@F.String_length_1 v6)) (numberOfInt (@F.String_length_1 v6) (sizeRep v6 (Stored.stringFits v6 (first (inputs "prim_string" [v6.val] (first (inputs "value_prim" [(@F.prim_string_1 v6).val] (first (inputs "Some" [(show E .t_value from v6).val] (transfer g4.symm (Stored.readPrimitive v7 (first (inputs "object_class_" [v7.val] (transfer g2 (@total_lit13).2)))).2))))))))))))))) av3 w_2_0 w_2_1 w_3_0 w_3_1).2)

theorem domain_0832 (v2 : E .t_value) (v3 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_string_proto_to_string_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_string_proto_to_string_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_string_proto_to_string_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_string_proto_to_string_0) v2 v3) (@total_spec_call_prealloc_3 (@F.prealloc_string_proto_to_string_0) v2 v3 (@total_prealloc_string_proto_to_string_0).2 av2 av3).2

theorem domain_0833 (v2 : E .t_value) (v3 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_string_proto_value_of_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_string_proto_value_of_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_string_proto_value_of_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_string_proto_value_of_0) v2 v3) (@total_spec_call_prealloc_3 (@F.prealloc_string_proto_value_of_0) v2 v3 (@total_prealloc_string_proto_value_of_0).2 av2 av3).2

theorem domain_0834 (v2 : E .t_object_loc) (v4 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_string_proto_value_of_0) (@F.value_object_1 v2) v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_string_proto_value_of_0).val,(@F.value_object_1 v2).val,v4.val] h.2))))
  · rintro av4
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_string_proto_value_of_0) (@F.value_object_1 v2) v4) (@total_spec_call_prealloc_3 (@F.prealloc_string_proto_value_of_0) (@F.value_object_1 v2) v4 (@total_prealloc_string_proto_value_of_0).2 (@total_value_object_1 v2 (Witness.total v2 rfl)).2 av4).2

theorem domain_0835 (v0 : E .t_state) (v2 : E .t_object_loc) (v3 : E .t_value) (g1 : (holds (F.object_class_3 v0 v2 (F.lit13)))) : Safe (@F.object_prim_value_3 v0 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "object_prim_value" [v0.val,v2.val,v3.val] h.2))))
  · rintro av3
    exact safe (@F.object_prim_value_3 v0 v2 v3) (@total_object_prim_value_3 v0 v2 v3 (first (inputs "object_class" [v0.val,v2.val,(@F.lit13).val] (positive g1))) (Witness.total v2 rfl) av3).2

theorem domain_0836 (v2 : E .t_object_loc) (v3 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_string_proto_value_of_0) (@F.value_object_1 v2) v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_string_proto_value_of_0).val,(@F.value_object_1 v2).val,v3.val] h.2))))
  · rintro av3
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_string_proto_value_of_0) (@F.value_object_1 v2) v3) (@total_spec_call_prealloc_3 (@F.prealloc_string_proto_value_of_0) (@F.value_object_1 v2) v3 (@total_prealloc_string_proto_value_of_0).2 (@total_value_object_1 v2 (Witness.total v2 rfl)).2 av3).2

theorem domain_0837 (v4 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_bool_0) v4 v5) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_bool_0).val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_bool_0).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_bool_0) v4 v5) (@total_spec_call_prealloc_3 (@F.prealloc_bool_0) v4 v5 (@total_prealloc_bool_0).2 av4 av5).2

theorem domain_0838 (v2 : E .t_value) (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_bool_0) v4 v5).val.ok = true) : Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av2
    exact safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) (@total_arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_bool_0).val,v4.val,v5.val] i3)))) (@total_sym47 .t_value v2 (@F.nil_0 .t_value) av2 (@total_nil_0 .t_value).2).2).2

theorem domain_0839 (v5 : E (.seq .t_value)) : Safe (@F.spec_construct_prealloc_2 (@F.prealloc_bool_0) v5) ↔ v5.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_bool_0).val,v5.val] h.2)))
  · rintro av5
    exact safe (@F.spec_construct_prealloc_2 (@F.prealloc_bool_0) v5) (@total_spec_construct_prealloc_2 (@F.prealloc_bool_0) v5 (@total_prealloc_bool_0).2 av5).2

theorem domain_0840 (v2 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_bool_0) v5).val.ok = true) : Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av2
    exact safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) (@total_arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_bool_0).val,v5.val] i3))) (@total_sym47 .t_value v2 (@F.nil_0 .t_value) av2 (@total_nil_0 .t_value).2).2).2

theorem domain_0841 (v2 : E .t_bool) (v4 : E .t_state) : Safe (@F.spec_construct_bool_1_1 (@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))))) ↔ v2.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "prim_bool" [v2.val] (first (inputs "value_prim" [(@F.prim_bool_1 v2).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v2)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))).val] (first (rest (inputs "out_ter" [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] h.2))))))))))))), (first (inputs "out_ter" [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] h.2))))⟩
  · rintro ⟨av2, av4⟩
    exact safe (@F.spec_construct_bool_1_1 (@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))))) (@total_spec_construct_bool_1_1 (@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))) (@total_out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))) av4 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)) (@total_value_prim_1 (@F.prim_bool_1 v2) (@total_prim_bool_1 v2 av2).2).2).2).2).2).2

theorem domain_0842 (v1 : E .t_object_loc) (v3 : E .t_state) : Safe (@F.sym42 .t_object_loc .t_state v1 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "," [v1.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.sym42 .t_object_loc .t_state v1 v3) (@total_sym42 .t_object_loc .t_state v1 v3 (Witness.total v1 rfl) av3).2

theorem domain_0843 (v2 : E .t_value) (v3 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_bool_proto_to_string_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_bool_proto_to_string_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_bool_proto_to_string_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_bool_proto_to_string_0) v2 v3) (@total_spec_call_prealloc_3 (@F.prealloc_bool_proto_to_string_0) v2 v3 (@total_prealloc_bool_proto_to_string_0).2 av2 av3).2

theorem domain_0844 (v0 : E .t_state) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v6 : E .t_bool) (i1 : v0.val.ok = true) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_bool_proto_to_string_0) v2 v3).val.ok = true) : Safe (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 v6)) ↔ v6.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prim_bool" [v6.val] (first (rest (rest (rest (inputs "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 v6).val] h.2)))))))
  · rintro av6
    exact safe (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 v6)) (@total_value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 v6) (@total_lit8).2 i1 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_bool_proto_to_string_0).val,v2.val,v3.val] i3))) (@total_prim_bool_1 v6 av6).2).2

theorem domain_0845 (v6 : E .t_bool) : Safe (@F.prim_bool_1 v6) ↔ v6.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prim_bool" [v6.val] h.2))
  · rintro av6
    exact safe (@F.prim_bool_1 v6) (@total_prim_bool_1 v6 av6).2

theorem domain_0846 (v0 : E .t_state) (v2 : E .t_value) (v3 : E (.seq .t_value)) (local0 : E .t_bool) (i1 : v0.val.ok = true) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_bool_proto_to_string_0) v2 v3).val.ok = true) : Safe (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 local0)) ↔ local0.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prim_bool" [local0.val] (first (rest (rest (rest (inputs "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 local0).val] h.2)))))))
  · rintro alocal0
    exact safe (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 local0)) (@total_value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 local0) (@total_lit8).2 i1 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_bool_proto_to_string_0).val,v2.val,v3.val] i3))) (@total_prim_bool_1 local0 alocal0).2).2

theorem domain_0847 (local0 : E .t_bool) : Safe (@F.prim_bool_1 local0) ↔ local0.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prim_bool" [local0.val] h.2))
  · rintro alocal0
    exact safe (@F.prim_bool_1 local0) (@total_prim_bool_1 local0 alocal0).2

theorem domain_0848 (v2 : E .t_value) (v3 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_bool_proto_value_of_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_bool_proto_value_of_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_bool_proto_value_of_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_bool_proto_value_of_0) v2 v3) (@total_spec_call_prealloc_3 (@F.prealloc_bool_proto_value_of_0) v2 v3 (@total_prealloc_bool_proto_value_of_0).2 av2 av3).2

theorem domain_0849 (v0 : E .t_state) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_bool) (i1 : v0.val.ok = true) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_bool_proto_value_of_0) v2 v3).val.ok = true) : Safe (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 v4)) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prim_bool" [v4.val] (first (rest (rest (rest (inputs "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 v4).val] h.2)))))))
  · rintro av4
    exact safe (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 v4)) (@total_value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 v4) (@total_lit8).2 i1 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_bool_proto_value_of_0).val,v2.val,v3.val] i3))) (@total_prim_bool_1 v4 av4).2).2

theorem domain_0850 (v4 : E .t_bool) : Safe (@F.prim_bool_1 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prim_bool" [v4.val] h.2))
  · rintro av4
    exact safe (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 av4).2

theorem domain_0851 (v0 : E .t_state) (v2 : E .t_value) (v3 : E (.seq .t_value)) (local0 : E .t_bool) (i1 : v0.val.ok = true) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_bool_proto_value_of_0) v2 v3).val.ok = true) : Safe (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 local0)) ↔ local0.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prim_bool" [local0.val] (first (rest (rest (rest (inputs "value_viewable_as" [(@F.lit8).val,v0.val,v2.val,(@F.prim_bool_1 local0).val] h.2)))))))
  · rintro alocal0
    exact safe (@F.value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 local0)) (@total_value_viewable_as_4 (@F.lit8) v0 v2 (@F.prim_bool_1 local0) (@total_lit8).2 i1 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_bool_proto_value_of_0).val,v2.val,v3.val] i3))) (@total_prim_bool_1 local0 alocal0).2).2

theorem domain_0852 (v2 : E .t_value) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_number_0) v2 (@F.nil_0 .t_value)) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_number_0).val,v2.val,(@F.nil_0 .t_value).val] h.2)))
  · rintro av2
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_number_0) v2 (@F.nil_0 .t_value)) (@total_spec_call_prealloc_3 (@F.prealloc_number_0) v2 (@F.nil_0 .t_value) (@total_prealloc_number_0).2 av2 (@total_nil_0 .t_value).2).2

theorem domain_0853 (v4 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_number_0) v4 v5) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_number_0).val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_number_0).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_number_0) v4 v5) (@total_spec_call_prealloc_3 (@F.prealloc_number_0) v4 v5 (@total_prealloc_number_0).2 av4 av5).2

theorem domain_0854 (v2 : E .t_value) (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_number_0) v4 v5).val.ok = true) : Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av2
    exact safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) (@total_arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_number_0).val,v4.val,v5.val] i3)))) (@total_sym47 .t_value v2 (@F.nil_0 .t_value) av2 (@total_nil_0 .t_value).2).2).2

theorem domain_0855 (v5 : E (.seq .t_value)) : Safe (@F.spec_construct_prealloc_2 (@F.prealloc_number_0) v5) ↔ v5.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_number_0).val,v5.val] h.2)))
  · rintro av5
    exact safe (@F.spec_construct_prealloc_2 (@F.prealloc_number_0) v5) (@total_spec_construct_prealloc_2 (@F.prealloc_number_0) v5 (@total_prealloc_number_0).2 av5).2

theorem domain_0856 (v2 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_number_0) v5).val.ok = true) : Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av2
    exact safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) (@total_arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_number_0).val,v5.val] i3))) (@total_sym47 .t_value v2 (@F.nil_0 .t_value) av2 (@total_nil_0 .t_value).2).2).2

theorem domain_0857 (v1 : E .t_state) (v6 : E .t_number) : Safe (@F.spec_construct_number_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))))) ↔ v1.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] h.2)))), (first (inputs "prim_number" [v6.val] (first (inputs "value_prim" [(@F.prim_number_1 v6).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v6)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] h.2)))))))))))))⟩
  · rintro ⟨av1, av6⟩
    exact safe (@F.spec_construct_number_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))))) (@total_spec_construct_number_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)) (@total_value_prim_1 (@F.prim_number_1 v6) (@total_prim_number_1 v6 av6).2).2).2).2).2).2

theorem domain_0858 (v2 : E .t_value) (v3 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_number_proto_value_of_0) v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_number_proto_value_of_0).val,v2.val,v3.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_number_proto_value_of_0).val,v2.val,v3.val] h.2))))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_number_proto_value_of_0) v2 v3) (@total_spec_call_prealloc_3 (@F.prealloc_number_proto_value_of_0) v2 v3 (@total_prealloc_number_proto_value_of_0).2 av2 av3).2

theorem domain_0859 (v0 : E .t_state) (v2 : E .t_value) (v3 : E (.seq .t_value)) (v4 : E .t_number) (i1 : v0.val.ok = true) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_number_proto_value_of_0) v2 v3).val.ok = true) : Safe (@F.value_viewable_as_4 (@F.lit11) v0 v2 (@F.prim_number_1 v4)) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prim_number" [v4.val] (first (rest (rest (rest (inputs "value_viewable_as" [(@F.lit11).val,v0.val,v2.val,(@F.prim_number_1 v4).val] h.2)))))))
  · rintro av4
    exact safe (@F.value_viewable_as_4 (@F.lit11) v0 v2 (@F.prim_number_1 v4)) (@total_value_viewable_as_4 (@F.lit11) v0 v2 (@F.prim_number_1 v4) (@total_lit11).2 i1 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_number_proto_value_of_0).val,v2.val,v3.val] i3))) (@total_prim_number_1 v4 av4).2).2

theorem domain_0860 (v4 : E .t_number) : Safe (@F.prim_number_1 v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prim_number" [v4.val] h.2))
  · rintro av4
    exact safe (@F.prim_number_1 v4) (@total_prim_number_1 v4 av4).2

theorem domain_0861 (v0 : E .t_state) (v2 : E .t_value) (v3 : E (.seq .t_value)) (local0 : E .t_number) (i1 : v0.val.ok = true) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_number_proto_value_of_0) v2 v3).val.ok = true) : Safe (@F.value_viewable_as_4 (@F.lit11) v0 v2 (@F.prim_number_1 local0)) ↔ local0.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prim_number" [local0.val] (first (rest (rest (rest (inputs "value_viewable_as" [(@F.lit11).val,v0.val,v2.val,(@F.prim_number_1 local0).val] h.2)))))))
  · rintro alocal0
    exact safe (@F.value_viewable_as_4 (@F.lit11) v0 v2 (@F.prim_number_1 local0)) (@total_value_viewable_as_4 (@F.lit11) v0 v2 (@F.prim_number_1 local0) (@total_lit11).2 i1 (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_number_proto_value_of_0).val,v2.val,v3.val] i3))) (@total_prim_number_1 local0 alocal0).2).2

theorem domain_0862 (local0 : E .t_number) : Safe (@F.prim_number_1 local0) ↔ local0.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "prim_number" [local0.val] h.2))
  · rintro alocal0
    exact safe (@F.prim_number_1 local0) (@total_prim_number_1 local0 alocal0).2

theorem domain_0863 (v1 : E .t_state) (v3 : E .t_object_loc) : Safe (@F.spec_error_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))) ↔ v1.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_error_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] h.2))))
  · rintro av1
    exact safe (@F.spec_error_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))) (@total_spec_error_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2).2

theorem domain_0864 (v2 : E .t_native_error) (v3 : E .t_value) : Safe (@F.spec_error_or_cst_3 (@F.true_0) v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "spec_error_or_cst" [(@F.true_0).val,v2.val,v3.val] h.2))))
  · rintro av3
    exact safe (@F.spec_error_or_cst_3 (@F.true_0) v2 v3) (@total_spec_error_or_cst_3 (@F.true_0) v2 v3 (@total_true_0).2 (Witness.total v2 rfl) av3).2

theorem domain_0865 (v2 : E .t_native_error) (v3 : E .t_value) : Safe (@F.spec_error_or_cst_3 (@F.false_0) v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (inputs "spec_error_or_cst" [(@F.false_0).val,v2.val,v3.val] h.2))))
  · rintro av3
    exact safe (@F.spec_error_or_cst_3 (@F.false_0) v2 v3) (@total_spec_error_or_cst_3 (@F.false_0) v2 v3 (@total_false_0).2 (Witness.total v2 rfl) av3).2

theorem domain_0866 (v3 : E .t_value) (v4 : E .t_value) : Safe (@F.spec_build_error_2 v3 v4) ↔ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "spec_build_error" [v3.val,v4.val] h.2)), (first (rest (inputs "spec_build_error" [v3.val,v4.val] h.2)))⟩
  · rintro ⟨av3, av4⟩
    exact safe (@F.spec_build_error_2 v3 v4) (@total_spec_build_error_2 v3 v4 av3 av4).2

theorem domain_0867 (v5 : E .t_object_loc) (v6 : E .t_state) : Safe (@F.sym42 .t_object_loc .t_state v5 v6) ↔ v6.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "," [v5.val,v6.val] h.2)))
  · rintro av6
    exact safe (@F.sym42 .t_object_loc .t_state v5 v6) (@total_sym42 .t_object_loc .t_state v5 v6 (Witness.total v5 rfl) av6).2

theorem domain_0868 (v2 : E .t_object_loc) (v3 : E .t_value) : Safe (@F.spec_build_error_1_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_build_error_1" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_build_error_1_2 v2 v3) (@total_spec_build_error_1_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0869 (v1 : E .t_state) (v4 : E .t_object_loc) (v5 : E .t_string) : Safe (@F.spec_build_error_2_2 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))) ↔ v1.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (inputs "spec_build_error_2" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] h.2))))), (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (inputs "spec_build_error_2" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] h.2))))))))))))))⟩
  · rintro ⟨av1, av5⟩
    exact safe (@F.spec_build_error_2_2 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))) (@total_spec_build_error_2_2 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))) (Witness.total v4 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)) (@total_value_prim_1 (@F.prim_string_1 v5) (@total_prim_string_1 v5 av5).2).2).2).2).2).2

theorem domain_0870 (v1 : E .t_state) (v2 : E .t_state) (v4 : E .t_object_loc) (v5 : E .t_string) (i3 : (@F.spec_build_error_2_2 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))).val.ok = true) : Safe (@F.object_set_property_5 v1 v4 (@F.lit28) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0))) v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (rest (rest (rest (rest (inputs "object_set_property" [v1.val,v4.val,(@F.lit28).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0))).val,v2.val] h.2))))))
  · rintro av2
    exact safe (@F.object_set_property_5 v1 v4 (@F.lit28) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0))) v2) (by obtain ⟨w_2_0, w_2_1⟩ := shapeString (@F.lit28) (literalRep r28 (@total_lit28).2); obtain ⟨w_3_0, w_3_1⟩ := shapeAttr (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0))) (dataField (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0)) (dataIntro (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0) (primValue (@F.prim_string_1 v5) (primText v5 (Stored.stringFits v5 (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (inputs "spec_build_error_2" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))))))))))))))) (@total_true_0).2 (@total_false_0).2 (@total_true_0).2)); exact (@total_object_set_property_5 v1 v4 (@F.lit28) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0))) v2 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (inputs "spec_build_error_2" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))) (Witness.total v4 rfl) (@total_lit28).2 (SiteModel.Rep.clean (dataField (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0)) (dataIntro (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0) (primValue (@F.prim_string_1 v5) (primText v5 (Stored.stringFits v5 (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (inputs "spec_build_error_2" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))))))))))))))) (@total_true_0).2 (@total_false_0).2 (@total_true_0).2))) av2 w_2_0 w_2_1 w_3_0 w_3_1).2)

theorem domain_0871 (v4 : E .t_value) (v5 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_error_0) v4 v5) ↔ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_error_0).val,v4.val,v5.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_error_0).val,v4.val,v5.val] h.2))))⟩
  · rintro ⟨av4, av5⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_error_0) v4 v5) (@total_spec_call_prealloc_3 (@F.prealloc_error_0) v4 v5 (@total_prealloc_error_0).2 av4 av5).2

theorem domain_0872 (v2 : E .t_value) (v4 : E .t_value) (v5 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_error_0) v4 v5).val.ok = true) : Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av2
    exact safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) (@total_arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_error_0).val,v4.val,v5.val] i3)))) (@total_sym47 .t_value v2 (@F.nil_0 .t_value) av2 (@total_nil_0 .t_value).2).2).2

theorem domain_0873 (v4 : E (.seq .t_value)) : Safe (@F.spec_construct_prealloc_2 (@F.prealloc_error_0) v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_error_0).val,v4.val] h.2)))
  · rintro av4
    exact safe (@F.spec_construct_prealloc_2 (@F.prealloc_error_0) v4) (@total_spec_construct_prealloc_2 (@F.prealloc_error_0) v4 (@total_prealloc_error_0).2 av4).2

theorem domain_0874 (v2 : E .t_value) (v4 : E (.seq .t_value)) (i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_error_0) v4).val.ok = true) : Safe (@F.arguments_from_2 v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v4.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av2
    exact safe (@F.arguments_from_2 v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) (@total_arguments_from_2 v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_error_0).val,v4.val] i3))) (@total_sym47 .t_value v2 (@F.nil_0 .t_value) av2 (@total_nil_0 .t_value).2).2).2

theorem domain_0875 (v2 : E (.seq .t_value)) (v3 : E .t_value) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_error_proto_to_string_0) v3 v2) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_error_proto_to_string_0).val,v3.val,v2.val] h.2)))), (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_error_proto_to_string_0).val,v3.val,v2.val] h.2)))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_error_proto_to_string_0) v3 v2) (@total_spec_call_prealloc_3 (@F.prealloc_error_proto_to_string_0) v3 v2 (@total_prealloc_error_proto_to_string_0).2 av3 av2).2

theorem domain_0876 (v2 : E .t_value) : Safe (@F.spec_call_error_proto_to_string_1_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_call_error_proto_to_string_1" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_call_error_proto_to_string_1_1 v2) (@total_spec_call_error_proto_to_string_1_1 v2 av2).2

theorem domain_0877 (v1 : E .t_state) (v3 : E .t_object_loc) : Safe (@F.spec_call_error_proto_to_string_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))))) ↔ v1.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val] (first (rest (inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] h.2)))))
  · rintro av1
    exact safe (@F.spec_call_error_proto_to_string_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))))) (@total_spec_call_error_proto_to_string_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))) (Witness.total v3 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2).2).2

theorem domain_0878 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_value) : Safe (@F.spec_call_error_proto_to_string_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2))))), (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2))))))))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_call_error_proto_to_string_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))) (@total_spec_call_error_proto_to_string_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) (Witness.total v3 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v4) (@total_resvalue_value_1 v4 av4).2).2).2).2

theorem domain_0879 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) : Safe (@F.spec_call_error_proto_to_string_3_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_error_proto_to_string_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2))))), (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_error_proto_to_string_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] h.2))))))))))))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_call_error_proto_to_string_3_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))) (@total_spec_call_error_proto_to_string_3_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) (Witness.total v3 rfl) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 av4).2).2).2).2).2).2

theorem domain_0880 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) : Safe (@F.spec_call_error_proto_to_string_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))))) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] h.2)))))), (first (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] h.2)))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_call_error_proto_to_string_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))))) (@total_spec_call_error_proto_to_string_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))) (Witness.total v3 rfl) av4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2).2).2

theorem domain_0881 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_value) : Safe (@F.spec_call_error_proto_to_string_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2)))))), (first (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2))), (first (inputs "resvalue_value" [v5.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v5).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2)))))))))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.spec_call_error_proto_to_string_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))) (@total_spec_call_error_proto_to_string_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))) (Witness.total v3 rfl) av4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v5) (@total_resvalue_value_1 v5 av5).2).2).2).2

theorem domain_0882 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) : Safe (@F.spec_call_error_proto_to_string_5_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))))) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] h.2)))))), (first (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] h.2)))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_call_error_proto_to_string_5_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))))) (@total_spec_call_error_proto_to_string_5_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))) (Witness.total v3 rfl) av4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2).2).2

theorem domain_0883 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_value) : Safe (@F.spec_call_error_proto_to_string_5_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2)))))), (first (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2))), (first (inputs "resvalue_value" [v5.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v5).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] h.2)))))))))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.spec_call_error_proto_to_string_5_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))) (@total_spec_call_error_proto_to_string_5_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))) (Witness.total v3 rfl) av4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v5) (@total_resvalue_value_1 v5 av5).2).2).2).2

theorem domain_0884 (v1 : E .t_state) (v3 : E .t_object_loc) (v4 : E .t_string) (v5 : E .t_string) : Safe (@F.spec_call_error_proto_to_string_6_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))) ↔ v1.val.ok = true ∧ v4.val.ok = true ∧ v5.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] h.2)))))), (first (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] h.2))), (first (inputs "prim_string" [v5.val] (first (inputs "value_prim" [(@F.prim_string_1 v5).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v5)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] h.2)))))))))))))))⟩
  · rintro ⟨av1, av4, av5⟩
    exact safe (@F.spec_call_error_proto_to_string_6_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))) (@total_spec_call_error_proto_to_string_6_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))) (Witness.total v3 rfl) av4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)) (@total_value_prim_1 (@F.prim_string_1 v5) (@total_prim_string_1 v5 av5).2).2).2).2).2).2

theorem domain_0885 (v4 : E .t_native_error) (v5 : E .t_value) (v6 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 (@F.prealloc_native_error_1 v4) v5 v6) ↔ v5.val.ok = true ∧ v6.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [(@F.prealloc_native_error_1 v4).val,v5.val,v6.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_native_error_1 v4).val,v5.val,v6.val] h.2))))⟩
  · rintro ⟨av5, av6⟩
    exact safe (@F.spec_call_prealloc_3 (@F.prealloc_native_error_1 v4) v5 v6) (@total_spec_call_prealloc_3 (@F.prealloc_native_error_1 v4) v5 v6 (Stored.safeError v4 (Witness.total v4 rfl)).2 av5 av6).2

theorem domain_0886 (v2 : E .t_value) (v4 : E .t_native_error) (v5 : E .t_value) (v6 : E (.seq .t_value)) (i3 : (@F.spec_call_prealloc_3 (@F.prealloc_native_error_1 v4) v5 v6).val.ok = true) : Safe (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av2
    exact safe (@F.arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) (@total_arguments_from_2 v6 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) (first (rest (rest (inputs "spec_call_prealloc" [(@F.prealloc_native_error_1 v4).val,v5.val,v6.val] i3)))) (@total_sym47 .t_value v2 (@F.nil_0 .t_value) av2 (@total_nil_0 .t_value).2).2).2

theorem domain_0887 (v4 : E .t_native_error) (v5 : E (.seq .t_value)) : Safe (@F.spec_construct_prealloc_2 (@F.prealloc_native_error_1 v4) v5) ↔ v5.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_native_error_1 v4).val,v5.val] h.2)))
  · rintro av5
    exact safe (@F.spec_construct_prealloc_2 (@F.prealloc_native_error_1 v4) v5) (@total_spec_construct_prealloc_2 (@F.prealloc_native_error_1 v4) v5 (Stored.safeError v4 (Witness.total v4 rfl)).2 av5).2

theorem domain_0888 (v2 : E .t_value) (v4 : E .t_native_error) (v5 : E (.seq .t_value)) (i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_native_error_1 v4) v5).val.ok = true) : Safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] h.2)))))
  · rintro av2
    exact safe (@F.arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value))) (@total_arguments_from_2 v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) (first (rest (inputs "spec_construct_prealloc" [(@F.prealloc_native_error_1 v4).val,v5.val] i3))) (@total_sym47 .t_value v2 (@F.nil_0 .t_value) av2 (@total_nil_0 .t_value).2).2).2

theorem domain_0889 (v2 : E .t_prealloc) (v3 : E (.seq .t_value)) : Safe (@F.spec_construct_prealloc_2 v2 v3) ↔ v3.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_construct_prealloc" [v2.val,v3.val] h.2)))
  · rintro av3
    exact safe (@F.spec_construct_prealloc_2 v2 v3) (@total_spec_construct_prealloc_2 v2 v3 (Witness.total v2 rfl) av3).2

theorem domain_0890 (v2 : E .t_prealloc) (v3 : E .t_value) (v4 : E (.seq .t_value)) : Safe (@F.spec_call_prealloc_3 v2 v3 v4) ↔ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (rest (inputs "spec_call_prealloc" [v2.val,v3.val,v4.val] h.2))), (first (rest (rest (inputs "spec_call_prealloc" [v2.val,v3.val,v4.val] h.2))))⟩
  · rintro ⟨av3, av4⟩
    exact safe (@F.spec_call_prealloc_3 v2 v3 v4) (@total_spec_call_prealloc_3 v2 v3 v4 (Witness.total v2 rfl) av3 av4).2

theorem domain_0891 (v4 : E .t_out) : Safe (@F.Some_1 .t_out v4) ↔ v4.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "Some" [v4.val] h.2))
  · rintro av4
    exact safe (@F.Some_1 .t_out v4) (@total_Some_1 .t_out v4 av4).2

theorem domain_0892 (v2 : E .t_value) : Safe (@F.spec_to_int32_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_to_int32" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_to_int32_1 v2) (@total_spec_to_int32_1 v2 av2).2

theorem domain_0893 (v1 : E .t_state) (v3 : E .t_number) : Safe (@F.spec_to_int32_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_int32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] h.2)))), (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_int32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] h.2)))))))))))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.spec_to_int32_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))))) (@total_spec_to_int32_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)) (@total_value_prim_1 (@F.prim_number_1 v3) (@total_prim_number_1 v3 av3).2).2).2).2).2).2

theorem domain_0894 (v2 : E .t_value) : Safe (@F.spec_to_uint32_1 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (inputs "spec_to_uint32" [v2.val] h.2))
  · rintro av2
    exact safe (@F.spec_to_uint32_1 v2) (@total_spec_to_uint32_1 v2 av2).2

theorem domain_0895 (v1 : E .t_state) (v3 : E .t_number) : Safe (@F.spec_to_uint32_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))))) ↔ v1.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_uint32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] h.2)))), (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_uint32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] h.2)))))))))))))⟩
  · rintro ⟨av1, av3⟩
    exact safe (@F.spec_to_uint32_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))))) (@total_spec_to_uint32_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))) (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))) av1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)) (@total_value_prim_1 (@F.prim_number_1 v3) (@total_prim_number_1 v3 av3).2).2).2).2).2).2

theorem domain_0896 (v2 : E .t_ext_expr) (v3 : E .t_ext_expr) : Safe (@F.spec_convert_twice_2 v2 v3) ↔ v2.val.ok = true ∧ v3.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "spec_convert_twice" [v2.val,v3.val] h.2)), (first (rest (inputs "spec_convert_twice" [v2.val,v3.val] h.2)))⟩
  · rintro ⟨av2, av3⟩
    exact safe (@F.spec_convert_twice_2 v2 v3) (@total_spec_convert_twice_2 v2 v3 av2 av3).2

theorem domain_0897 (v1 : E .t_state) (v3 : E .t_value) (v4 : E .t_ext_expr) : Safe (@F.spec_convert_twice_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))) v4) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_convert_twice_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val] h.2)))), (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_convert_twice_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val] h.2))))))))), (first (rest (inputs "spec_convert_twice_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val] h.2)))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.spec_convert_twice_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))) v4) (@total_spec_convert_twice_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))) v4 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 av3).2).2).2 av4).2

theorem domain_0898 (v1 : E .t_state) (v3 : E .t_value) (v4 : E .t_value) : Safe (@F.spec_convert_twice_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))) ↔ v1.val.ok = true ∧ v3.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_convert_twice_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2))))), (first (inputs "spec_convert_twice_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2)), (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_convert_twice_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] h.2))))))))))⟩
  · rintro ⟨av1, av3, av4⟩
    exact safe (@F.spec_convert_twice_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))) (@total_spec_convert_twice_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) av3 (@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) av1 (@total_res_normal_1 (@F.resvalue_value_1 v4) (@total_resvalue_value_1 v4 av4).2).2).2).2

theorem domain_0899 (v2 : E .t_expr) (v3 : E .t_conv) : Safe (@F.spec_expr_get_value_conv_2 v3 v2) ↔ v2.val.ok = true := by
  constructor
  · intro h; exact (first (rest (inputs "spec_expr_get_value_conv" [v3.val,v2.val] h.2)))
  · rintro av2
    exact safe (@F.spec_expr_get_value_conv_2 v3 v2) (@total_spec_expr_get_value_conv_2 v3 v2 (Witness.total v3 rfl) av2).2

theorem domain_0900 (v1 : E .t_state) (v3 : E .t_conv) (v4 : E .t_value) : Safe (@F.spec_expr_get_value_conv_1_2 v3 (@F.ret_2 .t_value v1 v4)) ↔ v1.val.ok = true ∧ v4.val.ok = true := by
  constructor
  · intro h; exact ⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_expr_get_value_conv_1" [v3.val,(@F.ret_2 .t_value v1 v4).val] h.2))))), (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_expr_get_value_conv_1" [v3.val,(@F.ret_2 .t_value v1 v4).val] h.2))))))⟩
  · rintro ⟨av1, av4⟩
    exact safe (@F.spec_expr_get_value_conv_1_2 v3 (@F.ret_2 .t_value v1 v4)) (@total_spec_expr_get_value_conv_1_2 v3 (@F.ret_2 .t_value v1 v4) (Witness.total v3 rfl) (@total_ret_2 .t_value v1 v4 av1 av4).2).2

end JsProof.JSCert.Typed.Total.Site.Arguments
