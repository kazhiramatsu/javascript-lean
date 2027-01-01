(* Existing global property, starting from the pinned JsInit state.
   Neither the initial NaN nor either witness is identified by an axiom. *)
Require Import JsPreliminary JsPrettyInterm JsPrettyRules JsInit.
Require Import JSourceBits JSourceFields.
Import SourceBits.
Open Scope string_scope.

Module SourceGlobal.

Definition old := attributes_data_of (SourceFields.attrs JsNumber.nan false false false).
Definition proposal y := spec_object_define_own_prop prealloc_global "NaN"
  (SourceFields.patch y) false.

Theorem global_binding :
  object_binds state_initial prealloc_global object_prealloc_global.
Proof.
  change (Heap.binds object_heap_initial prealloc_global object_prealloc_global).
  cbv beta iota zeta delta [object_heap_initial
    object_heap_initial_function_objects object_heap_initial_function_objects_4
    object_heap_initial_function_objects_3 object_heap_initial_function_objects_2
    object_heap_initial_function_objects_1].
  repeat (apply Heap.binds_write_neq; [idtac | discriminate]).
  apply Heap.binds_write_eq.
Qed.

Theorem nan_binding :
  Heap.binds object_prealloc_global_properties "NaN" old.
Proof.
  cbv beta iota zeta delta [object_prealloc_global_properties write_constant write_native].
  repeat (apply Heap.binds_write_neq; [idtac | discriminate]).
  apply Heap.binds_write_eq.
Qed.

Theorem property : object_property state_initial prealloc_global "NaN" (Some old).
Proof.
  exists object_prealloc_global_properties. split.
  exists object_prealloc_global. split. exact global_binding. reflexivity.
  symmetry. rewrite <- Heap.binds_equiv_read_option. exact nan_binding.
Qed.

Theorem own : forall C,
  red_spec state_initial C (spec_object_get_own_prop prealloc_global "NaN")
    (ret state_initial (full_descriptor_some old)).
Proof.
  intro C.
  apply (@red_spec_object_get_own_prop state_initial C prealloc_global "NaN"
    builtin_get_own_prop_default).
  exists object_prealloc_global. split. exact global_binding. reflexivity.
  apply (@red_spec_object_get_own_prop_1_default state_initial C prealloc_global "NaN"
    (Some old)).
  exact property.
  apply red_spec_object_get_own_prop_2_some_data.
Qed.

Theorem rejected : ~(word JsNumber.zero = word JsNumber.neg_zero) ->
  forall C y, ~(word y = word JsNumber.nan) ->
  red_expr state_initial C (proposal y) (out_ter state_initial false).
Proof.
  intros H C y N.
  unfold proposal.
  apply (@red_spec_object_define_own_prop state_initial C prealloc_global "NaN"
    (SourceFields.patch y) false builtin_define_own_prop_default).
  exists object_prealloc_global. split. exact global_binding. reflexivity.
  apply (@red_spec_object_define_own_prop_1_default state_initial C prealloc_global "NaN"
    (SourceFields.patch y) false (out_ter state_initial false)
    (ret state_initial (full_descriptor_some old))).
  exact (@own C).
  apply (@red_spec_object_define_own_prop_2 state_initial state_initial C prealloc_global
    "NaN" (SourceFields.patch y) false (full_descriptor_some old) true).
  exists object_prealloc_global. split. exact global_binding. reflexivity.
  exact (@SourceFields.frozen H state_initial C prealloc_global "NaN"
    JsNumber.nan y false true N).
Qed.

Theorem accepted : ~(word JsNumber.zero = word JsNumber.neg_zero) ->
  forall C, red_expr state_initial C (proposal JsNumber.nan) (out_ter state_initial true).
Proof.
  intros H C.
  unfold proposal.
  apply (@red_spec_object_define_own_prop state_initial C prealloc_global "NaN"
    (SourceFields.patch JsNumber.nan) false builtin_define_own_prop_default).
  exists object_prealloc_global. split. exact global_binding. reflexivity.
  apply (@red_spec_object_define_own_prop_1_default state_initial C prealloc_global "NaN"
    (SourceFields.patch JsNumber.nan) false (out_ter state_initial true)
    (ret state_initial (full_descriptor_some old))).
  exact (@own C).
  apply (@red_spec_object_define_own_prop_2 state_initial state_initial C prealloc_global
    "NaN" (SourceFields.patch JsNumber.nan) false (full_descriptor_some old) true).
  exists object_prealloc_global. split. exact global_binding. reflexivity.
  apply (@SourceFields.existing H state_initial C prealloc_global "NaN"
    JsNumber.nan JsNumber.nan false false false false true). reflexivity.
Qed.

Theorem some_rejection : ~(word JsNumber.zero = word JsNumber.neg_zero) ->
  forall C, red_expr state_initial C (proposal q0) (out_ter state_initial false) \/
            red_expr state_initial C (proposal q1) (out_ter state_initial false).
Proof.
  intros H C. destruct payloads as [H0 H1].
  destruct (classicT (word q0 = word JsNumber.nan)) as [E|N].
  right. apply (@rejected H C q1). congruence.
  left. exact (@rejected H C q0 N).
Qed.

End SourceGlobal.

Print Assumptions SourceGlobal.global_binding.
Print Assumptions SourceGlobal.nan_binding.
Print Assumptions SourceGlobal.property.
Print Assumptions SourceGlobal.own.
Print Assumptions SourceGlobal.rejected.
Print Assumptions SourceGlobal.accepted.
Print Assumptions SourceGlobal.some_rejection.
