(* A value-only descriptor is enough to expose the difference between
   word equality and ECMAScript SameValue in an actual reduction. *)
Require Import Coq.Setoids.Setoid.
Require Import JsPreliminary JsPrettyInterm JsPrettyRules JSourceBits.
Import SourceBits.

Module SourceFields.

Definition attrs (x : JsNumber.number) (w e c : bool) :=
  attributes_data_intro (SourceBits.val x) w e c.
Definition patch (y : JsNumber.number) :=
  descriptor_intro (Some (SourceBits.val y)) None None None None None.

Theorem contains : ~(word JsNumber.zero = word JsNumber.neg_zero) ->
  forall x y w e c, descriptor_contains (attrs x w e c) (patch y) <->
    word y = word x.
Proof.
  intros H x y w e c.
  cbv beta iota zeta delta [descriptor_contains attrs patch
    if_some_value_then_same if_some_bool_then_same if_some_then_same
    descriptor_of_attributes attributes_data_value attributes_data_writable
    attributes_data_enumerable attributes_data_configurable].
  rewrite (@SourceBits.same_word H y x). tauto.
Qed.

Theorem changed : ~(word JsNumber.zero = word JsNumber.neg_zero) ->
  forall x y w e c, attributes_change_data_on_non_configurable
    (attrs x w e c) (patch y) <->
    c = false /\ w = false /\ ~(word y = word x).
Proof.
  intros H x y w e c.
  cbv beta iota zeta delta [attributes_change_data_on_non_configurable attrs patch
    attributes_configurable attributes_data_configurable attributes_data_writable
    descriptor_writable descriptor_value_not_same attributes_data_value descriptor_value].
  rewrite (@SourceBits.same_word H y x). intuition congruence.
Qed.

Theorem flags : forall x y w e c,
  ~attributes_change_enumerable_on_non_configurable (attrs x w e c) (patch y).
Proof.
  intros x y w e c.
  cbv beta iota zeta delta [attributes_change_enumerable_on_non_configurable
    descriptor_enumerable_not_same descriptor_enumerable descriptor_configurable patch].
  intuition congruence.
Qed.

Theorem existing : ~(word JsNumber.zero = word JsNumber.neg_zero) ->
  forall S C l k x y w e c throw ext, word y = word x ->
  red_expr S C (spec_object_define_own_prop_3 l k (patch y) throw
    (full_descriptor_some (attrs x w e c)) ext) (out_ter S true).
Proof.
  intros H S C l k x y w e c throw ext E.
  apply red_spec_object_define_own_prop_3_includes.
  exact (proj2 (@contains H x y w e c) E).
Qed.

Theorem frozen : ~(word JsNumber.zero = word JsNumber.neg_zero) ->
  forall S C l k x y e ext, ~(word y = word x) ->
  red_expr S C (spec_object_define_own_prop_3 l k (patch y) false
    (full_descriptor_some (attrs x false e false)) ext) (out_ter S false).
Proof.
  intros H S C l k x y e ext E.
  apply red_spec_object_define_own_prop_3_not_include.
  intro bad. exact (E (proj1 (@contains H x y false e false) bad)).
  apply red_spec_object_define_own_prop_4_not_reject.
  exact (@flags x y false e false).
  apply red_spec_object_define_own_prop_5_b.
  unfold descriptor_is_data, patch. simpl. intuition congruence.
  apply red_spec_object_define_own_prop_6b_false_reject.
  apply (proj2 (@changed H x y false e false)).
  split. reflexivity. split. reflexivity. assumption.
  apply red_spec_object_define_own_prop_reject.
  apply red_spec_error_or_cst_false.
Qed.

Theorem mismatch : ~(word JsNumber.zero = word JsNumber.neg_zero) ->
  forall S C l k e ext,
  red_expr S C (spec_object_define_own_prop_3 l k (patch q1) false
    (full_descriptor_some (attrs q0 false e false)) ext) (out_ter S false).
Proof.
  intros H S C l k e ext.
  apply (@frozen H S C l k q0 q1 e ext).
  destruct payloads as [H0 H1]. congruence.
Qed.

End SourceFields.

Print Assumptions SourceFields.contains.
Print Assumptions SourceFields.changed.
Print Assumptions SourceFields.flags.
Print Assumptions SourceFields.existing.
Print Assumptions SourceFields.frozen.
Print Assumptions SourceFields.mismatch.
