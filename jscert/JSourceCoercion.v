(* The two inferred binder positions where the typed rule quantifies
   the image of the source witness. The unmodified constructors are used
   explicitly and the movement is checked in both directions. *)
Require Import JsPreliminary JsPrettyInterm JsPrettyRules JsCommon JsInit.

Module SourceCoercion.

Definition packA (raw : attributes_data) : descriptor := raw.
Definition packL (raw : object_loc) : value := raw.

Theorem data_path : forall x, packA x = descriptor_of_attributes (attributes_data_of x).
Proof. intro x. reflexivity. Qed.

Theorem location_path : forall x, packL x = value_object x.
Proof. intro x. reflexivity. Qed.

Theorem data_injective : forall x y, packA x = packA y -> x = y.
Proof.
  intros [v w e c] [v' w' e' c'] H.
  cbv beta iota zeta delta [packA descriptor_of_attributes attributes_data_value
    attributes_data_writable attributes_data_enumerable attributes_data_configurable] in H.
  inversion H. reflexivity.
Qed.

Theorem location_injective : forall x y, packL x = packL y -> x = y.
Proof. intros x y H. unfold packL in H. inversion H. reflexivity. Qed.

Theorem move_Anew : forall (bconfig : bool) (d : descriptor),
  d = packA (attributes_data_intro undef true true bconfig) <->
  @ex attributes_data (fun Anew =>
    Anew = attributes_data_intro undef true true bconfig /\ d = packA Anew).
Proof.
  intros bconfig d. split.
  intro H. exists (attributes_data_intro undef true true bconfig). split. reflexivity. exact H.
  intros [Anew [E P]]. rewrite E in P. exact P.
Qed.

Theorem move_lv : forall (lo : object_loc) (v : value),
  v = packL lo <-> @ex object_loc (fun lv => lv = lo /\ v = packL lv).
Proof.
  intros lo v. split.
  intro H. exists lo. split. reflexivity. exact H.
  intros [lv [E P]]. rewrite E in P. exact P.
Qed.

(* JsPrettyRules.v:2689. The constructor itself determines the binder
   type in this ascription. Its first child uses the packed descriptor. *)
Theorem original_Anew : forall S0 S C fd fds str fo bconfig A (Anew : attributes_data) o1 o,
  attributes_configurable A = true ->
  Anew = attributes_data_intro undef true true bconfig ->
  red_expr S C (spec_object_define_own_prop prealloc_global (funcdecl_name fd) (packA Anew) true) o1 ->
  red_expr S C (spec_binding_inst_function_decls_4 env_loc_global_env_record fd fds str fo bconfig o1) o ->
  red_expr S0 C (spec_binding_inst_function_decls_3 fd fds str fo bconfig
    (ret S (full_descriptor_some A))) o.
Proof. exact (@red_spec_binding_inst_function_decls_3_true). Qed.

Theorem packed_Anew : forall S0 S C fd fds str fo bconfig A (d : descriptor) o1 o,
  attributes_configurable A = true ->
  d = packA (attributes_data_intro undef true true bconfig) ->
  red_expr S C (spec_object_define_own_prop prealloc_global (funcdecl_name fd) d true) o1 ->
  red_expr S C (spec_binding_inst_function_decls_4 env_loc_global_env_record fd fds str fo bconfig o1) o ->
  red_expr S0 C (spec_binding_inst_function_decls_3 fd fds str fo bconfig
    (ret S (full_descriptor_some A))) o.
Proof.
  intros S0 S C fd fds str fo bconfig A d o1 o H E R1 R2.
  destruct (proj1 (@move_Anew bconfig d) E) as [raw [Eraw P]].
  rewrite P in R1.
  exact (@original_Anew S0 S C fd fds str fo bconfig A raw o1 o H Eraw R1 R2).
Qed.

(* JsPrettyRules.v:3936. The equality here is on locations. *)
Theorem original_lv : forall S C (lo lv : object_loc), lv = lo ->
  red_expr S C (spec_function_has_instance_3 lo (packL lv)) (out_ter S true).
Proof. exact (@red_spec_function_has_instance_3_eq). Qed.

Theorem packed_lv : forall S C (lo : object_loc) (v : value), v = packL lo ->
  red_expr S C (spec_function_has_instance_3 lo v) (out_ter S true).
Proof.
  intros S C lo v H. destruct (proj1 (@move_lv lo v) H) as [raw [E P]].
  rewrite P. exact (@original_lv S C lo raw E).
Qed.

End SourceCoercion.
Print Assumptions SourceCoercion.data_path.
Print Assumptions SourceCoercion.location_path.
Print Assumptions SourceCoercion.data_injective.
Print Assumptions SourceCoercion.location_injective.
Print Assumptions SourceCoercion.move_Anew.
Print Assumptions SourceCoercion.move_lv.
Print Assumptions SourceCoercion.original_Anew.
Print Assumptions SourceCoercion.packed_Anew.
Print Assumptions SourceCoercion.original_lv.
Print Assumptions SourceCoercion.packed_lv.
