(* Execute the original stratum, retaining the source-level preconditions
   on the heap and on JsNumber. Unrelated descriptor forms remain distinct. *)
Require Import Coq.Lists.List.
Require Import JsPreliminary JsPrettyInterm JsPrettyRules JsCommon JsInit JSourceStringLaw.

Module SourceStringRule.
Import SourceStringLaw.

Inductive observation :=
  | missing : observation
  | immutable : list Ascii.ascii -> observation
  | other : observation.

Definition project (d : full_descriptor) :=
  match d with
  | full_descriptor_undef => missing
  | full_descriptor_some (attributes_data_of
      (attributes_data_intro (value_prim (prim_string t)) false true false)) =>
      immutable (octets t)
  | _ => other
  end.

Definition answer (s : string) (idx : int) :=
  match Z_le_dec (Z.of_nat (String.length s)) idx with
  | left _ => full_descriptor_undef
  | right _ => full_descriptor_some
      (attributes_data_intro (string_sub s idx 1) false true false)
  end.

Definition projected (b : list Ascii.ascii) (idx : int) :=
  match Z_le_dec (Z.of_nat (List.length b)) idx with
  | left _ => missing
  | right _ => immutable (List.firstn 1%nat (List.skipn (abs idx) b))
  end.

Theorem projection : forall (s : string) (idx : int),
  project (answer s idx) = projected (octets s) idx.
Proof.
  intros s idx. unfold answer, projected. rewrite octets_length.
  destruct (Z_le_dec (Z.of_nat (String.length s)) idx).
  reflexivity.
  change (immutable (octets (string_sub s idx 1)) =
    immutable (List.firstn 1%nat (List.skipn (abs idx) (octets s)))).
  rewrite source_sub.
  exact (f_equal (fun k : nat =>
    immutable (List.firstn k (List.skipn (abs idx) (octets s)))) LibInt.abs_1).
Qed.

Theorem last_step : forall S C (s : string) (idx : int),
  red_spec S C (spec_string_get_own_prop_6 s idx (String.length s))
    (ret S (answer s idx)).
Proof.
  intros S C s idx. unfold answer.
  destruct (Z_le_dec (Z.of_nat (String.length s)) idx) as [outside|inside].
  apply red_spec_object_get_own_prop_string_6_outofbounds.
  rewrite le_zarith. rewrite my_Z_of_nat_def. exact outside.
  apply red_spec_object_get_own_prop_string_6_inbounds.
  rewrite gt_zarith. rewrite my_Z_of_nat_def. apply Znot_le_gt. exact inside.
Qed.

Theorem decode : forall S C (key : string) (idx : int),
  JsNumber.to_int32 (JsNumber.from_string key) = idx ->
  red_spec S C (spec_to_int32 key) (ret S idx).
Proof.
  intros S C key idx parsed. rewrite <- parsed.
  apply (@red_spec_to_int32 S C key (out_ter S (JsNumber.from_string key))).
  apply red_spec_to_number_prim. reflexivity.
  apply red_spec_to_int32_1.
Qed.

Theorem encode : forall S C (key : string) (idx : int),
  JsNumber.to_string (JsNumber.of_int (abs idx)) = key ->
  red_expr S C (spec_to_string (abs idx)) (out_ter S key).
Proof.
  intros S C key idx printed.
  apply red_spec_to_string_prim. symmetry. exact printed.
Qed.

(* No demand for Heap.indom_equiv_binds. The premise speaks about
   the actual object_property immediately used by the default probe. *)
Theorem lookup : forall S C (l : object_loc) (key s : string) (idx : int),
  object_method object_get_own_prop_ S l builtin_get_own_prop_string ->
  object_property S l key None ->
  object_prim_value S l s ->
  JsNumber.to_int32 (JsNumber.from_string key) = idx ->
  JsNumber.to_string (JsNumber.of_int (abs idx)) = key ->
  red_spec S C (spec_object_get_own_prop l key) (ret S (answer s idx)).
Proof.
  intros S C l key s idx method plain boxed parsed printed.
  apply (@red_spec_object_get_own_prop S C l key builtin_get_own_prop_string).
  exact method.
  apply (@red_spec_object_get_own_prop_string S C l key
    (ret S (answer s idx)) (ret S full_descriptor_undef)).
  apply (@red_spec_object_get_own_prop_1_default S C l key None).
  exact plain. apply red_spec_object_get_own_prop_2_none.
  apply (@red_spec_object_get_own_prop_string_1_undef S S C l key (ret S idx)).
  apply decode. exact parsed.
  apply (@red_spec_object_get_own_prop_string_2 S S C l key idx (out_ter S key)).
  apply encode. exact printed.
  apply (@red_spec_object_get_own_prop_string_3_same S S C l s key).
  exact boxed.
  apply (@red_spec_object_get_own_prop_string_4 S C key s (ret S idx)).
  apply decode. exact parsed.
  apply (@red_spec_object_get_own_prop_string_5 S S C s idx (String.length s)).
  reflexivity. apply last_step.
Qed.

Theorem observed : forall S C (l : object_loc) (key s : string) (idx : int),
  object_method object_get_own_prop_ S l builtin_get_own_prop_string ->
  object_property S l key None ->
  object_prim_value S l s ->
  JsNumber.to_int32 (JsNumber.from_string key) = idx ->
  JsNumber.to_string (JsNumber.of_int (abs idx)) = key ->
  @ex full_descriptor (fun d =>
    red_spec S C (spec_object_get_own_prop l key) (ret S d) /\
    project d = projected (octets s) idx).
Proof.
  intros S C l key s idx method plain boxed parsed printed.
  exists (answer s idx). split.
  exact (@lookup S C l key s idx method plain boxed parsed printed).
  apply projection.
Qed.

End SourceStringRule.

Print Assumptions SourceStringRule.projection.
Print Assumptions SourceStringRule.last_step.
Print Assumptions SourceStringRule.decode.
Print Assumptions SourceStringRule.encode.
Print Assumptions SourceStringRule.lookup.
Print Assumptions SourceStringRule.observed.
