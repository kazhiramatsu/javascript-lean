(* String object GetOwnProperty, JsPrettyRules.v:5067-5110. *)
Require Import JsPreliminary JsPrettyInterm JsPrettyRules JsCommon JsInit.
Open Scope string_scope.

Module SourceString.

(* Two false statements in the historical TLC LibInt.v. These are
   independent refutations, with no appeal to either declaration. *)
Theorem absolute_minus_one : abs (-1)%Z = 1%nat.
Proof.
  apply Nat2Z.inj. rewrite Zabs2Nat.id_abs.
  rewrite Z.abs_neq. reflexivity. unfold Z.le. discriminate.
Qed.

Theorem no_abs_le : ~(forall (a:int) (b:nat), a <= b -> abs a <= b).
Proof.
  intro H.
  assert (L : (-1)%Z <= (0%nat:int)).
    rewrite le_zarith. rewrite my_Z_of_nat_def. unfold Z.le. discriminate.
  pose proof (@H (-1)%Z 0%nat L) as wrong.
  rewrite absolute_minus_one in wrong. rewrite le_peano in wrong. inversion wrong.
Qed.

Theorem no_nat_int_eq : ~(forall (n:int) (m:nat), m = abs n -> m = n :> int).
Proof.
  intro H.
  pose proof (@H (-1)%Z 1%nat (eq_sym absolute_minus_one)) as wrong.
  rewrite my_Z_of_nat_def in wrong. discriminate.
Qed.

Definition key := "2147483648".
Definition minimum : int := (-2147483648)%Z.
Definition sample := "ab".
Definition empty_result :=
  full_descriptor_some (attributes_data_intro EmptyString false true false).
Definition parse_signed := JsNumber.to_int32 (JsNumber.from_string key) = minimum.
Definition format_magnitude := JsNumber.to_string (JsNumber.of_int 2147483648%Z) = key.

Theorem magnitude : (abs minimum : int) = 2147483648%Z.
Proof.
  rewrite my_Z_of_nat_def. rewrite Zabs2Nat.id_abs.
  rewrite Z.abs_neq. reflexivity. unfold Z.le. discriminate.
Qed.

Theorem slice_empty : string_sub sample minimum 1 = EmptyString.
Proof.
  unfold string_sub, sample.
  assert (U : abs 1%Z = 1%nat).
    apply Nat2Z.inj. rewrite Zabs2Nat.id_abs. rewrite Z.abs_eq.
    reflexivity. unfold Z.le. discriminate.
  rewrite U.
  pose proof magnitude as H. rewrite my_Z_of_nat_def in H.
  destruct (abs minimum) as [|[|n]].
  discriminate H. discriminate H. destruct n; reflexivity.
Qed.

Theorem last_step : forall S C,
  red_spec S C (spec_string_get_own_prop_6 sample minimum (String.length sample))
    (ret S empty_result).
Proof.
  intros S C. unfold empty_result. rewrite <- slice_empty.
  apply red_spec_object_get_own_prop_string_6_inbounds.
  rewrite gt_zarith. rewrite my_Z_of_nat_def. reflexivity.
Qed.

Theorem from_index : forall S C,
  red_spec S C (spec_string_get_own_prop_5 sample (ret S minimum)) (ret S empty_result).
Proof.
  intros S C.
  apply (@red_spec_object_get_own_prop_string_5 S S C sample minimum (String.length sample)).
  reflexivity. apply last_step.
Qed.

Theorem decode : parse_signed -> forall S C,
  red_spec S C (spec_to_int32 key) (ret S minimum).
Proof.
  intros H S C. unfold parse_signed in H. rewrite <- H.
  apply (@red_spec_to_int32 S C key (out_ter S (JsNumber.from_string key))).
  apply red_spec_to_number_prim. reflexivity.
  apply red_spec_to_int32_1.
Qed.

Theorem encode : format_magnitude -> forall S C,
  red_expr S C (spec_to_string (abs minimum)) (out_ter S key).
Proof.
  intros H S C. apply red_spec_to_string_prim.
  change (key = JsNumber.to_string (JsNumber.of_int (abs minimum))).
  rewrite magnitude. symmetry. exact H.
Qed.

Definition box :=
  object_with_get_own_property
    (object_with_primitive_value (object_new null "String") sample)
    builtin_get_own_prop_string.
Definition address := object_loc_normal 1%nat.
Definition store := snd (object_alloc state_initial box).

Theorem allocated : object_alloc state_initial box = (address, store).
Proof. reflexivity. Qed.

Theorem binding : object_binds store address box.
Proof.
  change (Heap.binds (Heap.write object_heap_initial address box) address box).
  apply Heap.binds_write_eq.
Qed.

Theorem missing : object_property store address key None.
Proof.
  exists (@Heap.empty string attributes). split.
  exists box. split. exact binding. reflexivity.
  symmetry. rewrite <- Heap.not_indom_equiv_read_option.
  intro H. unfold Heap.indom in H. rewrite Heap.dom_empty in H.
  destruct (set_in_empty_inv H).
Qed.

Theorem plain : forall C,
  red_spec store C (spec_object_get_own_prop_1 builtin_get_own_prop_default address key)
    (ret store full_descriptor_undef).
Proof.
  intro C. apply (@red_spec_object_get_own_prop_1_default store C address key None).
  exact missing. apply red_spec_object_get_own_prop_2_none.
Qed.

Theorem lookup : parse_signed -> format_magnitude -> forall C,
  red_spec store C (spec_object_get_own_prop address key) (ret store empty_result).
Proof.
  intros H P C.
  apply (@red_spec_object_get_own_prop store C address key builtin_get_own_prop_string).
  exists box. split. exact binding. reflexivity.
  apply (@red_spec_object_get_own_prop_string store C address key
    (ret store empty_result) (ret store full_descriptor_undef)).
  apply plain.
  apply (@red_spec_object_get_own_prop_string_1_undef store store C address key
    (ret store minimum)).
  apply decode. exact H.
  apply (@red_spec_object_get_own_prop_string_2 store store C address key minimum
    (out_ter store key)).
  apply encode. exact P.
  apply (@red_spec_object_get_own_prop_string_3_same store store C address sample key).
  exists box. split. exact binding. reflexivity.
  apply (@red_spec_object_get_own_prop_string_4 store C key sample (ret store minimum)).
  apply decode. exact H.
  apply from_index.
Qed.

End SourceString.
Print Assumptions SourceString.absolute_minus_one.
Print Assumptions SourceString.no_abs_le.
Print Assumptions SourceString.no_nat_int_eq.
Print Assumptions SourceString.magnitude.
Print Assumptions SourceString.slice_empty.
Print Assumptions SourceString.last_step.
Print Assumptions SourceString.from_index.
Print Assumptions SourceString.decode.
Print Assumptions SourceString.encode.
Print Assumptions SourceString.allocated.
Print Assumptions SourceString.binding.
Print Assumptions SourceString.missing.
Print Assumptions SourceString.plain.
Print Assumptions SourceString.lookup.
