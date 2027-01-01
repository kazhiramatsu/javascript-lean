(* Checks at the pinned Coq boundary.  This file uses no new parameters.
   The three constants from JsNumber remain abstract in the conclusions. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Setoids.Setoid.
Require Import JsPreliminary.
Require Flocq.Appli.Fappli_IEEE Flocq.Appli.Fappli_IEEE_bits.

Module SourceBits.

Definition word : JsNumber.number -> Z := Fappli_IEEE_bits.bits_of_b64.
Definition readWord : Z -> JsNumber.number := Fappli_IEEE_bits.b64_of_bits.

Theorem range64 : forall n, (0 <= word n < 2^(52+11+1))%Z.
Proof.
  intro n. unfold word, Fappli_IEEE_bits.bits_of_b64.
  apply Fappli_IEEE_bits.bits_of_binary_float_range; reflexivity.
Qed.

Theorem read_word : forall n, readWord (word n) = n.
Proof.
  intro n. unfold word, readWord, Fappli_IEEE_bits.b64_of_bits,
    Fappli_IEEE_bits.bits_of_b64.
  exact (@Fappli_IEEE_bits.binary_float_of_bits_of_binary_float
    52 11 (refl_equal _) (refl_equal _) (refl_equal _) n).
Qed.

Theorem word_read : forall w, (0 <= w < 2^(52+11+1))%Z -> word (readWord w) = w.
Proof.
  intros w H. unfold word, readWord, Fappli_IEEE_bits.b64_of_bits,
    Fappli_IEEE_bits.bits_of_b64.
  exact (@Fappli_IEEE_bits.bits_of_binary_float_of_bits
    52 11 (refl_equal _) (refl_equal _) (refl_equal _) w H).
Qed.

Theorem word_eq : forall x y, word x = word y <-> x = y.
Proof.
  intros x y. split.
  intro H. apply (f_equal readWord) in H.
  rewrite read_word in H. rewrite read_word in H. assumption.
  intro H. rewrite H. reflexivity.
Qed.

Definition val (n : JsNumber.number) := value_prim (prim_number n).

Theorem truth_word : forall x, convert_number_to_bool x = true <->
  ~(word x = word JsNumber.zero \/ word x = word JsNumber.neg_zero \/
    word x = word JsNumber.nan).
Proof.
  intro x. repeat rewrite word_eq. unfold convert_number_to_bool.
  case_if; intuition congruence.
Qed.

Theorem strict_word : forall x y, strict_equality_test (val x) (val y) = true <->
  ~(word x = word JsNumber.nan) /\ ~(word y = word JsNumber.nan) /\
    (word x = word y \/
     (word x = word JsNumber.zero /\ word y = word JsNumber.neg_zero) \/
     (word x = word JsNumber.neg_zero /\ word y = word JsNumber.zero)).
Proof.
  intros x y. repeat rewrite word_eq.
  cbv beta iota zeta delta [strict_equality_test equality_test_for_same_type
    type_of type_of_prim val].
  repeat case_if; try rewrite decide_def; try case_if; intuition congruence.
Qed.

Theorem same_word : ~(word JsNumber.zero = word JsNumber.neg_zero) ->
  forall x y, same_value (val x) (val y) <-> word x = word y.
Proof.
  intros H x y. rewrite word_eq in H. rewrite word_eq.
  cbv beta iota zeta delta [same_value type_of type_of_prim val].
  repeat case_if; intuition congruence.
Qed.

(* These two quiet NaNs differ solely in the low bit of the payload. *)
Definition q0 : JsNumber.number :=
  @Fappli_IEEE.B754_nan 53 1024 false
    (exist _ 2251799813685248%positive (refl_equal true)).
Definition q1 : JsNumber.number :=
  @Fappli_IEEE.B754_nan 53 1024 false
    (exist _ 2251799813685249%positive (refl_equal true)).

Theorem payloads : word q0 = 9221120237041090560%Z /\
                   word q1 = 9221120237041090561%Z.
Proof. split; reflexivity. Qed.

Theorem some_strict_self :
  strict_equality_test (val q0) (val q0) = true \/
  strict_equality_test (val q1) (val q1) = true.
Proof.
  rewrite strict_word. rewrite strict_word.
  destruct payloads as [H0 H1].
  destruct (classicT (word q0 = word JsNumber.nan)); intuition congruence.
Qed.

Theorem different_payloads : ~(word JsNumber.zero = word JsNumber.neg_zero) ->
  ~same_value (val q0) (val q1).
Proof.
  intro H. rewrite (@same_word H q0 q1).
  destruct payloads as [H0 H1]. congruence.
Qed.

End SourceBits.

Print Assumptions SourceBits.range64.
Print Assumptions SourceBits.read_word.
Print Assumptions SourceBits.word_read.
Print Assumptions SourceBits.word_eq.
Print Assumptions SourceBits.truth_word.
Print Assumptions SourceBits.strict_word.
Print Assumptions SourceBits.same_word.
Print Assumptions SourceBits.payloads.
Print Assumptions SourceBits.some_strict_self.
Print Assumptions SourceBits.different_payloads.
