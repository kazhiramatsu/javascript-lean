(* Independent laws for the pinned TLC statements in LibInt.v:514-525
   and for JSCert's actual Shared.string_sub. The native Z versions do
   not need the order relation extensionality lemmas used by TLC. *)
Require Import Coq.Lists.List.
Require Import Shared.

Module SourceStringLaw.

Theorem native_interval : forall (a : Z) (b : nat),
  Peano.le (Z.abs_nat a) b <->
    (Z.le (Z.opp (Z.of_nat b)) a /\ Z.le a (Z.of_nat b)).
Proof.
  intros a b. rewrite Nat2Z.inj_le. rewrite Zabs2Nat.id_abs.
  apply Z.abs_le.
Qed.

Theorem native_sign : forall (n : Z) (m : nat),
  m = Z.abs_nat n -> (Z.of_nat m = n <-> Z.le 0%Z n).
Proof.
  intros n m H. rewrite H. rewrite Zabs2Nat.id_abs.
  apply Z.abs_eq_iff.
Qed.

(* The same results in TLC notation. Each iff gives an exact domain. *)
Theorem absolute_iff : forall (a : int) (b : nat),
  abs a <= b <-> (Z.opp (b:int) <= a /\ a <= b).
Proof.
  intros a b. rewrite le_peano. rewrite le_zarith.
  rewrite my_Z_of_nat_def. apply native_interval.
Qed.

Theorem same_sign_iff : forall (n : int) (m : nat),
  m = abs n -> ((m : int) = n <-> 0%Z <= n).
Proof.
  intros n m H. rewrite le_zarith. rewrite my_Z_of_nat_def.
  exact (@native_sign n m H).
Qed.

Theorem abs_le_bounded : forall (a : int) (b : nat),
  Z.opp (b:int) <= a -> a <= b -> abs a <= b.
Proof.
  intros a b lo hi. apply (proj2 (@absolute_iff a b)).
  split. exact lo. exact hi.
Qed.

Theorem nat_int_eq_nonnegative : forall (n : int) (m : nat),
  0%Z <= n -> m = abs n -> m = n :> int.
Proof.
  intros n m lo same. exact ((proj2 (@same_sign_iff n m same)) lo).
Qed.

(* Expose the source alphabet. Each element is a Coq ascii. *)
Fixpoint octets (s : string) : list Ascii.ascii :=
  match s with
  | EmptyString => nil
  | String c tail => cons c (octets tail)
  end.

Theorem octets_length : forall s,
  List.length (octets s) = String.length s.
Proof.
  induction s as [|c s IH]. reflexivity.
  simpl. rewrite IH. reflexivity.
Qed.

Theorem slice : forall s i n,
  octets (String.substring i n s) = List.firstn n (List.skipn i (octets s)).
Proof.
  induction s as [|c s IH]; intros i n.
  destruct i; destruct n; reflexivity.
  destruct i as [|i].
  destruct n as [|n]. reflexivity.
  simpl. f_equal. exact (IH 0%nat n).
  exact (IH i n).
Qed.

Theorem source_sub : forall s i n,
  octets (string_sub s i n) = List.firstn (abs n) (List.skipn (abs i) (octets s)).
Proof.
  intros s i n. unfold string_sub. apply slice.
Qed.

Theorem nonnegative : forall s i n,
  Z.le 0%Z i -> Z.le 0%Z n ->
  octets (string_sub s i n) =
    List.firstn (Z.to_nat n) (List.skipn (Z.to_nat i) (octets s)).
Proof.
  intros s i n hi hn. rewrite source_sub.
  rewrite (Zabs2Nat.abs_nat_nonneg n hn).
  rewrite (Zabs2Nat.abs_nat_nonneg i hi).
  reflexivity.
Qed.

End SourceStringLaw.

Print Assumptions SourceStringLaw.native_interval.
Print Assumptions SourceStringLaw.native_sign.
Print Assumptions SourceStringLaw.absolute_iff.
Print Assumptions SourceStringLaw.same_sign_iff.
Print Assumptions SourceStringLaw.abs_le_bounded.
Print Assumptions SourceStringLaw.nat_int_eq_nonnegative.
Print Assumptions SourceStringLaw.octets_length.
Print Assumptions SourceStringLaw.slice.
Print Assumptions SourceStringLaw.source_sub.
Print Assumptions SourceStringLaw.nonnegative.
