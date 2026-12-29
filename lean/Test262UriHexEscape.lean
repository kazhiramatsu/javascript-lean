import Test262UriHexRange

/-!
Into the first escape, inject a single malformed nibble. Into continuation escapes, inject two matching invalid units. The failure is forced regardless of the checked trailing text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriHex
open JsProof.Values
open UriCodec (Mode escape Malformed)
open UriReject (Ready Reject Caught Repeated pad)

inductive Hole where
  | first
  | second
  | continuation (b k : Nat) (suffix : Text)
  deriving Repr,DecidableEq,Lean.ToExpr

def Hole.two : Hole → Bool
  | .continuation .. => true
  | _ => false

def Hole.argument (u : Nat) : Hole → Text
  | .first => [37,u,49]
  | .second => [37,49,u]
  | .continuation b k s => escape b ++ (pad k ++ (37::u::u::s))

def Hole.approved : Hole → Bool
  | .first | .second => true
  | .continuation b k s =>
    UriReject.broken b k && Objects.Strings.allowed s && decide (k ≤ 2 ∧ s.length ≤ 6)

def Generated (x : Hole) (u : Nat) :=
  StringUnits.Available ∧ Objects.Strings.Series.Singleton u ∧
    (x.two = true → Objects.Strings.Series.Singleton u ∧
      Text.Valid [u,u] ∧ [u,u].length = 2)

theorem generated (x : Hole) (small : u < 65536) : Generated x u := by
  have one := Objects.Strings.Series.single small
  have valid := (Text.valid_singleton (u:=u)).mpr small
  exact ⟨StringUnits.available,one,fun _ =>
    ⟨one,(Text.valid_append (s:=[u]) (t:=[u])).mpr ⟨valid,valid⟩,rfl⟩⟩

theorem failed (bad : NumericText.digit 16 u = none) (lt : k < n) :
    UriCodec.pull n v (pad k ++ (37::u::u::s)) = none := by
  induction k generalizing n v with
  | zero =>
    cases n with
    | zero => cases lt
    | succ n => exact UriCodec.pull_reject (UriCodec.missing (.inl bad))
  | succ k ih =>
    cases n with
    | zero => cases lt
    | succ n =>
      rw [pad,List.append_assoc]
      change UriCodec.pull (n+1) v (37::65::48::_) = none
      rw [UriCodec.pull_next (u:=160) rfl (by decide)]
      exact ih (Nat.lt_of_succ_lt_succ lt)

private theorem cons_valid {u : Nat} {s : Text} (small : u < 65536) (ok : Text.Valid s) :
    Text.Valid (u::s) :=
  (Text.valid_append (s:=[u])).mpr ⟨Text.valid_singleton.mpr small,ok⟩

theorem reject (mode : Mode) {x : Hole} (ok : x.approved = true) (selected : Selected u) :
    Reject mode (x.argument u) := by
  obtain ⟨small,bad⟩ := selected_iff.mp selected
  cases x with
  | first =>
    have tail : Text.Valid [49] := Text.valid_singleton.mpr (by decide)
    exact ⟨UriReject.convert ⟨cons_valid (by decide) (cons_valid small tail),by
      change 3 ≤ 9007199254740991;decide⟩,.fail (.nonhex (UriCodec.missing (.inl bad)))⟩
  | second =>
    have tail : Text.Valid [u] := Text.valid_singleton.mpr small
    exact ⟨UriReject.convert ⟨cons_valid (by decide) (cons_valid (by decide) tail),by
      change 3 ≤ 9007199254740991;decide⟩,.fail (.nonhex (UriCodec.missing (.inr bad)))⟩
  | continuation b k s =>
    rw [Hole.approved,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨broken,tail⟩,prior,after⟩ := ok
    rw [UriReject.broken] at broken
    split at broken
    next lead hit =>
      obtain ⟨lo,hi,lt⟩ := of_decide_eq_true broken
      have valid : Text.Valid (Hole.argument u (.continuation b k s)) := by
        rw [Hole.argument,Text.valid_append,Text.valid_append]
        exact ⟨(UriReject.format hi).2.2,UriReject.pad_valid _,
          cons_valid (by decide) (cons_valid small (cons_valid small
          (Objects.Strings.allowed_iff.mp tail).1))⟩
      have length : (Hole.argument u (.continuation b k s)).length ≤ 9007199254740991 := by
        rw [Hole.argument,List.length_append,List.length_append,UriReject.pad_length]
        have len := Nat.add_le_add (Nat.mul_le_mul_right 3 prior)
          (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ after)))
        exact Nat.le_trans (Nat.add_le_add_left len 3) (by decide)
      exact ⟨UriReject.convert ⟨valid,length⟩,.fail (.missing (UriCodec.octet_escape hi)
        (Nat.le_trans (by decide : 128 ≤ 192) lo) (UriCodec.lead_iff.mp hit) (failed bad lt))⟩
    next => cases broken

end JsProof.Test262.UriHex
