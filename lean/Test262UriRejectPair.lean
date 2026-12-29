import Test262UriRejectHelper

/-!
One proof for every invalid continuation position. Any preceding A0 bytes are valid continuations. Once the offending escaped byte is reached, no following suffix can repair it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriReject
open JsProof.Values
open UriCodec (Mode escape Malformed)

def pad : Nat → Text
  | 0 => []
  | n+1 => [37,65,48] ++ pad n

theorem pad_length (k : Nat) : (pad k).length = k*3 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [pad,List.length_append,ih,Nat.succ_mul,Nat.add_comm]
    rfl

theorem pad_valid (k : Nat) : Text.Valid (pad k) := by
  induction k with
  | zero => exact fun _ bad => by cases bad
  | succ n ih =>
    rw [pad,Text.valid_append]
    exact ⟨((Objects.Strings.allowed_iff (s:=[37,65,48])).mp rfl).1,ih⟩

theorem bad_follow (small : c < 256) (outside : c < 128 ∨ 192 ≤ c) (enough : k < n) :
    UriCodec.pull n value (pad k ++ (escape c ++ suffix)) = none := by
  induction k generalizing n value with
  | zero =>
    cases n with
    | zero => cases enough
    | succ n =>
      have ill : ¬ (128 ≤ c ∧ c < 192) :=
        fun h => outside.elim (Nat.not_lt_of_ge h.1) (fun hi => Nat.not_lt_of_ge hi h.2)
      exact UriCodec.pull_invalid (UriCodec.octet_escape small) ill
  | succ k ih =>
    cases n with
    | zero => cases enough
    | succ n =>
      rw [pad,List.append_assoc]
      change UriCodec.pull (n+1) value (37::65::48::_) = none
      rw [UriCodec.pull_next (u:=160) rfl (by decide)]
      exact ih (Nat.lt_of_succ_lt_succ enough)

def compose (b k c : Nat) (suffix : Text) :=
  escape b ++ (pad k ++ (escape c ++ suffix))

def broken (b k : Nat) : Bool :=
  match UriCodec.lead b with
  | some l => decide (192 ≤ b ∧ b < 256 ∧ k < l.more)
  | none => false

theorem breaks (ok : broken b k = true) (small : c < 256) (outside : c < 128 ∨ 192 ≤ c) :
    Malformed ((compose b k c suffix).drop 1) := by
  rw [broken] at ok
  split at ok
  next l start =>
    obtain ⟨lo,hi,less⟩ := of_decide_eq_true ok
    exact .missing (UriCodec.octet_escape hi)
      (Nat.le_trans (by decide : 128 ≤ 192) lo) (UriCodec.lead_iff.mp start)
      (bad_follow small outside less)
  next => cases ok

theorem pair (m : Mode) (ok : broken b k = true) (small : c < 256)
    (outside : c < 128 ∨ 192 ≤ c) (tail : Objects.Strings.allowed suffix = true)
    (bound : k ≤ 2 ∧ suffix.length ≤ 6) :
    Reject m (compose b k c suffix) := by
  have lt : b < 256 := by
    rw [broken] at ok
    split at ok
    next => exact (of_decide_eq_true ok).2.1
    next => cases ok
  have valid : Text.Representable (compose b k c suffix) := by
    constructor
    · rw [compose,Text.valid_append,Text.valid_append,Text.valid_append]
      exact ⟨(format lt).2.2,pad_valid _,(format small).2.2,(Objects.Strings.allowed_iff.mp tail).1⟩
    · rw [compose,List.length_append,List.length_append,List.length_append,pad_length]
      have sz := Nat.add_le_add (Nat.mul_le_mul_right 3 bound.1)
        (Nat.add_le_add_left bound.2 3)
      exact Nat.le_trans (Nat.add_le_add_left sz 3) (by decide)
  exact ⟨convert valid,.fail (breaks (suffix:=suffix) ok small outside)⟩

end JsProof.Test262.UriReject
