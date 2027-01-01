import JSourceIndexSplit

/-! Decimal spellings produced by Nat.repr are parsed exactly. This
includes the reader's underscore-aware state machine, restricted here to
ordinary decimal characters. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Values Test262
set_option exponentiation.threshold 4096

private theorem allDigits (x : Nat) (c : Char) (h : c ∈ x.repr.toList) :
    c.isDigit = true :=
  Nat.isDigit_of_mem_toDigits (by decide : 0 < 10) (by decide) (Nat.toList_repr ▸ h)

theorem NumberInput.no_digit {c : Char} (h : c.isDigit = false) (x : Nat) :
    c ∉ x.repr.toList := fun hit => by rw [allDigits _ _ hit] at h; cases h

theorem NumberInput.no_start {c : Char} {pat : String}
    (h : c.isDigit = false) (hit : c ∈ pat.toList) (x : Nat) :
    x.repr.startsWith pat = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact NumberInput.no_digit h x ((String.startsWith_string_iff.mp yes).mem hit)

theorem NumberInput.folded (x : Nat) : x.repr.toLower = x.repr := by
  apply String.toList_injective
  rw [String.toLower,String.toList_map]
  have point (c : Char) (hit : c ∈ x.repr.toList) : c.toLower = id c := by
    have d := allDigits x c hit
    rw [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at d
    have bound : ¬ (c.val ≥ 'A'.val ∧ c.val ≤ 'Z'.val) :=
      fun e => (by decide : ¬ 'A'.val ≤ '9'.val) (UInt32.le_trans e.1 d.2)
    rw [Char.toLower,dite_eq_right bound]
    rfl
  rw [List.map_congr_left point,List.map_id]

private theorem visitDigits {β : Type} (xs : List Char) (init final : β)
    (f : Char → β → Id (ForInStep β))
    (always : ∀ c, c ∈ xs → ∀ b, f c b = pure (.yield final))
    (used : xs ≠ [] ∨ init = final) :
    forIn xs init f = pure final := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil,used.resolve_left (fun no => no rfl)]
  | cons c cs ih =>
    rw [List.forIn_cons,always c (.head _) init]
    exact ih final (fun d h => always d (.tail _ h)) (.inr rfl)

private theorem naturalDigits (x : Nat) : x.repr.toSlice.isNat = true := by
  simp only [String.Slice.isNat,String.Slice.forIn_eq_forIn_toList,String.copy_toSlice]
  rw [visitDigits x.repr.toList _ (none,true)]
  · rfl
  · intro c hit b
    have ne : c ≠ '_' := fun eq =>
      NumberInput.no_digit (c := '_') (by decide) x (eq ▸ hit)
    rw [ite_eq_right ne,ite_eq_left (allDigits x c hit)]
  · exact .inl (Nat.toList_repr.symm ▸ Nat.toDigits_ne_nil)

private theorem readDigits (xs : List Char) (safe : '_' ∉ xs) (init : Nat) :
    xs.foldl (fun n c => if c = '_' then n else n * 10 + (c.toNat - '0'.toNat)) init =
      Nat.ofDigitChars 10 xs init := by
  rw [Nat.ofDigitChars_eq_foldl]
  induction xs generalizing init with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons,List.foldl_cons,ite_eq_right (fun (e : c = '_') => safe (e ▸ List.mem_cons_self)),
      Nat.mul_comm init,ih (fun h => safe (.tail _ h))]

theorem NumberInput.magnitude (x : Nat) : x.repr.toNat? = some x := by
  rw [String.toNat?,String.Slice.toNat?,ite_eq_left (naturalDigits x),
    String.Slice.foldl_eq_foldl_toList,String.copy_toSlice,Nat.toList_repr,
    readDigits _ Nat.underscore_not_in_toDigits,Nat.ofDigitChars_ten_toDigits]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.NumberInput.no_digit
#print axioms JsProof.JSCert.Source.NumberInput.no_start
#print axioms JsProof.JSCert.Source.NumberInput.folded
#print axioms JsProof.JSCert.Source.NumberInput.magnitude
