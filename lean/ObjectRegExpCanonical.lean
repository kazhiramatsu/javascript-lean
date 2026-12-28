import ObjectRegExpWalk
import ObjectRegExpOffsets

/-! ECMA-262 (2025) §§22.2.2.4.1, 22.2.2.7.3 and 22.2.2.9.3.
The supported alphabet is ASCII together with the two other characters
whose Unicode simple/common fold is ASCII. It contains no surrogates.
The mapping is the restriction of Unicode 17 CaseFolding.txt (C and S
records, SHA256 ff8d8fefbf123574205085d6714c36149eb946d717a0c585c27f0f4ef58c4183).
All matching and indexing below is confined to this domain. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpFold
open Values (Text)
open Strings.Iteration (split)
open RegExpUnicode (points offset)

def Allowed (c : Nat) := c < 128 ∨ c = 0x017F ∨ c = 0x212A
instance (c : Nat) : Decidable (Allowed c) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))
def admits (s : Text) := s.all fun c => decide (Allowed c)

theorem small (ok : Allowed c) : c < 0xD800 := by
  rcases ok with bound | eq | eq
  · exact Nat.lt_trans bound (by decide)
  · subst c;decide
  · subst c;decide

theorem singletons (ok : admits s = true) : split s = s.map (fun u => [u]) := by
  unfold admits at ok
  induction s with
  | nil => rfl
  | cons u xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨bounded,rest⟩ := Bool.and_eq_true_iff.mp ok
    have low := small (of_decide_eq_true bounded)
    cases xs with
    | nil => rfl
    | cons v xs =>
      have no : ¬Text.SurrogatePair u v := fun h => Nat.not_le_of_gt low h.1
      rw [split,ite_eq_right no,ih rest];rfl

theorem unchanged (ok : admits s = true) : points (split s) = s := by
  rw [singletons ok]
  clear ok
  induction s with
  | nil => rfl
  | cons c cs ih => exact congrArg (List.cons c) ih

theorem exact_offset (ok : admits s = true) (bound : i ≤ s.length) :
    offset (split s) i = i := by
  rw [singletons ok]
  clear ok
  induction s generalizing i with
  | nil =>
    have z : i = 0 := Nat.eq_zero_of_le_zero bound
    rw [z];rfl
  | cons c cs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change offset (cs.map (fun u => [u])) i + 1 = i + 1
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ bound))

abbrev Capital (c : Nat) := 65 ≤ c ∧ c ≤ 90
abbrev Lower (c : Nat) := 97 ≤ c ∧ c ≤ 122

def simple (c : Nat) : Nat :=
  if Capital c then c+32
  else if c = 0x017F then 115
  else if c = 0x212A then 107
  else c

-- Without u or v, U+017F uppercases to ASCII S and is kept unchanged
-- by step 9. U+212A is already uppercase.
def legacy (c : Nat) := if Lower c then c-32 else c

inductive Alphabet where
  | units | unicode | sets
  deriving DecidableEq, Repr, Lean.ToExpr

def canon (a : Alphabet) (fold : Bool) (c : Nat) : Nat :=
  if fold then match a with
    | .units => legacy c
    | .unicode | .sets => simple c
  else c

def word (a : Alphabet) (fold : Bool) (c : Nat) :=
  Strings.WordPattern.word c || Strings.WordPattern.word (canon a fold c)

theorem folded_ascii (ok : Allowed c) : simple c < 128 := by
  rw [simple]
  split
  next cap => exact Nat.lt_of_le_of_lt (Nat.add_le_add_right cap.2 32) (by decide)
  next =>
    split
    · decide
    next noLong =>
      split
      · decide
      next noKelvin =>
        rcases ok with bound | h | h
        · exact bound
        · exact False.elim (noLong h)
        · exact False.elim (noKelvin h)

theorem extras (a : Alphabet) (fold : Bool) :
    word a fold 0x017F = (fold && decide (a ≠ .units)) ∧
    word a fold 0x212A = (fold && decide (a ≠ .units)) := by
  cases a <;> cases fold <;> exact ⟨rfl,rfl⟩

theorem letters (c : Nat) (upper : Capital c) :
    canon .unicode true c = c+32 ∧ canon .units true (c+32) = c := by
  have lower : Lower (c+32) :=
    ⟨Nat.add_le_add_right upper.1 32,Nat.add_le_add_right upper.2 32⟩
  exact ⟨ite_eq_left upper,(ite_eq_left lower).trans (Nat.add_sub_cancel ..)⟩

end JsProof.Objects.RegExpFold
