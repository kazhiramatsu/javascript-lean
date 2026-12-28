import ObjectRegExpFold

/-! A closed fragment of the Unicode 17 common and simple case
fold relation. Extend RegExpFold with U+00C9, whose C mapping is
U+00E9. There are no other C or S records targeting either extra.
Every point consumes one UTF-16 code unit on this domain. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSetFold
open Values (Text)
open Strings.Iteration (split)
open RegExpUnicode (points offset)
open RegExpFold (Capital Lower)

def Allowed (c : Nat) := RegExpFold.Allowed c ∨ c = 0x00c9 ∨ c = 0x00e9
instance (c : Nat) : Decidable (Allowed c) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))
def admits (s : Text) := s.all fun c => decide (Allowed c)

theorem small (ok : Allowed c) : c < 0xD800 := by
  rcases ok with old | eq | eq
  · exact RegExpFold.small old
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

def simple (c : Nat) : Nat := if c = 0x00c9 then 0x00e9 else RegExpFold.simple c
def canon (ignoreCase : Bool) (c : Nat) := if ignoreCase then simple c else c

theorem unchanged_ascii (ok : RegExpFold.Allowed c) : simple c = RegExpFold.simple c := by
  apply ite_eq_right
  intro eq
  subst c
  exact (show ¬RegExpFold.Allowed 0x00c9 by decide) ok

theorem enters (ok : Allowed c) : simple c < 128 ∨ simple c = 0x00e9 := by
  rcases ok with old | eq | eq
  · rw [unchanged_ascii old];exact Or.inl (RegExpFold.folded_ascii old)
  · subst c;exact Or.inr rfl
  · subst c;exact Or.inr rfl

theorem stable (ok : Allowed c) : simple (simple c) = simple c := by
  rcases ok with old | eq | eq
  · rw [unchanged_ascii old,unchanged_ascii (.inl (RegExpFold.folded_ascii old))]
    exact RegExpFold.fold_fixed c
  · subst c;rfl
  · subst c;rfl

theorem cases_checked : simple 0x017f = 115 ∧ simple 0x212a = 107 ∧
    simple 0x00c9 = 0x00e9 ∧ simple 0x00e9 = 0x00e9 :=
  ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Objects.RegExpSetFold
