import ObjectStringReplace

/-! ECMA-262 (2025) §§22.2.2, 22.2.7.2 and 22.2.9.1.
A nonempty concatenation of ordinary ASCII PatternCharacters has one
possible match at each start in non-Unicode, case-sensitive mode.
There are no capture groups, assertions, alternatives or quantifiers.
For a global matcher, endIndex becomes the next lastIndex. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.LiteralPattern
open Values (Text)
open Replacement (Mode Matches positions)

def plain (u : Nat) :=
  decide (u = 44 ∨ 48 ≤ u ∧ u ≤ 57 ∨ 65 ≤ u ∧ u ≤ 90 ∨ 97 ≤ u ∧ u ≤ 122)

def accepts (q : Text) := !q.isEmpty && q.all plain

inductive Consumes : Text → Text → Text → Prop where
  | empty : Consumes [] rest rest
  | atom : plain c = true → Consumes q input tail → Consumes (c :: q) (c :: input) tail

def At (s q : Text) (i : Nat) :=
  i ≤ s.length ∧ ∃ rest, Consumes q (s.drop i) rest

def First (s q : Text) (start i : Nat) :=
  start ≤ i ∧ At s q i ∧ ∀ j, start ≤ j → j < i → ¬At s q j

inductive Attempts (s q : Text) : Mode → Nat → List Nat → Prop where
  | fail : (∀ i, start ≤ i → ¬At s q i) → Attempts s q m start []
  | found : First s q start i → Attempts s q .once start [i]
  | yieldMatch : First s q start i → Attempts s q .all (i + q.length) rest →
      Attempts s q .all start (i :: rest)

variable {s q : Text} {m : Mode} {i start : Nat} {is : List Nat}

theorem Consumes.prefix (ok : Consumes q s tail) :
    q.length ≤ s.length ∧ s.take q.length = q := by
  induction ok with
  | empty => exact ⟨Nat.zero_le _,rfl⟩
  | atom _ _ ih => exact ⟨Nat.succ_le_succ ih.1,congrArg (List.cons _) ih.2⟩

theorem consumes (ok : q.all plain = true) (tail : Text) : Consumes q (q ++ tail) tail := by
  induction q with
  | nil => exact .empty
  | cons _ _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .atom ok.1 (ih ok.2)

theorem at_iff (literal : accepts q = true) : At s q i ↔ Occurrence.At s q i := by
  constructor
  · rintro ⟨le,tail,read⟩
    obtain ⟨bound,want⟩ := read.prefix
    rw [List.length_drop] at bound
    refine ⟨?_,want⟩
    exact Nat.le_trans (Nat.add_le_add_left bound i) (Nat.le_of_eq (Nat.add_sub_of_le le))
  · intro hit
    refine ⟨Occurrence.bounded hit,(s.drop i).drop q.length,?_⟩
    have proof := consumes ((Bool.and_eq_true ..).mp literal).2 ((s.drop i).drop q.length)
    have entire := List.take_append_drop q.length (s.drop i)
    rw [hit.2] at entire
    rw [entire] at proof
    exact proof

theorem first_iff (literal : accepts q = true) :
    First s q start i ↔ Replacement.First s q start i := by
  constructor
  · rintro ⟨lo,found,none⟩
    exact ⟨lo,(at_iff literal).mp found,fun j a b x => none j a b ((at_iff literal).mpr x)⟩
  · rintro ⟨lo,found,none⟩
    exact ⟨lo,(at_iff literal).mpr found,fun j a b x => none j a b ((at_iff literal).mp x)⟩

theorem advance (ok : accepts q = true) (i : Nat) : Replacement.next q i = i + q.length := by
  cases q with
  | nil => cases ok
  | cons hd tl => exact congrArg (i + ·) (Nat.max_eq_right (show 1 ≤ (hd :: tl).length from Nat.zero_lt_succ _))

theorem attempts_iff (ok : accepts q = true) :
    Attempts s q m start is ↔ Matches s q m start is := by
  constructor
  · intro exec
    induction exec with
    | fail absent => exact .done fun i lo hit => absent i lo ((at_iff ok).mpr hit)
    | found yes => exact .one ((first_iff ok).mp yes)
    | yieldMatch yes _ ih =>
      apply Matches.more ((first_iff ok).mp yes)
      rw [advance ok];exact ih
  · intro proof
    induction proof with
    | done absent => exact .fail fun i lo hit => absent i lo ((at_iff ok).mp hit)
    | one yes => exact .found ((first_iff ok).mpr yes)
    | more yes _ ih => rw [advance ok] at ih;exact .yieldMatch ((first_iff ok).mpr yes) ih

theorem positions_iff (ok : accepts q = true) :
    positions m s q = is ↔ Attempts s q m 0 is :=
  Replacement.positions_iff.trans (attempts_iff ok).symm

end JsProof.Objects.Strings.LiteralPattern
