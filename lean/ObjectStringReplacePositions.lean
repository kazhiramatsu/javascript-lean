import ObjectStringSearchLimits

/-! ECMA-262 (2025) §§6.1.4.1, 22.1.3.19 and 22.1.3.20.
All positions refer to the original UTF-16 text. The search for the
next match begins at the previous end, or one unit later when matching
the empty string. The initial fuel bound covers the final gap. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Replacement
open Values (Text)
open Occurrence (At first)

inductive Mode where
  | once | all
  deriving Repr, Lean.ToExpr, DecidableEq

def next (q : Text) (i : Nat) := i + max 1 q.length

def First (s q : Text) (start i : Nat) :=
  start ≤ i ∧ At s q i ∧ ∀ j, start ≤ j → j < i → ¬At s q j

section
variable {s q : Text} {start fuel i j : Nat} {m : Mode} {is : List Nat}

theorem first_iff : first s q start = some i ↔ First s q start i := by
  by_cases small : start ≤ s.length
  · exact Occurrence.first_iff small
  · have past := Nat.lt_of_not_ge small
    rw [first,Nat.sub_eq_zero_of_le past,Occurrence.forward]
    exact ⟨fun bad => (by cases bad),fun found =>
      False.elim (small (Nat.le_trans found.1 (Occurrence.bounded found.2.1)))⟩

theorem first_none : first s q start = none ↔ ∀ j, start ≤ j → ¬At s q j := by
  by_cases small : start ≤ s.length
  · exact Occurrence.first_none small
  · have past := Nat.lt_of_not_ge small
    rw [first,Nat.sub_eq_zero_of_le past,Occurrence.forward]
    exact ⟨fun _ _ after hit => small (Nat.le_trans after (Occurrence.bounded hit)),fun _ => rfl⟩

theorem progress (q : Text) (i : Nat) : i < next q i ∧ i + q.length ≤ next q i :=
  ⟨Nat.add_le_add_left (Nat.le_max_left 1 q.length) i,Nat.add_le_add_left (Nat.le_max_right 1 q.length) i⟩

end

inductive Matches (s q : Text) : Mode → Nat → List Nat → Prop where
  | done : (∀ j, start ≤ j → ¬At s q j) → Matches s q m start []
  | one : First s q start i → Matches s q .once start [i]
  | more : First s q start i → Matches s q .all (next q i) rest →
      Matches s q .all start (i :: rest)

def scan (s q : Text) (m : Mode) (start : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => match first s q start with
    | none => []
    | some i => match m with
      | .once => [i]
      | .all => i :: scan s q .all (next q i) n

variable {s q : Text} {start fuel i j : Nat} {m : Mode} {is : List Nat}

theorem scan_matches (q : Text) (m : Mode) (enough : s.length < start + fuel) :
    Matches s q m start (scan s q m start fuel) := by
  induction fuel generalizing start m with
  | zero =>
    exact .done (fun _ lo hit => Nat.not_lt_of_ge
      (Nat.le_trans lo (Occurrence.bounded hit)) enough)
  | succ n ih =>
    rw [scan]
    cases pos : first s q start with
    | none => exact .done (first_none.mp pos)
    | some i =>
      have hit := first_iff.mp pos
      cases m with
      | once => exact .one hit
      | all =>
        have lower : start + 1 ≤ next q i := Nat.lt_of_le_of_lt hit.1 (progress q i).1
        have le := Nat.add_le_add_right lower n
        rw [Nat.add_right_comm] at le
        exact .more hit (ih .all (Nat.lt_of_lt_of_le enough le))

def positions (m : Mode) (s q : Text) := scan s q m 0 (s.length + 1)

theorem correct (m : Mode) (s q : Text) : Matches s q m 0 (positions m s q) := by
  apply scan_matches
  rw [Nat.zero_add];exact Nat.lt_succ_self _

end JsProof.Objects.Strings.Replacement
