import ObjectStringPositionLaws

/-! ECMA-262 (2025) §§6.1.4.1–2. Each test compares raw UTF-16
code units in a bounded candidate window. The empty pattern matches
at the final position. Searching one unit at a time preserves overlaps. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Occurrence
open Values (Text Number)

def At (s q : Text) (i : Nat) :=
  i + q.length ≤ s.length ∧ (s.drop i).take q.length = q

def test (s q : Text) (i : Nat) :=
  decide (i + q.length ≤ s.length) && decide ((s.drop i).take q.length = q)

variable {s q : Text} {i j start count : Nat}

theorem test_iff : test s q i = true ↔ At s q i := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,At]

theorem bounded (hit : At s q i) : i ≤ s.length :=
  Nat.le_trans (Nat.le_add_right ..) hit.1

theorem empty : At s [] i ↔ i ≤ s.length :=
  ⟨fun hit => hit.1,fun within => ⟨within,rfl⟩⟩

theorem length_le (hit : At s q i) : q.length ≤ s.length :=
  Nat.le_trans (Nat.le_add_left ..) hit.1

def forward (s q : Text) (start : Nat) : Nat → Option Nat
  | 0 => none
  | count+1 => if test s q start then some start else forward s q (start+1) count

def backward (s q : Text) : Nat → Option Nat
  | 0 => none
  | count+1 => if test s q count then some count else backward s q count

def Earliest (s q : Text) (start stop i : Nat) :=
  start ≤ i ∧ i < stop ∧ At s q i ∧ ∀ j, start ≤ j → j < i → ¬At s q j

def Latest (s q : Text) (stop i : Nat) :=
  i < stop ∧ At s q i ∧ ∀ j, i < j → j < stop → ¬At s q j

theorem forward_iff : forward s q start count = some i ↔ Earliest s q start (start+count) i := by
  induction count generalizing start with
  | zero =>
    exact ⟨fun hit => (by cases hit),fun hit => False.elim (Nat.not_lt_of_ge hit.1 hit.2.1)⟩
  | succ n ih =>
    rw [forward]
    split
    next yes =>
      have found := test_iff.mp yes
      constructor
      · intro ok
        cases ok
        exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (Nat.zero_lt_succ _),found,
          fun _ lo hi => False.elim (Nat.not_lt_of_ge lo hi)⟩
      · intro ok
        cases Nat.eq_or_lt_of_le ok.1 with
        | inl eq => exact congrArg some eq
        | inr lt => exact False.elim (ok.2.2.2 _ (Nat.le_refl _) lt found)
    next no =>
      have absent : ¬At s q start := fun hit => no (test_iff.mpr hit)
      rw [ih,Nat.add_right_comm start 1 n]
      constructor
      · rintro ⟨lo,hi,found,minimal⟩
        refine ⟨Nat.le_of_lt lo,hi,found,?_⟩
        intro j first earlier
        cases Nat.eq_or_lt_of_le first with
        | inl eq => cases eq;exact absent
        | inr lt => exact minimal j lt earlier
      · rintro ⟨lo,hi,found,minimal⟩
        have lt : start < i := by
          cases Nat.eq_or_lt_of_le lo with
          | inl eq => cases eq;exact False.elim (absent found)
          | inr lt => exact lt
        exact ⟨lt,hi,found,fun j first => minimal j (Nat.le_of_lt first)⟩

theorem backward_iff : backward s q count = some i ↔ Latest s q count i := by
  induction count with
  | zero => exact ⟨fun hit => (by cases hit),fun hit => False.elim (Nat.not_lt_zero _ hit.1)⟩
  | succ n ih =>
    rw [backward]
    split
    next yes =>
      have found := test_iff.mp yes
      constructor
      · intro ok
        cases ok
        exact ⟨Nat.lt_succ_self _,found,fun _ earlier hi =>
          False.elim (Nat.not_lt_of_ge (Nat.le_of_lt_succ hi) earlier)⟩
      · intro ok
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ok.1) with
        | inl eq => exact congrArg some eq.symm
        | inr lt => exact False.elim (ok.2.2 _ lt (Nat.lt_succ_self _) found)
    next no =>
      have absent : ¬At s q n := fun hit => no (test_iff.mpr hit)
      rw [ih]
      constructor
      · rintro ⟨hi,found,maximal⟩
        refine ⟨Nat.lt_succ_of_lt hi,found,?_⟩
        intro j later last
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ last) with
        | inl eq => cases eq;exact absent
        | inr lt => exact maximal j later lt
      · rintro ⟨hi,found,maximal⟩
        have lt : i < n := by
          cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
          | inl eq => cases eq;exact False.elim (absent found)
          | inr lt => exact lt
        exact ⟨lt,found,fun j later last => maximal j later (Nat.lt_succ_of_lt last)⟩

end JsProof.Objects.Strings.Occurrence
