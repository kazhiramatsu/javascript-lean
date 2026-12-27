import ObjectStringOccurrence

/-! A hit is exactly the first admissible index or the last admissible
index. Absence is equivalent to exclusion of every candidate. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Strings.Occurrence
open Values (Text Number)

variable {s q : Text} {i j start count : Nat}

theorem forward_none : forward s q start count = none ↔
    ∀ j, start ≤ j → j < start + count → ¬At s q j := by
  induction count generalizing start with
  | zero => exact ⟨fun _ _ lo hi => False.elim (Nat.not_lt_of_ge lo hi),fun _ => rfl⟩
  | succ n ih =>
    rw [forward]
    split
    next yes =>
      constructor
      · intro bad;cases bad
      · intro exclude
        exact False.elim (exclude start (Nat.le_refl _) (Nat.lt_add_of_pos_right
          (Nat.zero_lt_succ _)) (test_iff.mp yes))
    next no =>
      rw [ih,Nat.add_right_comm start 1 n]
      constructor
      · intro rest j lo hi
        cases Nat.eq_or_lt_of_le lo with
        | inl eq => cases eq;exact fun atStart => no (test_iff.mpr atStart)
        | inr lt => exact rest j lt hi
      · intro all j lo;exact all j (Nat.le_of_lt lo)

theorem backward_none : backward s q count = none ↔ ∀ j, j < count → ¬At s q j := by
  induction count with
  | zero => exact ⟨fun _ j hi => False.elim (Nat.not_lt_zero j hi),fun _ => rfl⟩
  | succ n ih =>
    rw [backward]
    split
    next yes =>
      constructor
      · intro bad;cases bad
      · intro exclude
        exact False.elim (exclude n (Nat.lt_succ_self _) (test_iff.mp yes))
    next no =>
      rw [ih]
      constructor
      · intro rest j hi
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
        | inl eq => cases eq;exact fun atEnd => no (test_iff.mpr atEnd)
        | inr lt => exact rest j lt
      · intro all j hi;exact all j (Nat.lt_succ_of_lt hi)

def first (s q : Text) (start : Nat) := forward s q start (s.length + 1 - start)

def last (s q : Text) (start : Nat) := backward s q (start+1)

theorem first_iff (le : start ≤ s.length) : first s q start = some i ↔
    start ≤ i ∧ At s q i ∧ ∀ j, start ≤ j → j < i → ¬At s q j := by
  rw [first,forward_iff,Earliest,Nat.add_sub_of_le (Nat.le_succ_of_le le)]
  exact ⟨fun ⟨lo,_,hit,yes⟩ => ⟨lo,hit,yes⟩,
    fun ⟨lo,hit,yes⟩ => ⟨lo,Nat.lt_succ_of_le (bounded hit),hit,yes⟩⟩

theorem first_none (le : start ≤ s.length) : first s q start = none ↔
    ∀ j, start ≤ j → ¬At s q j := by
  rw [first,forward_none,Nat.add_sub_of_le (Nat.le_succ_of_le le)]
  exact ⟨fun miss j lo hit => miss j lo (Nat.lt_succ_of_le (bounded hit)) hit,
    fun miss j lo _ => miss j lo⟩

theorem first_any (le : start ≤ s.length) : (first s q start).isSome = true ↔
    ∃ j, start ≤ j ∧ At s q j := by
  cases hit : first s q start with
  | none =>
    constructor
    · intro yes;cases yes
    · rintro ⟨j,lo,found⟩
      exact False.elim ((first_none le).mp hit j lo found)
  | some i =>
    obtain ⟨lo,found,_⟩ := (first_iff le).mp hit
    exact ⟨fun _ => ⟨i,lo,found⟩,fun _ => rfl⟩

theorem last_iff : last s q start = some i ↔
    i ≤ start ∧ At s q i ∧ ∀ j, i < j → j ≤ start → ¬At s q j := by
  rw [last,backward_iff,Latest]
  exact ⟨fun ⟨hi,hit,maximal⟩ =>
      ⟨Nat.le_of_lt_succ hi,hit,fun j later last => maximal j later (Nat.lt_succ_of_le last)⟩,
    fun ⟨hi,hit,maximal⟩ =>
      ⟨Nat.lt_succ_of_le hi,hit,fun j later last => maximal j later (Nat.le_of_lt_succ last)⟩⟩

theorem last_none : last s q start = none ↔ ∀ j, j ≤ start → ¬At s q j := by
  rw [last,backward_none]
  exact ⟨fun absent j hi => absent j (Nat.lt_succ_of_le hi),
    fun absent j hi => absent j (Nat.le_of_lt_succ hi)⟩

theorem first_empty (le : start ≤ s.length) : first s [] start = some start :=
  (first_iff le).mpr ⟨Nat.le_refl _,empty.mpr le,
    fun _ lo hi => False.elim (Nat.not_lt_of_ge lo hi)⟩

theorem last_empty (le : start ≤ s.length) : last s [] start = some start :=
  last_iff.mpr ⟨Nat.le_refl _,empty.mpr le,
    fun _ lo hi => False.elim (Nat.not_lt_of_ge hi lo)⟩

theorem exact_index (ok : Values.Text.Representable s) (hit : At s q i) :
    (Number.ofNat i).finiteUnits = some (false,i * 2^1074) :=
  Number.natural_exact (Nat.le_trans (bounded hit) (Nat.le_trans ok.2 (by decide)))

end JsProof.Objects.Strings.Occurrence
