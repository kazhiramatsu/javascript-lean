import ObjectRegExpSpace

/-! Derive a finite enumeration of ECMA whitespace from the
pinned NumericText predicate. The code does not take a Script as an
input. The only non-singleton ranges are U+0009–000D and U+2000–200A. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSpaceTable
open Test262.NumericText (space)

def present (u : Nat) : List Nat → Bool
  | [] => false
  | v :: vs => (u == v) || present u vs

theorem member : present u xs = true ↔ u ∈ xs := by
  induction xs with
  | nil => exact ⟨fun h => (by cases h),fun h => (by cases h)⟩
  | cons v vs ih =>
    rw [present,Bool.or_eq_true]
    constructor
    · intro h
      cases h with
      | inl eq => cases Nat.eq_of_beq_eq_true eq;exact .head _
      | inr rest => exact .tail _ (ih.mp rest)
    · intro h
      cases h with
      | head => exact .inl (Nat.beq_refl _)
      | tail _ m => exact .inr (ih.mpr m)

theorem merge (u : Nat) (xs ys : List Nat) :
    present u (xs ++ ys) = (present u xs || present u ys) := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.cons_append,present,present,ih]
    cases u == v <;> rfl

def interval (a : Nat) : Nat → List Nat
  | 0 => [a]
  | n+1 => interval a n ++ [a+n+1]

theorem range_iff (u a n : Nat) :
    present u (interval a n) = true ↔ a ≤ u ∧ u ≤ a+n := by
  induction n with
  | zero =>
    rw [interval,present,present,Bool.or_false]
    constructor
    · intro h
      cases Nat.eq_of_beq_eq_true h
      exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · rintro ⟨lo,hi⟩
      cases Nat.le_antisymm lo hi
      exact Nat.beq_refl _
  | succ n ih =>
    rw [interval,merge,Bool.or_eq_true,ih,present,present,Bool.or_false,Nat.add_succ]
    constructor
    · intro h
      cases h with
      | inl h => exact ⟨h.1,Nat.le_succ_of_le h.2⟩
      | inr h =>
        have eq : u = a+n+1 := Nat.eq_of_beq_eq_true h
        rw [eq]
        exact ⟨Nat.le_succ_of_le (Nat.le_add_right ..),Nat.le_refl _⟩
    · rintro ⟨lo,hi⟩
      cases Nat.eq_or_lt_of_le hi with
      | inl eq => cases eq;exact .inr (Nat.beq_refl _)
      | inr lt => exact .inl ⟨lo,Nat.le_of_lt_succ lt⟩

theorem range_test (u a n : Nat) :
    present u (interval a n) = decide (a ≤ u ∧ u ≤ a+n) := by
  cases yes : present u (interval a n) with
  | true => exact (decide_eq_true ((range_iff u a n).mp yes)).symm
  | false =>
    apply Eq.symm
    apply decide_eq_false
    intro h
    have hit := (range_iff u a n).mpr h
    rw [yes] at hit
    cases hit

def canonical : List Nat :=
  interval 9 4 ++ [32] ++ [0xa0] ++ [0x1680] ++ interval 0x2000 10 ++
    [0x2028] ++ [0x2029] ++ [0x202f] ++ [0x205f] ++ [0x3000] ++ [0xfeff]

theorem exact_space (u : Nat) : present u canonical = space u := by
  unfold canonical
  simp only [merge,present,Bool.or_false,range_test]
  rfl

theorem listed (u : Nat) : space u = true ↔ u ∈ canonical := by
  rw [← exact_space,member]

end JsProof.Objects.RegExpSpaceTable
