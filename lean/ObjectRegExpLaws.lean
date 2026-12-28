import ObjectRegExpEntry

/-! Characterize capture clearing and the negative direction of
RegExpBuiltinExec. A non-sticky miss rules out every suffix including
the empty one. A sticky miss needs only the designated start. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpCore
open Values (Text)

private theorem filtered (xs : List (Nat × Text)) (names : List Nat) (i : Nat) :
    ((xs.filter (fun p => !names.contains p.1)).find? (fun p => p.1 == i)) =
      if names.contains i then none else xs.find? (fun p => p.1 == i) := by
  induction xs with
  | nil => cases names.contains i <;> rfl
  | cons p ps ih =>
    obtain ⟨j,t⟩ := p
    by_cases same : j = i
    · subst j
      have eq : (i == i) = true := Nat.beq_refl i
      cases drop : names.contains i <;>
        simp only [List.filter_cons,List.find?_cons,eq,drop,Bool.not_false,Bool.not_true,
          ite_true,ite_false,Bool.false_eq_true,ih]
    · have ne : (j == i) = false := by
        cases h : j == i with
        | true => exact False.elim (same (Nat.eq_of_beq_eq_true h))
        | false => rfl
      cases drop : names.contains j <;>
        simp only [List.filter_cons,List.find?_cons,ne,drop,Bool.not_false,Bool.not_true,
          ite_true,ite_false,Bool.false_eq_true,ih]

theorem Cursor.cleared (x : Cursor) (names : List Nat) (i : Nat) :
    (x.clear names).slot i = if names.contains i then none else x.slot i := by
  unfold slot clear
  dsimp only
  rw [filtered]
  split <;> rfl

theorem Cursor.cleared_value (x : Cursor) (hit : List.contains names i = true) :
    (x.clear names).value i = .undef := by
  rw [value,cleared,ite_eq_left hit]

theorem Scanned.excludes {p : Code} (ok : Scanned p i s none) (lower : i ≤ j)
    (upper : j ≤ i+s.length) (eligible : p.sticky = false ∨ i = j) :
    p.attempt j (s.drop (j-i)) = none := by
  generalize eq : (none : Result) = r at ok
  induction ok with
  | found => cases eq
  | @exhausted i miss =>
    have same := Nat.le_antisymm lower upper
    subst j
    rw [Nat.sub_self]
    exact miss
  | blocked miss sticky =>
    have same := eligible.resolve_left (fun off => by rw [off] at sticky;cases sticky)
    subst j
    rw [Nat.sub_self]
    exact miss
  | @retry b u t r miss off _ ih =>
    cases Nat.eq_or_lt_of_le lower with
    | inl same => subst j;rw [Nat.sub_self];exact miss
    | inr less =>
      have step : j-b = j-(b+1)+1 := by
        have h := Nat.sub_add_cancel less
        exact (Nat.sub_eq_of_eq_add (by rw [Nat.add_assoc,Nat.add_comm 1];exact h.symm))
      rw [step,List.drop_succ_cons]
      rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at upper
      exact ih less upper (.inl off) eq

theorem Code.beyond (p : Code) (s : Text) (high : s.length < p.start n) :
    p.seek s n = none := by
  rw [seek]
  exact ite_eq_right (Nat.not_le_of_gt high)

end JsProof.Objects.RegExpCore
