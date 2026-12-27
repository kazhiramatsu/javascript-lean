import ObjectStringSearch

/-! A contiguous run of UTF-16 code units. A nonempty window of a
strictly increasing run occurs at a unique offset. These are statements
about code units, including isolated surrogates. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Strings.Series
open Values (Text Number)

def units (start : Nat) : Nat → Text
  | 0 => []
  | n+1 => start :: units (start+1) n

variable {a n k w j : Nat}

theorem length (a n : Nat) : (units a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [units,List.length_cons,ih]

theorem extend (a n : Nat) : units a (n+1) = units a n ++ [a+n] := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [units,ih,units,List.cons_append,Nat.add_right_comm a 1 n]
    rfl

theorem take (bound : w ≤ n) : (units a n).take w = units a w := by
  induction w generalizing a n with
  | zero => rfl
  | succ w ih =>
    cases n with
    | zero => cases bound
    | succ n => rw [units,List.take_succ_cons,ih (Nat.le_of_succ_le_succ bound),units]

theorem drop (bound : k ≤ n) : (units a n).drop k = units (a+k) (n-k) := by
  induction k generalizing a n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => cases bound
    | succ n =>
      rw [units,List.drop_succ_cons,ih (Nat.le_of_succ_le_succ bound),
        Nat.succ_sub_succ_eq_sub,Nat.add_right_comm a 1 k]
      rfl

theorem occurrence (positive : 0 < w) (fits : k+w ≤ n) :
    Occurrence.At (units a n) (units (a+k) w) j ↔ j = k := by
  rw [Occurrence.At,length,length]
  constructor
  · rintro ⟨inside,eq⟩
    rw [drop (Nat.le_trans (Nat.le_add_right ..) inside),take (Nat.le_sub_of_add_le' inside)] at eq
    cases w with
    | zero => cases positive
    | succ m =>
      rw [units,units] at eq
      exact Nat.add_left_cancel (List.cons.inj eq).1
  · rintro rfl
    exact ⟨fits,by rw [drop (Nat.le_trans (Nat.le_add_right ..) fits),
      take (Nat.le_sub_of_add_le' fits)]⟩

theorem valid (limit : a+n ≤ 65536) : Text.Valid (units a n) := by
  induction n generalizing a with
  | zero => intro u impossible;cases impossible
  | succ n ih =>
    have lt : a < 65536 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ n)) limit
    rw [units]
    intro u inside
    cases inside with
    | head => exact lt
    | tail _ mem =>
      have rest : a+1+n ≤ 65536 := by rw [Nat.add_right_comm];exact limit
      exact ih rest u mem

theorem exact_bound (size : n ≤ 65536) : n ≤ 2^53 :=
  Nat.le_trans size (by decide)

theorem representable (limit : a+n ≤ 65536) : Text.Representable (units a n) := by
  refine ⟨valid limit,?_⟩
  rw [length]
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_left ..) limit) (by decide)

end JsProof.Objects.Strings.Series
