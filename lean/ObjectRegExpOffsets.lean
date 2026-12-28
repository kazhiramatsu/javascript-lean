import ObjectRegExpPoints

/-! ECMA-262 (2025) §§22.2.7.2 and 22.2.7.4. The offset of a
code point counts the UTF-16 units in the preceding segments, including
the exclusive end offset. The inverse lookup accepts both units of a
pair. The end of the text has a unique end position. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpUnicode
open Values (Text)
open Strings.Iteration (split roundtrip)

def offset (xs : Segments) (k : Nat) := (xs.take k).flatten.length

def locate : Segments → Nat → Nat
  | [],_ => 0
  | c :: cs,i => if i < c.length then 0 else 1 + locate cs (i - c.length)

def Positive (xs : Segments) := ∀ c ∈ xs, 0 < c.length

theorem positive (s : Text) : Positive (split s) := by
  induction s using split.induct with
  | case1 => intro c member;cases member
  | case2 u =>
    intro c member
    cases member with
    | head => exact Nat.zero_lt_succ _
    | tail _ no => cases no
  | case3 _ _ _ yes ih =>
    rw [split,ite_eq_left yes]
    intro c member
    cases member with
    | head => exact Nat.zero_lt_succ _
    | tail _ rest => exact ih _ rest
  | case4 _ _ _ no ih =>
    rw [split,ite_eq_right no]
    intro c member
    cases member with
    | head => exact Nat.zero_lt_succ _
    | tail _ rest => exact ih _ rest

variable {xs : Segments} {k i : Nat}

theorem offset_succ (c : Text) (cs : Segments) (k : Nat) :
    offset (c :: cs) (k+1) = c.length + offset cs k := by
  rw [offset,offset,List.take_succ_cons,List.flatten_cons,List.length_append]

theorem bounded (xs : Segments) (k : Nat) : offset xs k ≤ xs.flatten.length := by
  induction xs generalizing k with
  | nil => cases k <;> exact Nat.le_refl _
  | cons c cs ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      rw [offset_succ,List.flatten_cons,List.length_append]
      exact Nat.add_le_add_left (ih _) _

theorem end_offset (h : xs.length ≤ k) : offset xs k = xs.flatten.length := by
  rw [offset,List.take_of_length_le h]

theorem locate_bound (xs : Segments) (i : Nat) : locate xs i ≤ xs.length := by
  induction xs generalizing i with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [locate]
    split
    · exact Nat.zero_le _
    · rw [Nat.one_add];exact Nat.succ_le_succ (ih _)

theorem locate_end (xs : Segments) : locate xs xs.flatten.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatten_cons,List.length_append,locate,ite_eq_right
      (Nat.not_lt_of_ge (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,ih,Nat.one_add]
    rfl

theorem floor_le (xs : Segments) (i : Nat) : offset xs (locate xs i) ≤ i := by
  induction xs generalizing i with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    rw [locate]
    split
    · exact Nat.zero_le _
    next no =>
      rw [Nat.one_add,offset_succ]
      exact Nat.le_trans (Nat.add_le_add_left (ih _) _)
        (Nat.le_of_eq (Nat.add_sub_cancel' (Nat.le_of_not_gt no)))

theorem locate_offset (ok : Positive xs) (bound : k ≤ xs.length) :
    locate xs (offset xs k) = k := by
  induction xs generalizing k with
  | nil => exact (Nat.eq_zero_of_le_zero bound).symm
  | cons c cs ih =>
    cases k with
    | zero => exact ite_eq_left (ok c (.head _))
    | succ k =>
      rw [offset_succ,locate,ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)),
        Nat.add_sub_cancel_left,ih (fun _ h => ok _ (.tail _ h)) (Nat.le_of_succ_le_succ bound),
        Nat.one_add]

theorem end_text (s : Text) :
    locate (split s) s.length = (split s).length ∧
      offset (split s) (split s).length = s.length := by
  have h := locate_end (split s)
  rw [roundtrip] at h
  exact ⟨h,(end_offset (Nat.le_refl _)).trans (congrArg List.length (roundtrip s))⟩

theorem inside_pair (yes : Text.SurrogatePair u v) (tail : Text) :
    let xs := split (u :: v :: tail)
    locate xs 0 = 0 ∧ locate xs 1 = 0 ∧ locate xs 2 = 1 ∧ offset xs 1 = 2 := by
  rw [split,ite_eq_left yes]
  have h := positive (u :: v :: tail)
  rw [split,ite_eq_left yes] at h
  exact ⟨rfl,rfl,locate_offset (k:=1) h (Nat.succ_le_succ (Nat.zero_le _)),rfl⟩

end JsProof.Objects.RegExpUnicode
