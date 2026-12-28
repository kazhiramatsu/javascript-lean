import ObjectRegExpOffsets

/-! Index conversion for captures, including empty captures and the
end of the input. Every retry of the point matcher has the same offset
as AdvanceStringIndex on the corresponding UTF-16 boundary. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpUnicode
open Values (Text)
open Strings.Iteration (split roundtrip)
open RegExpExec (advance)

theorem offset_add (xs : Segments) (i w : Nat) :
    offset xs (i+w) = offset xs i + offset (xs.drop i) w := by
  induction i generalizing xs with
  | zero => rw [Nat.zero_add];exact (Nat.zero_add _).symm
  | succ i ih =>
    cases xs with
    | nil =>
      have zero (n : Nat) : offset [] n = 0 := by cases n <;> rfl
      rw [List.drop_nil,zero,zero,zero]
    | cons c cs =>
      rw [Nat.succ_add,offset_succ,offset_succ,ih,Nat.add_assoc,List.drop_succ_cons]

theorem flattened (xs : Segments) (i : Nat) :
    (xs.take i).flatten ++ (xs.drop i).flatten = xs.flatten := by
  rw [← List.flatten_append,List.take_append_drop]

theorem suffix (xs : Segments) (i : Nat) :
    xs.flatten.drop (offset xs i) = (xs.drop i).flatten := by
  conv => lhs;arg 2;rw [← flattened xs i]
  exact List.drop_left

theorem substring (xs : Segments) (i w : Nat) :
    (xs.flatten.drop (offset xs i)).take (offset xs (i+w) - offset xs i) =
      ((xs.drop i).take w).flatten := by
  rw [suffix,offset_add,Nat.add_sub_cancel_left]
  conv => lhs;arg 2;rw [← flattened (xs.drop i) w]
  exact List.take_left

theorem capture (ok : Text.Valid s) (i w : Nat) :
    let xs := split s
    units (((points xs).drop i).take w) =
      (s.drop (offset xs i)).take (offset xs (i+w) - offset xs i) := by
  dsimp only
  have h := substring (split s) i w
  rw [roundtrip] at h
  exact ((exact_segments ok).slice i w).trans h.symm

theorem unit_succ (u i : Nat) (s : Text) :
    Text.unitAt (u :: s) (i+1) = Text.unitAt s i := by
  rw [Text.unitAt,Text.unitAt]
  by_cases bound : i < s.length
  · rw [dite_eq_left (show i+1 < (u :: s).length from Nat.succ_lt_succ bound),dite_eq_left bound];rfl
  · rw [dite_eq_right (show ¬ i+1 < (u :: s).length from fun h => bound (Nat.lt_of_succ_lt_succ h)),dite_eq_right bound]

theorem advance_cons (u i : Nat) (s : Text) :
    advance (u :: s) (i+1) true = advance s i true + 1 := by
  have pair : RegExpExec.twoUnits (u :: s) (i+1) = RegExpExec.twoUnits s i := by
    rw [RegExpExec.twoUnits,RegExpExec.twoUnits,unit_succ,unit_succ]
  rw [advance,advance,pair]
  cases RegExpExec.twoUnits s i <;> rfl

theorem retry (ok : k < (split s).length) :
    advance s (offset (split s) k) true = offset (split s) (k+1) := by
  induction s using split.induct generalizing k with
  | case1 => cases ok
  | case2 u =>
    cases k with
    | zero => rfl
    | succ => cases Nat.lt_of_succ_lt_succ ok
  | case3 u v s yes ih =>
    cases k with
    | zero =>
      rw [split,ite_eq_left yes]
      exact (paired yes s).2
    | succ k =>
      rw [split,ite_eq_left yes,List.length_cons] at ok
      rw [split,ite_eq_left yes,offset_succ,offset_succ,Nat.add_comm (List.length [u,v]),Nat.add_comm (List.length [u,v]),
        show [u,v].length = 1+1 from rfl,advance_cons,advance_cons,ih (Nat.lt_of_succ_lt_succ ok)]
  | case4 u v s no ih =>
    cases k with
    | zero =>
      rw [split,ite_eq_right no]
      exact (single (s:=v::s) (u:=u) (by intro _ _ eq;cases eq;exact no)).2
    | succ k =>
      rw [split,ite_eq_right no,List.length_cons] at ok
      rw [split,ite_eq_right no,offset_succ,offset_succ,Nat.add_comm (List.length [u]),Nat.add_comm (List.length [u]),
        show [u].length = 1 from rfl,advance_cons,ih (Nat.lt_of_succ_lt_succ ok)]

end JsProof.Objects.RegExpUnicode
