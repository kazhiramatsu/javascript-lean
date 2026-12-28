import ObjectArraySortOrder

/-!
A pure descending UTF-16 comparison reduces to the existing ascending
ordering by complementing code units and appending an internal terminator.
The terminator sorts after every valid unit. The strict-prefix case
therefore reverses as well. No transformed key is exposed to JavaScript.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArraySort
open Values

def descending : Text → Text
  | [] => [65536]
  | c :: xs => (65535-c) :: descending xs

def units (s : Text) := s.all (fun u => decide (u < 65536))

theorem complement {x y : Nat} (yok : y < 65536) (lt : x < y) :
    65535-y < 65535-x :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ yok)) lt

theorem ceiling (x : Nat) : 65535-x < 65536 :=
  Nat.lt_succ_of_le (Nat.sub_le _ _)

theorem reverse_lex {xs ys} (left : units xs = true) (right : units ys = true) :
    lex (descending xs) (descending ys) = lex ys xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have lt := ceiling y
      rw [descending,descending,lex,lex,ite_eq_right (Nat.ne_of_gt lt),
        decide_eq_false (Nat.not_lt_of_ge (Nat.le_of_lt lt))]
  | cons x xs ih =>
    cases ys with
    | nil =>
      have lt := ceiling x
      rw [descending,descending,lex,lex,ite_eq_right (Nat.ne_of_lt lt),decide_eq_true lt]
    | cons y ys =>
      rw [units,List.all_cons,Bool.and_eq_true] at left right
      rw [descending,descending]
      simp only [lex]
      rcases Nat.lt_trichotomy x y with lt | eq | gt
      · have order := complement (of_decide_eq_true right.1) lt
        rw [ite_eq_right (Nat.ne_of_gt order),ite_eq_right (Nat.ne_of_gt lt),
          decide_eq_false (Nat.not_lt_of_ge (Nat.le_of_lt order)),
          decide_eq_false (Nat.not_lt_of_ge (Nat.le_of_lt lt))]
      · subst y
        rw [ite_eq_left rfl,ite_eq_left rfl]
        exact ih left.2 right.2
      · have order := complement (of_decide_eq_true left.1) gt
        rw [ite_eq_right (Nat.ne_of_lt order),ite_eq_right (Nat.ne_of_lt gt),
          decide_eq_true order,decide_eq_true gt]

def direction (decreasing : Bool) (xs : Text) : SortKey :=
  .text (if decreasing then descending xs else xs)

theorem direction_le (d : Bool) {xs ys} (left : units xs = true) (right : units ys = true) :
    le (direction d xs) (direction d ys) = if d then lex ys xs else lex xs ys := by
  cases d
  · rfl
  · exact reverse_lex left right

theorem direction_equal (d : Bool) {xs ys} (left : units xs = true) (right : units ys = true) :
    direction d xs = direction d ys ↔ xs = ys := by
  constructor
  · intro eq
    have forward : le (direction d xs) (direction d ys) = true := by
      rw [eq];exact reflexive _
    have backward : le (direction d ys) (direction d xs) = true := by
      rw [eq];exact reflexive _
    rw [direction_le d left right] at forward
    rw [direction_le d right left] at backward
    cases d
    · exact lex_antisymm forward backward
    · exact lex_antisymm backward forward
  · intro eq;rw [eq]

end JsProof.Objects.ArraySort
