import ObjectModel

/-! A comparison domain for consistent, effect-free sorts. Ordinary
default keys are lexicographically ordered UTF-16 strings. An admitted
integer subtraction comparator uses exact, finite numbers. Undefined
comes last in either mode. The mixed-key convention is never observed
by a single supported comparator. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArraySort
open Values

def lex : Text → Text → Bool
  | [],_ => true
  | _ :: _,[] => false
  | x :: xs,y :: ys =>
    if x = y then lex xs ys else decide (x < y)

theorem lex_total (xs ys : Text) : lex xs ys = true ∨ lex ys xs = true := by
  induction xs generalizing ys with
  | nil => exact .inl rfl
  | cons x xs ih =>
    cases ys with
    | nil => exact .inr rfl
    | cons y ys =>
      rw [lex,lex]
      rcases Nat.lt_trichotomy x y with lt | eq | gt
      · exact .inl ((ite_eq_right (Nat.ne_of_lt lt)).trans (decide_eq_true lt))
      · subst y
        rw [ite_eq_left rfl,ite_eq_left rfl]
        exact ih _
      · exact .inr ((ite_eq_right (Nat.ne_of_lt gt)).trans (decide_eq_true gt))

theorem lex_trans {xs ys zs : Text} (left : lex xs ys = true) (right : lex ys zs = true) :
    lex xs zs = true := by
  induction xs generalizing ys zs with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases left
    | cons y ys =>
      cases zs with
      | nil => cases right
      | cons z zs =>
        rw [lex] at left right ⊢
        by_cases xy : x = y
        · subst y
          rw [ite_eq_left rfl] at left
          by_cases xz : x = z
          · subst z
            rw [ite_eq_left rfl] at right ⊢
            exact ih left right
          · rw [ite_eq_right xz] at right ⊢
            exact right
        · rw [ite_eq_right xy] at left
          by_cases yz : y = z
          · subst z
            rw [ite_eq_right xy]
            exact left
          · rw [ite_eq_right yz] at right
            have lt := Nat.lt_trans (of_decide_eq_true left) (of_decide_eq_true right)
            rw [ite_eq_right (Nat.ne_of_lt lt)]
            exact decide_eq_true lt

theorem lex_antisymm {xs ys : Text} (a : lex xs ys = true) (b : lex ys xs = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons => cases b
  | cons x xs ih =>
    cases ys with
    | nil => cases a
    | cons y ys =>
      rw [lex] at a b
      split at a
      · next same =>
        subst y
        rw [ite_eq_left rfl] at b
        exact congrArg (List.cons x) (ih a b)
      · next ne =>
        rw [ite_eq_right (Ne.symm ne)] at b
        exact False.elim (Nat.lt_asymm (of_decide_eq_true a) (of_decide_eq_true b))

inductive SortKey where
  | text (s : Text)
  | numeric (n : Int)
  | undef
  deriving DecidableEq, Repr

def le : SortKey → SortKey → Bool
  | .text a,.text b => lex a b
  | .numeric a,.numeric b => decide (a ≤ b)
  | _,.undef | .text _,.numeric _ => true
  | _,_ => false

theorem total (x y : SortKey) : le x y = true ∨ le y x = true := by
  cases x <;> cases y <;> try exact .inl rfl
  all_goals try exact .inr rfl
  · exact lex_total _ _
  · exact (Int.le_total _ _).imp decide_eq_true decide_eq_true

theorem trans {x y z : SortKey} (a : le x y = true) (b : le y z = true) : le x z = true := by
  cases x <;> cases y <;> cases z <;> try rfl
  all_goals try cases a
  all_goals try cases b
  · exact lex_trans a b
  · exact decide_eq_true (Int.le_trans (of_decide_eq_true a) (of_decide_eq_true b))

theorem antisymm {x y : SortKey} (a : le x y = true) (b : le y x = true) : x = y := by
  cases x <;> cases y <;> try rfl
  all_goals try cases a
  all_goals try cases b
  · exact congrArg SortKey.text (lex_antisymm a b)
  · exact congrArg SortKey.numeric (Int.le_antisymm (of_decide_eq_true a) (of_decide_eq_true b))

theorem reflexive (x : SortKey) : le x x = true := (total x x).elim id id

end JsProof.Objects.ArraySort
