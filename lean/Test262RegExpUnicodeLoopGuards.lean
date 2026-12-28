import Test262RegExpUnicodeError
import Test262RegExpEscapeCall
import ObjectArraySortOrder

/-! Closed pure helper bodies. Every switch case falls through to
the same return true and the trailing default returns false. Range
comparisons use the ordinary UTF-16 string order. The loop guard is
a conjunction of negated helper outcomes and strict inequalities. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeLoop
open Values (Text)
open Objects.ArraySort (lex)

inductive Test where
  | choices (labels : List Text)
  | ranges (endpoints : List (Text × Text))
  | equal (s : Text)
  deriving Lean.ToExpr, Repr

def first (s : Text) : List Text → Bool
  | [] => false
  | x :: xs => if s = x then true else first s xs

inductive Switched (s : Text) : List Text → Bool → Prop where
  | defaultOnly : Switched s [] false
  | hit : Switched s (s :: xs) true
  | miss : s ≠ x → Switched s xs answer → Switched s (x :: xs) answer

theorem switched (s : Text) (xs : List Text) : Switched s xs (first s xs) := by
  induction xs with
  | nil => exact .defaultOnly
  | cons x xs ih =>
    rw [first];split
    next eq => cases eq;exact .hit
    next no => exact .miss no ih

def ranges (s : Text) : List (Text × Text) → Bool
  | [] => false
  | (a,b) :: xs => if lex a s then if lex s b then true else ranges s xs else ranges s xs

inductive InRange (s : Text) : List (Text × Text) → Bool → Prop where
  | done : InRange s [] false
  | short : lex a s = false → InRange s xs result → InRange s ((a,b) :: xs) result
  | long : lex a s = true → lex s b = false →
      InRange s xs result → InRange s ((a,b) :: xs) result
  | both : lex a s = true → lex s b = true → InRange s ((a,b) :: xs) true

theorem compared (s : Text) (xs : List (Text × Text)) : InRange s xs (ranges s xs) := by
  induction xs with
  | nil => exact .done
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [ranges]
    split
    next low =>
      split
      next high => exact .both low high
      next no => exact .long low (Bool.eq_false_iff.mpr no) ih
    next no => exact .short (Bool.eq_false_iff.mpr no) ih

def test (s : Text) : Test → Bool
  | .choices labels => first s labels
  | .ranges ends => ranges s ends
  | .equal x => decide (s = x)

inductive Returns (s : Text) : Test → Bool → Prop where
  | choices : Switched s xs result → Returns s (.choices xs) result
  | ranges : InRange s xs result → Returns s (.ranges xs) result
  | equal : Returns s (.equal x) (decide (s = x))

theorem returned (s : Text) (x : Test) : Returns s x (test s x) := by
  cases x with
  | choices => exact .choices (switched ..)
  | ranges => exact .ranges (compared ..)
  | equal => exact .equal

def enter (s : Text) : List Test → Bool
  | [] => true
  | x :: xs => if test s x then false else enter s xs

inductive Guard (s : Text) : List Test → Bool → Prop where
  | done : Guard s [] true
  | skip : Returns s x true → Guard s (x :: xs) false
  | next : Returns s x false → Guard s xs result → Guard s (x :: xs) result

theorem guarded (s : Text) (xs : List Test) : Guard s xs (enter s xs) := by
  induction xs with
  | nil => exact .done
  | cons x xs ih =>
    have val := returned s x
    cases eq : test s x with
    | true => rw [enter,eq];rw [eq] at val;exact .skip val
    | false => rw [enter,eq];rw [eq] at val;exact .next val ih

end JsProof.Test262.RegExpUnicodeLoop
