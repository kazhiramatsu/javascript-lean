import Test262DecimalEquiv
import NumberOrder

/-!
ECMA-262 edition 17 §21.3.2.34. Only numeric contributions reach this monoid. NaN or opposite infinities decide the numerical answer but cannot terminate iteration or hide a later nonnumber.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSum
open JsProof.Values
open Binary64 (units infinity signedCode)

/-- A finite accumulator represents an exact integer multiple of 2^(-1074).
    A finite zero has positive sign. Only minusZero holds the initial state. -/
inductive State where
  | minusZero
  | finite (z : Int)
  | positive
  | negative
  | nan
  deriving Repr

def part : Number → State
  | .nan => .nan
  | .signed s m =>
    if m.val = infinity then (if s then .negative else .positive)
    else if s && decide (m.val = 0) then .minusZero
    else .finite (signedCode s (units m.val))

inductive Classified : Number → State → Prop
  | nan : Classified .nan .nan
  | positive : Classified .posInfinity .positive
  | negative : Classified .negInfinity .negative
  | minusZero : Classified .negZero .minusZero
  | finite (read : x.finiteUnits = some (s,n)) (nz : x ≠ .negZero) :
      Classified x (.finite (signedCode s n))

theorem classify (x : Number) : Classified x (part x) := by
  cases x with
  | nan => exact .nan
  | signed s m =>
    rw [part]
    by_cases high : m.val = infinity
    · rw [ite_eq_left high]
      have eq : m = ⟨infinity,Nat.lt_succ_self _⟩ := Fin.ext high
      rw [eq]
      cases s
      · exact .positive
      · exact .negative
    rw [ite_eq_right high]
    by_cases low : (s && decide (m.val = 0)) = true
    · rw [ite_eq_left low]
      obtain ⟨rfl,zero⟩ := Bool.and_eq_true _ _ |>.mp low
      have eq : m = 0 := Fin.ext (of_decide_eq_true zero)
      rw [eq]
      exact .minusZero
    · rw [ite_eq_right low]
      apply Classified.finite
      · have ok := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ m.isLt) high
        rw [Number.finiteUnits,ite_eq_left ok]
      · intro eq
        cases eq
        exact low rfl

def combine : State → State → State
  | .minusZero,b => b
  | a,.minusZero => a
  | .nan,_ | _,.nan => .nan
  | .negative,.positive | .positive,.negative => .nan
  | .positive,_ | _,.positive => .positive
  | .negative,_ | _,.negative => .negative
  | .finite x,.finite y => .finite (x+y)

theorem combine_left (z : State) : combine .minusZero z = z := by cases z <;> rfl

theorem combine_right (z : State) : combine z .minusZero = z := by cases z <;> rfl

theorem combine_comm (x y : State) : combine x y = combine y x := by
  cases x <;> cases y <;> first | rfl | exact congrArg State.finite (Int.add_comm _ _)

theorem combine_assoc (x y z : State) : combine (combine x y) z = combine x (combine y z) := by
  cases x <;> cases y <;> cases z <;> first | rfl | exact congrArg State.finite (Int.add_assoc _ _ _)

def total : List Number → State
  | [] => .minusZero
  | x::xs => combine (part x) (total xs)

theorem total_append (xs ys : List Number) :
    total (xs++ys) = combine (total xs) (total ys) := by
  induction xs with
  | nil => exact (combine_left _).symm
  | cons x xs ih => rw [List.cons_append,total,total,ih,combine_assoc]

theorem total_perm (order : List.Perm xs ys) : total xs = total ys := by
  induction order with
  | nil => rfl
  | cons _ _ ih => rw [total,total,ih]
  | swap x y rest =>
    rw [total,total,total,total,← combine_assoc,← combine_assoc,combine_comm (part y) (part x)]
  | trans _ _ a b => exact a.trans b

theorem total_neg (xs : List Number) : total xs = .minusZero ↔ ∀ x ∈ xs, x = Number.negZero := by
  induction xs with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => rfl⟩
  | cons x xs ih =>
    constructor
    · intro eq
      rw [total] at eq
      have both : part x = .minusZero ∧ total xs = .minusZero := by
        cases a : part x <;> cases b : total xs <;> rw [a,b] at eq <;> cases eq
        exact ⟨rfl,rfl⟩
      have here := classify x
      rw [both.1] at here
      intro y seen
      cases seen with
      | head => cases here; rfl
      | tail _ later => exact ih.mp both.2 _ later
    · intro all
      have head := all x (.head _)
      have rest := ih.mpr (fun y seen => all y (.tail _ seen))
      rw [total,head,rest]
      rfl

end JsProof.Test262.MathSum
