import Lean.ToExpr

/-!
ECMA-402 §16.5.17–18. Work in units of the requested quantum, with
nonnegative numerator n and strictly positive denominator d. An exact hit
has a single candidate. At a tie halfEven compares the lattice index, not
the number of decimal digits and not the coefficient after multiplying
by the rounding increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Round
inductive Mode where
  | ceil | floor | expand | trunc | halfCeil | halfFloor | halfExpand | halfTrunc | halfEven
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Tie where
  | zero | infinity | even
  deriving DecidableEq, Repr

inductive Direction where
  | zero | infinity | nearest (tie : Tie)
  deriving DecidableEq, Repr

def Mode.unsigned (sign : Bool) : Mode → Direction
  | .ceil => if sign then .zero else .infinity
  | .floor => if sign then .infinity else .zero
  | .expand => .infinity
  | .trunc => .zero
  | .halfCeil => .nearest (if sign then .zero else .infinity)
  | .halfFloor => .nearest (if sign then .infinity else .zero)
  | .halfExpand => .nearest .infinity
  | .halfTrunc => .nearest .zero
  | .halfEven => .nearest .even

def high (n d : Nat) := if n % d = 0 then n / d else n / d + 1

structure Bracket (n d : Nat) : Prop where
  positive : 0 < d
  low : d * (n / d) ≤ n
  maximal : ∀ i, d * i ≤ n → i ≤ n / d
  high : n ≤ d * Round.high n d
  minimal : ∀ i, n ≤ d * i → Round.high n d ≤ i
  remainder : d * (n / d) + n % d = n

theorem bracket (n : Nat) {d} (pos : 0 < d) : Bracket n d := by
  have eq := Nat.div_add_mod n d
  have bound : n < d * (n / d + 1) := by
    rw [Nat.mul_succ]
    have h := Nat.add_lt_add_left (Nat.mod_lt n pos) (d * (n / d))
    rw [eq] at h
    exact h
  have low := (Nat.add_le_add_left (Nat.zero_le (n % d)) (d * (n / d)))
  have lower : d * (n / d) ≤ n := by
    rw [eq] at low
    exact low
  refine ⟨pos,lower,?_,?_,?_,eq⟩
  · intro i ok
    exact (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; exact ok)
  · unfold high
    split
    next hit => rw [hit,Nat.add_zero] at eq; exact Nat.le_of_eq eq.symm
    next => exact Nat.le_of_lt bound
  · intro i ok
    have small : n / d ≤ i :=
      Nat.le_of_mul_le_mul_left (Nat.le_trans lower ok) pos
    unfold high
    split
    next => exact small
    next miss =>
      have strict : d * (n / d) < n := by
        have h : d * (n / d) < d * (n / d) + n % d := Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero miss)
        rw [eq] at h
        exact h
      exact Nat.lt_of_not_ge fun bad =>
        Nat.not_lt_of_ge (Nat.mul_le_mul_left d bad) (Nat.lt_of_lt_of_le strict ok)

end JsProof.Objects.Intl.Round
