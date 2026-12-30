import ObjectTemporalStringPrecisionRender

/-!
A finite binary64 number is an integer number of units of 2^-1074.
The interval check takes place after mathematical floor. Both signed
zeros request no fractional digits. Negative nonzero fractions, NaN
and infinities have no admissible precision.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.FractionalDigits
open Values (Number Text)
open Render (Precision decimal digits)
open Rounding (Civil)
open StringPrecision (Setting Printed printValue)

/-- The two non-numeric display modes are auto and minute. -/
inductive Layout where
  | auto
  | minute
  | fixed (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def numeric (n : Number) : Option Layout :=
  match n.finiteUnits with
  | none => none
  | some (neg,m) =>
    if (!neg || decide (m = 0)) = true ∧ m / 2^1074 ≤ 9 then some (.fixed (m / 2^1074)) else none

structure Floor (x : Number) (n : Nat) : Prop where
  exact : ∃ neg m, x.finiteUnits = some (neg,m) ∧ (neg = false ∨ m = 0) ∧
    n * 2^1074 ≤ m ∧ m < (n+1) * 2^1074
  width : n ≤ 9

theorem numeric_iff {x n} : numeric x = some (.fixed n) ↔ Floor x n := by
  constructor
  · intro ok
    cases hit : x.finiteUnits with
    | none => rw [numeric,hit] at ok; cases ok
    | some pair =>
      obtain ⟨neg,m⟩ := pair
      simp only [numeric,hit] at ok
      split at ok
      · next guard =>
        cases ok
        refine ⟨⟨neg,m,hit,?_,Nat.div_mul_le_self _ _,?_⟩,guard.2⟩
        · have g := guard.1
          rw [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at g
          exact g
        · exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^1074)).mp (Nat.lt_succ_self _)
      · cases ok
  · rintro ⟨⟨neg,m,hit,sign,lo,hi⟩,bound⟩
    have pos : 0 < 2^1074 := by decide
    have width := Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr hi))
      ((Nat.le_div_iff_mul_le pos).mpr lo)
    have gate : (!neg || decide (m = 0)) = true := by
      rw [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
      exact sign
    have pass : (!neg || decide (m = 0)) = true ∧ m / 2^1074 ≤ 9 := ⟨gate,Nat.le_trans (Nat.le_of_eq width) bound⟩
    rw [numeric,hit]
    dsimp only
    rw [ite_eq_left pass,width]

theorem fixed {x layout} (ok : numeric x = some layout) :
    ∃ n, layout = .fixed n ∧ Floor x n := by
  have eq := ok
  unfold numeric at eq
  cases h : x.finiteUnits with
  | none => rw [h] at eq; cases eq
  | some pair =>
    obtain ⟨neg,m⟩ := pair
    simp only [h] at eq
    split at eq <;> cases eq
    exact ⟨_,rfl,numeric_iff.mp ok⟩

def step (n : Nat) : Int := 10^(9-n)

theorem positive (n : Nat) : 0 < step n := Int.pow_pos (by decide)

theorem negZero : numeric Number.negZero = some (.fixed 0) := by decide

theorem zero : numeric Number.posZero = some (.fixed 0) := by decide

end JsProof.Objects.Temporal.FractionalDigits
