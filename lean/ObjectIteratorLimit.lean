import ObjectIteratorDemand
import ObjectArraySearchWindow

/-!
The drop/take count for ECMA-262 2025 and 2026. The living draft
§§27.1.3.3.3 and 27.1.3.3.14 additionally rejects finite numbers
greater than 2^53−1. This distinction is explicit in every invocation.
Positive infinity is accepted in all three revisions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Guard
open Assignment.Closing (Hooks)
open ArraySearch (Offset truncate)
set_option exponentiation.threshold 4096


inductive Edition where
  | fixed
  | draft
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Limit where
  | finite (n : Nat)
  | unbounded
  deriving Repr, Lean.ToExpr, DecidableEq

def tooLarge (n : Number) : Bool :=
  match n.finiteUnits with
  | some (false,units) => decide (ArraySearch.limit * 2^1074 < units)
  | _ => false

def count (ed : Edition) (n : Number) : Option Limit :=
  if n = .nan then none
  else if ed = .draft ∧ tooLarge n = true then none
  else match truncate n with
    | .natural k => some (.finite k)
    | .posInfinity => some .unbounded
    | _ => none

theorem compatible {n : Number} (safe : tooLarge n = false) :
    count .fixed n = count .draft n := by
  unfold count
  rw [safe]
  split
  · rfl
  · rw [ite_eq_right (by intro h; cases h.2),ite_eq_right (by intro h; cases h.2)]

theorem special (ed : Edition) :
    count ed .nan = none ∧ count ed .posInfinity = some .unbounded ∧
    count ed .negInfinity = none ∧ count ed .posZero = some (.finite 0) ∧
    count ed .negZero = some (.finite 0) := by
  cases ed <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem exceeds {n : Number} {units}
    (pos : n.finiteUnits = some (false,units)) :
    tooLarge n = true ↔ ArraySearch.limit * 2^1074 < units := by
  rw [tooLarge,pos]
  exact decide_eq_true_iff

theorem changes {n : Number} (large : tooLarge n = true) : count .draft n = none := by
  rw [count]
  split
  · rfl
  · exact ite_eq_left ⟨rfl,large⟩

theorem safe_natural {k : Nat} (safe : k ≤ ArraySearch.limit) :
    tooLarge (.ofNat k) = false := by
  have small : k ≤ 2^53 := Nat.le_trans safe (by decide)
  rw [tooLarge,Number.natural_exact small]
  exact decide_eq_false (Nat.not_lt_of_ge (Nat.mul_le_mul_right _ safe))

theorem boundary :
    count .fixed (.ofNat (2^53)) = some (.finite (2^53)) ∧
    count .draft (.ofNat (2^53)) = none ∧
    count .draft (.ofNat ArraySearch.limit) = some (.finite ArraySearch.limit) := by
  decide +kernel

theorem trunc_negative_fraction (ed : Edition) (x : Number) {units : Nat}
    (e : x.finiteUnits = some (true,units)) (small : units < 2^1074) :
    count ed x = some (.finite 0) := by
  have notNan : x ≠ Number.nan := by intro eq; cases eq; cases e
  have safe : tooLarge x = false := by rw [tooLarge,e]
  rw [count,ite_eq_right notNan,ite_eq_right (by intro h; rw [safe] at h; cases h.2),
    ArraySearch.trunc_finite e,Nat.div_eq_of_lt small]
  rfl

end Guard

end JsProof.Objects.Iteration
