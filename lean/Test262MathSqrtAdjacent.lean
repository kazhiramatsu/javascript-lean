import Test262MathSqrtCut

/-!
A constant-size certificate is enough for a finite answer, including the zero edge. Each test has both directions, and the global result ranges over all alternatives through the virtual endpoint.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSqrt
open JsProof.Values
open Binary64 (units infinity)
open Decimal (scale significandAt significand_parity)

def Above (m i : Nat) := i = 0 ∨ midpoint (i-1) i < target m ∨
    (target m = midpoint (i-1) i ∧ EvenWins i (i-1))

def Under (m i : Nat) := target m < midpoint i (i+1) ∨
    (target m = midpoint i (i+1) ∧ EvenWins i (i+1))

def Adjacent (m i : Nat) := i < infinity ∧ Above m i ∧ Under m i

theorem Adjacent.best (near : Adjacent m i) : Nearest m i := by
  obtain ⟨valid,low,high⟩ := near
  refine ⟨Nat.le_of_lt valid,?_⟩
  intro j _
  rcases Nat.lt_trichotomy j i with lt|eq|gt
  · refine .inr (.inr ⟨lt,?_⟩)
    cases i with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ i =>
      have one := low.resolve_left (Nat.succ_ne_zero _)
      change midpoint i (i+1) < target m ∨ (target m = midpoint i (i+1) ∧ EvenWins (i+1) i) at one
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with same|smaller
      · cases same; exact one
      · have bound : midpoint i (i+1) ≤ target m :=
          one.elim Nat.le_of_lt (fun z => Nat.le_of_eq z.1.symm)
        exact .inl (Nat.lt_of_lt_of_le (midpoint_left smaller _) bound)
  · exact .inl eq.symm
  · refine .inr (.inl ⟨gt,?_⟩)
    rcases Nat.eq_or_lt_of_le gt with same|larger
    · cases same; exact high
    · have bound : target m ≤ midpoint i (i+1) :=
        high.elim Nat.le_of_lt (fun z => Nat.le_of_eq z.1)
      exact .inl (Nat.lt_of_le_of_lt bound (midpoint_right _ larger))

theorem Nearest.adjacent (ok : Nearest m i) (finite : i < infinity) : Adjacent m i := by
  refine ⟨finite,?_,?_⟩
  · cases i with
    | zero => exact .inl rfl
    | succ i =>
      have h := ok.2 i (Nat.le_trans (Nat.le_succ _) ok.1)
      exact .inr (((h.resolve_left (Nat.ne_of_gt (Nat.lt_succ_self _))).resolve_left
        (fun p => Nat.not_lt.mpr (Nat.le_succ _) p.1)).2)
  · have h := ok.2 (i+1) finite
    exact ((h.resolve_left (Nat.ne_of_lt (Nat.lt_succ_self _))).resolve_right
      (fun p => Nat.not_lt.mpr (Nat.le_succ _) p.1)).2

def verify (m i : Nat) : Bool :=
  decide (i < infinity) && (decide (i = 0 ∨ midpoint (i-1) i < target m ∨
    (target m = midpoint (i-1) i ∧ i%2 = 0 ∧ (i-1)%2 = 1)) &&
    decide (target m < midpoint i (i+1) ∨
    (target m = midpoint i (i+1) ∧ i%2 = 0 ∧ (i+1)%2 = 1)))

theorem verify_iff : verify m i = true ↔ Adjacent m i := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    decide_eq_true_eq,Adjacent,Above,Under,EvenWins,EvenWins,significand_parity,
    significand_parity,significand_parity]

end JsProof.Test262.MathSqrt
