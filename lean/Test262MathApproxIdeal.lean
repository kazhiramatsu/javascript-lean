import Test262MathSqrtExact
import Test262NumberSpellingExponent
import ObjectMathSpecialRules

/-!
Exact reference answers for a restricted positive finite branch of ES2025 Math.hypot, log10, log2 and pow. An integer logarithm is certified by its inverse power, the norm by the exact square-root theorem, and reciprocal underflow by comparison with half the least positive binary64. These do not add approximation requirements to ECMAScript.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathApprox
open JsProof.Values
open Decimal (scale Rounded)

inductive Base where
  | two | ten
  deriving Repr, Lean.ToExpr

def Base.value : Base → Nat
  | .two => 2
  | .ten => 10

inductive Query where
  | logarithm (b : Base) (x : Number)
  | norm (x y : Nat)
  | reciprocal (b n : Nat)
  deriving Repr, Lean.ToExpr

abbrev Policy := Query → Number

def Encodes (x : Number) (n : Nat) := x.finiteUnits = some (false,n*scale)

inductive Ideal : Query → Number → Prop
  | logarithm {b : Base} {e : Nat} :
      0 < e → Encodes x (b.value^e) → Encodes y e → Ideal (.logarithm b x) y
  | norm : Encodes (.ofNat a) a → Encodes (.ofNat b) b → 0 < a*a + b*b →
      Encodes (.ofNat (a*a+b*b)) (a*a+b*b) → MathSqrt.Exact (.ofNat (a*a+b*b)) y →
      Ideal (.norm a b) y
  | reciprocal : 0 < n → Encodes (.ofNat b) b → Encodes (.ofNat n) n →
      Rounded false 1 (b^n) y → Ideal (.reciprocal b n) y

theorem power_two (big : 1076 ≤ n) : Rounded false 1 (2^n) .posZero := by
  have strict : scale+scale < 2^n :=
    Nat.lt_of_lt_of_le (by decide +kernel : scale + scale < 2^1076)
      (Nat.pow_le_pow_right (by decide) big)
  rw [Rounded,Nat.one_mul]
  exact ⟨Nat.pow_pos (by decide),0,NumberSpelling.nearest_zero _ _ strict,rfl⟩

theorem power_one (n : Nat) : Rounded false 1 (1^n) (.ofNat 1) := by
  rw [Nat.one_pow]
  exact (Decimal.ofRatio_iff _ _ _ _).mp (by decide +kernel)

def logCandidate (b : Base) (x : Number) : Nat → Option Number
  | 0 => none
  | n+1 =>
    if x = .ofNat (b.value^(n+1)) then some (.ofNat (n+1)) else logCandidate b x n

theorem log_candidate (b : Base) (x : Number) (small : n ≤ 3)
    (hit : logCandidate b x n = some y) : Ideal (.logarithm b x) y := by
  induction n with
  | zero => cases hit
  | succ n ih =>
    rw [logCandidate] at hit
    split at hit
    next same =>
      have bound : b.value^(n+1) ≤ 2^53 := by
        have positive : 0 < b.value := by cases b <;> decide
        exact Nat.le_trans (Nat.pow_le_pow_right positive small) (by cases b <;> decide)
      cases hit
      exact .logarithm (Nat.succ_pos n) (same ▸ Number.natural_exact bound)
        (Number.natural_exact (Nat.le_trans small (by decide)))
    next => exact ih (Nat.le_trans (Nat.le_succ n) small) hit

def candidate : Query → Option Number
  | .logarithm b x => logCandidate b x 3
  | .norm a b =>
    if a ≤ 2^53 ∧ b ≤ 2^53 ∧ 0 < a*a+b*b ∧ a*a+b*b ≤ 2^53 then
      some (MathSqrt.root (.ofNat (a*a+b*b))) else none
  | .reciprocal 2 n => if 1076 ≤ n ∧ n ≤ 2^53 then some .posZero else none
  | .reciprocal 1 n => if 0 < n ∧ n ≤ 2^53 then some (.ofNat 1) else none
  | .reciprocal _ _ => none

theorem candidate_ideal (ok : candidate q = some y) : Ideal q y := by
  cases q with
  | logarithm b x => exact log_candidate b x (Nat.le_refl _) ok
  | norm a b =>
    rw [candidate] at ok
    split at ok
    next small =>
      cases ok
      exact .norm (Number.natural_exact small.1) (Number.natural_exact small.2.1)
        small.2.2.1 (Number.natural_exact small.2.2.2) (MathSqrt.exact_iff.mp rfl)
    next => cases ok
  | reciprocal b n =>
    cases b with
    | zero => cases ok
    | succ b =>
      cases b with
      | zero =>
        rw [candidate] at ok
        split at ok
        next yes =>
          cases ok
          exact .reciprocal yes.1 (Number.natural_exact (by decide)) (Number.natural_exact yes.2)
            (power_one _)
        next => cases ok
      | succ b =>
        cases b with
        | zero =>
          rw [candidate] at ok
          split at ok
          next yes =>
            cases ok
            exact .reciprocal (Nat.lt_of_lt_of_le (by decide : 0 < 1076) yes.1)
              (Number.natural_exact (by decide)) (Number.natural_exact yes.2) (power_two yes.1)
          next => cases ok
        | succ b => cases ok

end JsProof.Test262.MathApprox
