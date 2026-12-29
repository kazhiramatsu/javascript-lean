import Test262Decimal
import ObjectDateNumber

/-!
Literal conversion for calendar fields. Fractions round to binary64
before truncation. The shortcut for exact integer fields is justified
by finiteUnits. A negative zero expectation retains its sign.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateFields
open Objects.Dates Values

inductive Term where
  | integer (neg : Bool) (magnitude : Nat)
  | decimal (neg : Bool) (coefficient places : Nat)
  | infinity (neg : Bool)
  | nan
  | undef
  deriving Repr, Lean.ToExpr

def integer (neg : Bool) (n : Nat) : Int := if neg then -(Int.ofNat n) else n

def whole (neg : Bool) (n : Nat) : Number :=
  if neg then (Number.ofNat n).negate else .ofNat n

def number : Term → Option Number
  | .integer neg n => some (whole neg n)
  | .decimal neg n p => Decimal.ofParts neg n (-(p : Int))
  | .infinity neg => some (if neg then .negInfinity else .posInfinity)
  | .nan | .undef => some .nan

inductive Numbered : Term → Number → Prop where
  | integer : Numbered (.integer neg n) (whole neg n)
  | decimal {n p : Nat} : n < 10^20 → (-(p : Int)).natAbs ≤ 4096 →
      Decimal.Rounded neg (Decimal.parts n (-(p : Int))).1
        (Decimal.parts n (-(p : Int))).2 x →
      Numbered (.decimal neg n p) x
  | infinity : Numbered (.infinity neg) (if neg then .negInfinity else .posInfinity)
  | nan : Numbered .nan .nan
  | undef : Numbered .undef .nan

theorem numbered {a x} (ran : number a = some x) : Numbered a x := by
  cases a with
  | integer => cases ran; exact .integer
  | decimal neg n p =>
    obtain ⟨bound,exponent,rounding⟩ := (Decimal.ofParts_iff _ _ _ _).mp ran
    exact .decimal bound exponent rounding
  | infinity => cases ran; exact .infinity
  | nan => cases ran; exact .nan
  | undef => cases ran; exact .undef

def truncate (x : Number) : Epoch :=
  match x.finiteUnits with
  | none => .invalid
  | some (negative,u) => .finite (integer negative (u / 2^1074))

theorem trunc_exact {i : Int} (small : i.natAbs ≤ 2^53) :
    truncate (.ofInt i) = .finite i := by
  rw [truncate,Number.int_exact small]
  dsimp only
  rw [Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
  cases i with
  | ofNat n =>
    have h : ¬ Int.ofNat n < 0 := Int.not_lt_of_ge (Int.natCast_nonneg _)
    rw [decide_eq_false h]
    rfl
  | negSucc n =>
    rw [decide_eq_true (Int.negSucc_lt_zero n)]
    rfl

theorem trunc_whole (neg : Bool) {n} (small : n ≤ 2^53) :
    truncate (whole neg n) = .finite (integer neg n) := by
  cases neg with
  | false => exact trunc_exact (i := .ofNat n) small
  | true =>
    cases n with
    | zero => rfl
    | succ n => exact trunc_exact (i := .negSucc n) small

def field : Term → Option Epoch
  | .integer neg n => if n ≤ 2^53 then some (.finite (integer neg n)) else
    some (truncate (whole neg n))
  | a => (number a).map truncate

def FieldOf (a : Term) (v : Epoch) := ∃ x, Numbered a x ∧ truncate x = v

theorem projected {a v} (ok : field a = some v) : FieldOf a v := by
  cases a with
  | integer neg n =>
    rw [field] at ok
    split at ok
    · next small => cases ok; exact ⟨_,.integer,trunc_whole neg small⟩
    · cases ok; exact ⟨_,.integer,rfl⟩
  | decimal neg n p =>
    cases got : number (.decimal neg n p) with
    | none => change (number _).map truncate = some _ at ok;rw [got] at ok;cases ok
    | some x =>
      change (number _).map truncate = some _ at ok
      rw [got] at ok
      cases ok
      exact ⟨_,numbered got,rfl⟩
  | infinity neg => cases ok;exact ⟨_,.infinity,rfl⟩
  | nan => cases ok;exact ⟨_,.nan,rfl⟩
  | undef => cases ok;exact ⟨_,.undef,rfl⟩

end JsProof.Test262.DateFields
