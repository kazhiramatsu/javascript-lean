import NumberPrecision
import ValueDomain

/- Pure multiplication and division by a positive integer literal.
   Only exactly representable nonnegative safe integers are admitted.
   In particular the sign of zero, fractional division and rounding are
   never inferred from a host integer approximation. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Classes
open Values

def Whole (x : Datum) (a : Nat) : Prop :=
  a < 2^53 ∧ ∃ n : Number, x = .number n ∧ n.finiteUnits = some (false,a * 2^1074)

def toWhole : Datum → Option Nat
  | .number n =>
    match n.finiteUnits with
    | some (false,u) =>
      let a := u / (2^1074)
      if a < 2^53 ∧ a * 2^1074 = u then some a else none
    | _ => none
  | _ => none

theorem toWhole_exact {x : Datum} {a : Nat} (ok : toWhole x = some a) : Whole x a := by
  cases x with
  | number n =>
    cases value : n.finiteUnits with
    | none => simp only [toWhole,value] at ok; cases ok
    | some pair =>
      obtain ⟨sign,u⟩ := pair
      cases sign with
      | true => simp only [toWhole,value] at ok; cases ok
      | false =>
        simp only [toWhole,value] at ok
        split at ok
        · rename_i accepted
          cases ok
          exact ⟨accepted.1,n,rfl,value.trans (by rw [accepted.2])⟩
        · cases ok
  | _ => cases ok

theorem whole_nat {n : Nat} (bound : n < 2^53) :
    Whole (.number (.ofNat n)) n :=
  ⟨bound,_,rfl,Number.natural_exact (Nat.le_of_lt bound)⟩

def scaled (divide : Bool) (x : Datum) (k : Nat) : Option Datum :=
  match toWhole x with
  | none => none
  | some a =>
    let b := if divide then a / k else a * k
    if 0 < k ∧ k < 2^53 ∧ b < 2^53 ∧ (if divide then b*k = a else b = a*k) then
      some (.number (.ofNat b))
    else none

theorem scaled_exact {divide : Bool} {x v : Datum} {k : Nat}
    (ok : scaled divide x k = some v) :
    ∃ a b, Whole x a ∧ Whole (.number (.ofNat k)) k ∧ Whole v b ∧
      0 < k ∧ (if divide then b*k = a else b = a*k) := by
  cases input : toWhole x with
  | none => simp only [scaled,input] at ok; cases ok
  | some a =>
    simp only [scaled,input] at ok
    let b := if divide then a / k else a * k
    by_cases exactValue : 0 < k ∧ k < 2^53 ∧ b < 2^53 ∧ (if divide then b*k = a else b = a*k)
    · rw [ite_eq_left exactValue] at ok
      cases ok
      exact ⟨a,_,toWhole_exact input,whole_nat exactValue.2.1,
        whole_nat exactValue.2.2.1,exactValue.1,exactValue.2.2.2⟩
    · rw [ite_eq_right exactValue] at ok
      cases ok

end JsProof.Test262.Classes
