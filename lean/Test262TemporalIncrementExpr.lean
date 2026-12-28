import ObjectTemporalIncrement
import Test262TemporalOptions
import Test262Decimal
import Test262CompoundNumbers

/-!
Expressions in the roundingIncrement slot. Names refer to the
unchanged global NaN and Infinity. The exponent and binary addition
are distinct operations. Preserve the decimal spelling as a rational
until the existing binary64 nearest-even conversion.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrement
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)

open Compound.ArithmeticNumber (sum)

inductive Expr where
  | nan
  | infinity (neg : Bool)
  | natural (neg : Bool) (n : Nat)
  | decimal (n digit : Nat)
  | billionPlus (n : Nat)
  deriving Repr, Lean.ToExpr

def Expr.eval : Expr → Option Number
  | .nan => some .nan
  | .infinity neg => some (if neg then .negInfinity else .posInfinity)
  | .natural neg n => if n ≤ 2^53 then
      some (if neg then (Number.ofNat n).negate else Number.ofNat n) else none
  | .decimal n d =>
    if d < 10 ∧ n < 10^18 then Decimal.ofRatio false (10*n+d) 10 else none
  | .billionPlus n =>
    if n ≤ 2^53 then sum (.ofNat (10^9)) (.ofNat n) else none

inductive ValueOf : Expr → Number → Prop where
  | nan : ValueOf .nan .nan
  | infinity (neg) : ValueOf (.infinity neg) (if neg then .negInfinity else .posInfinity)
  | natural (neg n) : n ≤ 2^53 →
      ValueOf (.natural neg n) (if neg then (Number.ofNat n).negate else Number.ofNat n)
  | decimal {n d x} : d < 10 → n < 10^18 → Decimal.Rounded false (10*n+d) 10 x →
      ValueOf (.decimal n d) x
  | add {n x} : n ≤ 2^53 → sum (.ofNat (10^9)) (.ofNat n) = some x →
      ValueOf (.billionPlus n) x

theorem eval_iff {e : Expr} {x} : e.eval = some x ↔ ValueOf e x := by
  constructor
  · cases e <;> rw [Expr.eval]
    · rintro h; cases h; exact .nan
    · rintro h; cases h; exact .infinity _
    · split
      · next ok => rintro h; cases h; exact .natural _ _ ok
      · intro h; cases h
    · split
      · next ok => exact fun h => .decimal ok.1 ok.2 ((Decimal.ofRatio_iff ..).mp h)
      · intro h; cases h
    · split
      · next ok => exact .add ok
      · intro h; cases h
  · intro h
    cases h with
    | nan | infinity => rfl
    | natural _ _ ok => rw [Expr.eval,ite_eq_left ok]
    | decimal a b ok => rw [Expr.eval,ite_eq_left ⟨a,b⟩]; exact (Decimal.ofRatio_iff ..).mpr ok
    | add ok h => rw [Expr.eval,ite_eq_left ok]; exact h

def fails (e : Expr) : Bool :=
  match e.eval with
  | none => false
  | some x => (Increment.read (some x)).isNone

theorem fails_iff {e} : fails e = true ↔
    ∃ x, ValueOf e x ∧ Increment.Evaluates (some x) none := by
  constructor
  · intro h
    unfold fails at h
    cases eq : e.eval with
    | none => rw [eq] at h; cases h
    | some x =>
      rw [eq] at h
      exact ⟨x,eval_iff.mp eq,Increment.read_iff.mp (Option.isNone_iff_eq_none.mp h)⟩
  · rintro ⟨x,v,bad⟩
    rw [fails,eval_iff.mpr v]
    exact Option.isNone_iff_eq_none.mpr (Increment.read_iff.mpr bad)

theorem expression_unique {e a b} (x : ValueOf e a) (y : ValueOf e b) : a = b :=
  Option.some.inj ((eval_iff.mpr x).symm.trans (eval_iff.mpr y))

end JsProof.Test262.TemporalIncrement
