import ObjectMathSpecialRules
import ObjectBufferRound
import Test262CompoundNumbers

/-! Exact Math operations after the arguments have been evaluated.
Min, max and hypot receive the complete list of numeric conversions.
No short circuit may skip an observable argument conversion. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.MathExact
open Values (Number)
open Objects.DataViews (SmallFloat)
open Compound.ArithmeticNumber (unsigned signed)

def infinite (n : Number) := !n.isFinite && !n.isNaN

def hypotenuse (xs : List Number) : Option Number :=
  if xs.any infinite then some .posInfinity
  else if xs.any Number.isNaN then some .nan
  else if xs.all Number.isZero then some .posZero
  else none

inductive Hypot (xs : List Number) : Number → Prop where
  | infinity (has : xs.any infinite = true) : Hypot xs .posInfinity
  | nan (finite : xs.any infinite = false) (has : xs.any Number.isNaN = true) :
      Hypot xs .nan
  | zero (finite : xs.any infinite = false) (numeric : xs.any Number.isNaN = false)
      (emptyOrZero : xs.all Number.isZero = true) : Hypot xs .posZero

theorem hypot_rule {xs y} (ok : hypotenuse xs = some y) : Hypot xs y := by
  unfold hypotenuse at ok
  cases inf : xs.any infinite with
  | true => rw [inf] at ok; cases ok; exact .infinity inf
  | false =>
    rw [inf] at ok
    cases nan : xs.any Number.isNaN with
    | true => rw [nan] at ok; cases ok; exact .nan inf nan
    | false =>
      rw [nan] at ok
      cases zeros : xs.all Number.isZero with
      | false => rw [zeros] at ok; cases ok
      | true => rw [zeros] at ok; cases ok; exact .zero inf nan zeros

def improves (greatest : Bool) (current newValue : Number) :=
  if greatest then
    (newValue.sameValue .posZero && current.sameValue .negZero) || newValue.gt current
  else (newValue.sameValue .negZero && current.sameValue .posZero) || newValue.lt current

def extreme (greatest : Bool) : Number → List Number → Number
  | best,[] => best
  | best,n::ns =>
    if n.isNaN then .nan
    else extreme greatest (if improves greatest best n then n else best) ns

def seed (greatest : Bool) : Number := if greatest then .negInfinity else .posInfinity

inductive Extreme (greatest : Bool) : Number → List Number → Number → Prop where
  | nil : Extreme greatest best [] best
  | nan : Extreme greatest best (.nan::ns) .nan
  | better (ordered : n ≠ Number.nan) (update : improves greatest best n = true)
      (tail : Extreme greatest n ns z) : Extreme greatest best (n::ns) z
  | retain (ordered : n ≠ Number.nan) (keep : improves greatest best n = false)
      (tail : Extreme greatest best ns z) : Extreme greatest best (n::ns) z

theorem extreme_rule (greatest : Bool) (best : Number) (xs : List Number) :
    Extreme greatest best xs (extreme greatest best xs) := by
  induction xs generalizing best with
  | nil => exact .nil
  | cons n ns ih =>
    rw [extreme]
    cases invalid : n.isNaN with
    | true =>
      have nan := (Number.isNaN_iff n).mp invalid
      subst n
      exact .nan
    | false =>
      have ordered : n ≠ Number.nan := by intro eq; subst n; cases invalid
      cases better : improves greatest best n with
      | true => exact .better ordered better (ih _)
      | false => exact .retain ordered better (ih _)

theorem zeros :
    extreme true .negZero [.posZero] = .posZero ∧
    extreme false .posZero [.negZero] = .negZero ∧
    hypotenuse [.nan,.negInfinity] = some .posInfinity := by decide +kernel

def compress (fmt : SmallFloat) (x : Number) := fmt.decode (fmt.encode x)

inductive Narrowed (fmt : SmallFloat) : Number → Number → Prop where
  | nan : Narrowed fmt .nan .nan
  | signed (nearest : Values.Binary64.NearestEven (Values.Binary64.units m.val)
      (fmt.quantum m.val) (fmt.round m.val)) :
      Narrowed fmt (.signed s m) (fmt.read s (fmt.narrow m.val))

theorem narrowed (fmt : SmallFloat) (x : Number) : Narrowed fmt x (compress fmt x) := by
  cases x with
  | nan => cases fmt <;> exact .nan
  | signed s m =>
    rw [compress,SmallFloat.encode,SmallFloat.decode_join (fmt.narrow_bound _)]
    exact .signed (fmt.nearest _)

def highZeros (n : Nat) := if n = 0 then 32 else 31 - n.log2

def imul (x y : Number) := Number.ofInt (signed (unsigned x * unsigned y % 2^32))

theorem wordBound (x : Number) : unsigned x < 2^32 :=
  Objects.DataViews.residue_bound 4 (Compound.ArithmeticNumber.truncate x)

theorem leading_zero_count (x : Number) (nonzero : unsigned x ≠ 0) :
    highZeros (unsigned x) + (unsigned x).log2 + 1 = 32 := by
  have fits := (Nat.log2_lt nonzero).mpr (wordBound x)
  have le : (unsigned x).log2 ≤ 31 := Nat.le_of_lt_succ fits
  rw [highZeros,ite_eq_right nonzero,Nat.sub_add_cancel le]

end JsProof.Test262.MathExact
