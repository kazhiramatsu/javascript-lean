import ObjectTemporalRoundDuration
import ObjectTemporalIncrement

/-!
GetDifferenceSettings for the default largest unit. Truncate the
binary64 increment before the bounded-integer and radix checks. For a
fixed step, reversing the internal mode for since gives the same exact
result as rounding the requested signed distance directly.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Precision
open Values (Number Text)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)

def defaults : Family → Option Measure
  | .yearMonth => some .month
  | .date => some .day
  | .dateTime | .zonedDateTime | .time | .instant => some .nanosecond
  | _ => none

def radix : Measure → Option Nat
  | .hour => some 24
  | .minute | .second => some 60
  | .millisecond | .microsecond | .nanosecond => some 1000
  | _ => none

def divides (unit : Measure) (increment : Nat) : Bool :=
  match radix unit with
  | none => true
  | some base => decide (increment < base ∧ base % increment = 0)

structure Settings where
  unit : Measure
  increment : Nat
  mode : Mode
  deriving Repr, Lean.ToExpr

structure Fields where
  smallest : Option Text := none
  amount : Option Number := none
  rounding : Option Text := none
  deriving Repr, Lean.ToExpr

def Fields.unit (a : Fields) (family : Family) :=
  match a.smallest with
  | none => defaults family
  | some u => Options.unitName u

def Fields.mode (a : Fields) :=
  match a.rounding with
  | none => some Mode.trunc
  | some m => Rounding.readMode m

def Fields.check (a : Fields) (f : Family) : Option Settings := do
  let n ← Increment.read a.amount
  let m ← a.mode
  let u ← a.unit f
  guard (divides u n)
  return ⟨u,n,m⟩

structure Accepted (a : Fields) (f : Family) (s : Settings) : Prop where
  read : Increment.Evaluates a.amount (some s.increment)
  lower : 1 ≤ s.increment
  upper : s.increment ≤ 1000000000
  mode : a.mode = some s.mode
  unit : a.unit f = some s.unit
  divides : ∀ b, radix s.unit = some b → s.increment < b ∧ b % s.increment = 0

theorem accepted {a : Fields} {f s} (ok : a.check f = some s) : Accepted a f s := by
  unfold Fields.check at ok
  cases amount : Increment.read a.amount with
  | none => rw [amount] at ok; cases ok
  | some n =>
    obtain ⟨low,high⟩ := Increment.within amount
    cases mode : a.mode with
    | none => rw [amount,mode] at ok; cases ok
    | some m =>
      cases unit : a.unit f with
      | none => rw [amount,mode,unit] at ok; cases ok
      | some u =>
        rw [amount,mode,unit] at ok
        dsimp only [Option.bind_eq_bind,Option.bind] at ok
        cases hit : divides u n <;> rw [hit] at ok <;> cases ok
        refine ⟨Increment.read_iff.mp amount,low,high,mode,unit,?_⟩
        exact fun b h => by
          unfold divides at hit
          rw [h] at hit
          exact of_decide_eq_true hit

open Rounding (signed direction orient Difference)

def value (since : Bool) (m : Mode) (x y k : Int) :=
  orient since (signed (direction since m) (y-x) k)

theorem since_value {k} (m : Mode) (x y : Int) (pos : 0 < k) :
    value true m x y k = signed m (x-y) k := by
  change -signed m.reverse (y-x) k = _
  rw [← Int.neg_sub x y]
  exact Rounding.reverse_difference m _ pos

theorem direct {k} (since : Bool) (m : Mode) (x y : Int) (pos : 0 < k) :
    Difference m (if since then x-y else y-x) k (value since m x y k) := by
  apply (Rounding.signed_iff pos).mp
  cases since
  · rfl
  · exact (since_value m x y pos).symm

theorem scaled {k : Int} {n : Nat} (step : 0 < k) (count : 1 ≤ n) : 0 < k * n :=
  Int.mul_pos step (Int.ofNat_lt.mpr count)

end JsProof.Objects.Temporal.Precision
