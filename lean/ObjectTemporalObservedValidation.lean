import ObjectTemporalObservedPlan

/-!
The unit group is checked only after all Gets in the plan. Two
individually permitted units can still be inverted. Rounding to hours
uses the full day as its inclusive limit for Instant and the exclusive
limit for wall-clock rounding.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Observed
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

inductive Reason where
  | unit (key : Field)
  | inverted (largest smallest : Measure)
  | increment (step limit : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def measure (b : Bag) (key : Field) : Option Measure := do
  let .text x ← fetch key b | none
  Options.unitName x

def limit (instant : Bool) : Measure → Option Nat
  | .hour => some 24
  | .minute => some (if instant then 1440 else 60)
  | .second => some (if instant then 86400 else 60)
  | .millisecond => some (if instant then 86400000 else 1000)
  | .microsecond => some (if instant then 86400000000 else 1000)
  | .nanosecond => some (if instant then 86400000000000 else 1000)
  | _ => none

def allowed (instant : Bool) (step max : Nat) : Bool :=
  decide (0 < step ∧ step ≤ max ∧ (instant = true ∨ step < max) ∧ max % step = 0)

def rank : Measure → Nat
  | .year => 0
  | .month => 1
  | .week => 2
  | .day => 3
  | .hour => 4
  | .minute => 5
  | .second => 6
  | .millisecond => 7
  | .microsecond => 8
  | .nanosecond => 9

def joint (f : Family) (b : Bag) : Options.Kind → Option Reason
  | .difference => do
    let a ← measure b .largestUnit
    let z ← measure b .smallestUnit
    guard (rank z < rank a)
    return .inverted a z
  | .round => do
    let .natural n ← fetch .roundingIncrement b | none
    let step ← Increment.read (some (Number.ofNat n))
    let u ← measure b .smallestUnit
    let max ← limit (decide (f = .instant)) u
    guard (allowed (decide (f = .instant)) step max = false)
    return .increment step max
  | _ => none

def fault (b : Bag) (fallback : Option Reason) : List (Field × Group) → Option Reason
  | [] => fallback
  | (k,g)::cs => do
    let u ← measure b k
    if g.contains u then fault b fallback cs else return .unit k

inductive CheckedUntil (b : Bag) (fallback : Option Reason) :
    List (Field × Group) → Reason → Prop where
  | done : fallback = some err → CheckedUntil b fallback [] err
  | reject : measure b k = some m → g.contains m = false →
      CheckedUntil b fallback ((k,g)::cs) (.unit k)
  | next : measure b k = some m → g.contains m = true → CheckedUntil b fallback cs e →
      CheckedUntil b fallback ((k,g)::cs) e

variable {b : Bag} {e : Reason} {fb : Option Reason} {checks : List (Field × Group)}

theorem first_fault : fault b fb checks = some e ↔ CheckedUntil b fb checks e := by
  constructor
  · induction checks with
    | nil => exact CheckedUntil.done
    | cons item cs ih =>
      obtain ⟨k,g⟩ := item
      intro eq
      obtain ⟨m,read,out⟩ := Assign.bind_some_iff.mp eq
      by_cases ok : g.contains m = true
      · rw [ite_eq_left ok] at out
        exact .next read ok (ih out)
      · rw [ite_eq_right ok] at out
        cases out
        exact .reject read (Bool.eq_false_iff.mpr ok)
  · intro proof
    induction proof with
    | done eq => exact eq
    | reject hit bad =>
      rw [fault,hit]
      dsimp only [Bind.bind,Option.bind]
      rw [ite_eq_right (Bool.eq_false_iff.mp bad)]
      rfl
    | next hit ok _ ih =>
      rw [fault,hit]
      dsimp only [Bind.bind,Option.bind]
      rw [ite_eq_left ok]
      exact ih

end JsProof.Objects.Temporal.Observed
