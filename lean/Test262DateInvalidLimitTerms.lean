import Test262DateInvalidISOHistory
import Test262DateRounding

/-! Evaluate the helper and its callers from the input literals. Every
finite addition carries a nearest-even witness on a common binary grid. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateInvalidLimit
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)
open DateInvalidISO (Active Clock Invalidated Observed realm initial ready allowed)
set_option exponentiation.threshold 4096

structure Comparison where
  constant : Number
  delta : Number
  expected : Bool
  deriving Lean.ToExpr

def checkComparison (base : Number) (q : Comparison) :=
  match ObjectBox.numeric false base q.delta with
  | none => false
  | some n => decide (q.constant.strictEqual n = q.expected)

def Compared (base : Number) (q : Comparison) : Prop :=
  ∃ n, DateRounding.Addition base q.delta n ∧ q.constant.strictEqual n = q.expected

theorem compared {base q} (ok : checkComparison base q = true) : Compared base q := by
  unfold checkComparison at ok
  cases sum : ObjectBox.numeric false base q.delta with
  | none => rw [sum] at ok; cases ok
  | some n =>
    rw [sum] at ok
    exact ⟨n,DateRounding.addition sum,of_decide_eq_true ok⟩

def comparisons (base : Number) : List Comparison → Bool
  | [] => true
  | q :: qs => checkComparison base q && comparisons base qs

inductive ComparedAll (base : Number) : List Comparison → Prop where
  | stop : ComparedAll base []
  | next : Compared base q → ComparedAll base qs → ComparedAll base (q::qs)

theorem checked {base qs} (ok : comparisons base qs = true) : ComparedAll base qs := by
  induction qs with
  | nil => exact .stop
  | cons q qs ih =>
    rw [comparisons,Bool.and_eq_true] at ok
    exact .next (compared ok.1) (ih ok.2)

inductive Term where
  | maximum
  | infinity
  | add (delta : Number)
  deriving Lean.ToExpr

def Term.eval (base : Number) : Term → Option Number
  | .maximum => some Decimal.maxValue
  | .infinity => some .posInfinity
  | .add n => ObjectBox.numeric false base n

inductive Evaluates (base : Number) : Term → Number → Prop where
  | maximum : IntrinsicOwn.Reads initial.heap 23 (key "MAX_VALUE") (ClipWrite.arg Decimal.maxValue) →
      Evaluates base .maximum Decimal.maxValue
  | infinity : Evaluates base .infinity .posInfinity
  | sum : DateRounding.Addition base d out → Evaluates base (.add d) out

theorem evaluated {base x n} (ok : Term.eval base x = some n) : Evaluates base x n := by
  cases x with
  | maximum => cases ok; exact .maximum (IntrinsicOwn.HasSlot.read ready.maximum)
  | infinity => cases ok; exact .infinity
  | add d => exact .sum (DateRounding.addition ok)

structure Entry where
  neg : Bool
  term : Term
  deriving Lean.ToExpr

def signed (neg : Bool) (x : Number) := if neg then x.negate else x

def values (base : Number) : List Entry → Option (List Number)
  | [] => some []
  | x :: tail => do
    let first ← x.term.eval base
    let rest ← values base tail
    return signed x.neg first :: rest

inductive Produced (base : Number) : List Entry → List Number → Prop where
  | done : Produced base [] []
  | cons : Evaluates base x u → Produced base xs us →
      Produced base (⟨neg,x⟩ :: xs) (signed neg u :: us)

theorem produced {base xs ns} (ok : values base xs = some ns) : Produced base xs ns := by
  induction xs generalizing ns with
  | nil => cases ok; exact .done
  | cons row xs ih =>
    obtain ⟨neg,t⟩ := row
    rw [values] at ok
    obtain ⟨u,first,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨us,rest,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact .cons (evaluated first) (ih rest)

theorem Produced.size (proof : Produced base xs ns) : xs.length = ns.length := by
  induction proof with
  | done => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

end JsProof.Test262.DateInvalidLimit
