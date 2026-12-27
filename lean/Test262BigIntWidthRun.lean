import Test262BigIntWidthCall

/-! One Script may exercise either intrinsic and may check for thrown
errors as well as exact results. The only unobserved normal results
are standalone expression statements in the ordered-effect subset. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BigIntWidth
open Objects

inductive Goal where
  | exactValue (result : Result)
  | returns
  deriving Repr, Lean.ToExpr

def Goal.ok : Goal → Result → Bool
  | .exactValue expected,actual => decide (actual = expected)
  | .returns,.value _ => true
  | .returns,.error _ => false

inductive Satisfied : Goal → Result → Prop where
  | equal : Satisfied (.exactValue result) result
  | normal : Satisfied .returns (.value z)

theorem goal_iff : Goal.ok goal result = true ↔ Satisfied goal result := by
  constructor
  · intro ok
    cases goal with
    | exactValue =>
      rw [Goal.ok,decide_eq_true_eq] at ok
      cases ok;exact .equal
    | returns => cases result with
      | value => exact .normal
      | error => cases ok
  · intro valid
    cases valid with
    | equal => rw [Goal.ok,decide_eq_true_eq]
    | normal => rfl

inductive Statement where
  | typeOf (method : Option Kind) (name : Values.Text)
  | invoke (p : Call) (goal : Goal)
  | count (n : Nat)
  deriving Repr, Lean.ToExpr

def functionText := Assignments.ascii "function"

def step (i : Nat) : Statement → Option Nat
  | .typeOf _ text => if text = functionText then some i else none
  | .count n => if i = n then some i else none
  | .invoke p goal => do
    let (v,j) ← evaluate p i
    if goal.ok v then some j else none

inductive Transition (i : Nat) : Statement → Nat → Prop where
  | typeOf : Methods → Transition i (.typeOf k functionText) i
  | invoke : Invoked p i result j → Satisfied expectation result →
      Transition i (.invoke p expectation) j
  | count : Transition i (.count i) i

theorem stepped (ok : step i stmt = some j) : Transition i stmt j := by
  cases stmt with
  | typeOf =>
    rw [step] at ok
    split at ok
    next same => cases same;cases ok;exact .typeOf standard
    next => cases ok
  | count =>
    rw [step] at ok
    split at ok
    next same => cases same;cases ok;exact .count
    next => cases ok
  | invoke p goal =>
    rw [step] at ok
    obtain ⟨⟨v,k⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
    change (if goal.ok v then some k else none) = some j at rest
    split at rest
    next matched => cases rest;exact .invoke (evaluate_sound ran) (goal_iff.mp matched)
    next => cases rest

abbrev Program := List Statement

def run : Nat → Program → Option Nat
  | i,[] => some i
  | i,stmt :: rest => do run (← step i stmt) rest

inductive Trace : Nat → Program → Nat → Prop where
  | done : Trace i [] i
  | next : Transition i op j → Trace j rest k → Trace i (op :: rest) k

theorem trace (ran : run i p = some j) : Trace i p j := by
  induction p generalizing i with
  | nil => cases ran;exact .done
  | cons _ _ ih =>
    obtain ⟨_,now,later⟩ := Assign.bind_some_iff.mp ran
    exact .next (stepped now) (ih later)

def check (p : Program) := (run 0 p).isSome

def Verified (p : Program) := Methods ∧ ∃ i, Trace 0 p i

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases result : run 0 p with
  | none => rw [result] at ok;cases ok
  | some i => exact ⟨standard,i,trace result⟩

end JsProof.Test262.BigIntWidth
