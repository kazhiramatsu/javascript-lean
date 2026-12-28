import Test262ClassicForTrapRun
import Test262ForInEvalSearch

/-!
The original two-effect guard uses bitwise AND on inequalities.
Consequently a passing assertion alone guarantees that at least one
value matches. The separate execution theorem identifies both writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForTrap
open ClassicFor (Action Begin Countdown Execution Final Loop Tick Trace always skip)
open ForOf (Exit Scalar)
open JsProof.Values (Text)
open GeneratorMeta (ascii)

inductive Guard where
  | empty
  | notReached
  | reached (expected : Text)
  | effects (a b : Text)
  | count (n : Nat)
  deriving Lean.ToExpr

def Guard.check (g : Guard) (s : Slots) : Bool :=
  match g with
  | .empty => true
  | .notReached => s.reached.isNone
  | .reached expected => decide (s.reached = some expected)
  | .count n => Harness.strict (.number (.ofNat s.counter)) (.number (.ofNat n))
  | .effects a b =>
    let left := decide (s.left ≠ some a)
    let right := decide (s.right ≠ some b)
    !ForInEval.both left right && s.reached.isNone

def Guard.Holds (g : Guard) (s : Slots) : Prop :=
  match g with
  | .empty => True
  | .notReached => s.reached = none
  | .reached expected => s.reached = some expected
  | .count n => Harness.strict (.number (.ofNat s.counter)) (.number (.ofNat n)) = true
  | .effects a b => (s.left = some a ∨ s.right = some b) ∧ s.reached = none

theorem bitwise (a b : Text) (s : Slots) :
    (Guard.effects a b).check s = true ↔
      (s.left = some a ∨ s.right = some b) ∧ s.reached = none := by
  rw [Guard.check]
  dsimp only
  rw [ForInEval.numeric]
  by_cases left : s.left = some a
  · simp [left]
  · by_cases right : s.right = some b
    · simp [left,right]
    · simp [left,right]

theorem guards (g : Guard) (s : Slots) : g.check s = true ↔ g.Holds s := by
  cases g with
  | empty => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | notReached => exact Option.isNone_iff_eq_none
  | reached _ => exact decide_eq_true_iff
  | count _ => exact Iff.rfl
  | effects a b => exact bitwise a b s

structure Program where
  code : Code
  expected : Scalar
  guard : Guard
  deriving Lean.ToExpr

def check (p : Program) :=
  Harness.strict p.code.reason.datum p.expected.datum && p.guard.check p.code.store

def Observed (p : Program) :=
  ∃ n r x s, Execution p.code.loop [] n {} r ∧ catchValue r = some (x,s) ∧
    Harness.strict x.datum p.expected.datum = true ∧ p.guard.Holds s

theorem check_iff {p} : check p = true ↔ Observed p := by
  rw [check,Bool.and_eq_true,guards]
  constructor
  · exact fun ok => ⟨_,_,_,_,complete p.code,caught p.code,ok⟩
  · rintro ⟨n,r,x,s,ran,seen,rest⟩
    rw [(characterize.mp ran).2,caught] at seen
    cases seen
    exact rest

end JsProof.Test262.ClassicForTrap
