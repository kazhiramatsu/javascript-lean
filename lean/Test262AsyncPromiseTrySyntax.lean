import Test262PromiseMethod
import Test262AsyncPromiseIterSyntax

/-!
A closed invocation of the 16th edition Promise.try. The sole derived class forwards the executor unchanged. No source mutates prototypes or has custom species. Primitive literals and fixed identities are resolved before the call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseTry
open Async (Outcome)
open PromiseMethod (Pair World)

inductive Family where
  | base
  | sub
  deriving Repr, DecidableEq, Lean.ToExpr

def Family.instanceOf (actual target : Family) : Bool :=
  decide (actual = target) || decide (actual = .sub ∧ target = .base)

theorem Family.instance_iff (actual target : Family) :
    actual.instanceOf target = true ↔ actual = target ∨ actual = .sub ∧ target = .base := by
  rw [instanceOf,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]

theorem Family.derived : Family.sub.instanceOf .sub = true ∧
    Family.sub.instanceOf .base = true ∧ Family.base.instanceOf .sub = false :=
  ⟨rfl,rfl,rfl⟩

-- Three disjoint, non-thenable object references reserved by the closed realm.
def sentinel := Async.Value.object 0
def errorRef := Async.Value.object 1
def testConstructor := Async.Value.object 2

def initial : World := {nextObject := 3}

inductive Body where
  | exit (abrupt : Bool) (value : Async.Value)
  | raiseTest
  | arguments (expected : List Async.Value)
  deriving Repr, Lean.ToExpr

inductive Client where
  | direct
  | same (expected : Async.Value)
  | caught (instanceOf : Family) (expected : Async.Value)
  | throws
  deriving Repr, Lean.ToExpr

structure File where
  family : Family
  args : List Async.Value
  body : Body
  client : Client
  deriving Repr, Lean.ToExpr

def File.helper (f : File) : Bool :=
  match f.body with
  | .arguments _ => true
  | _ => false

-- The receiver is the value passed to Call. The body never reads this.
structure Invocation where
  cap : Pair
  family : Family
  receiver : Async.Value
  args : List Async.Value
  returned : Outcome
  deriving Repr

structure Context where
  invocation : Invocation
  checked : Option Pair
  observed : Nat
  notice : Pair
  deriving Repr

structure Snapshot where
  context : Context
  world : World
  deriving Repr

end JsProof.Test262.AsyncPromiseTry
