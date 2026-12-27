import Test262AsyncPromiseTrySynchronous
import Test262AsyncPromiseTryLex
import NumberPrecision

/-!
These methods execute inside ordinary Scripts. A primitive receiver, an indirect reference to the non-constructible eval, and an abrupt user constructor are separate cases. The derived constructor forwards its argument before capturing the executor in a lexical variable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseTry
open AsyncPromiseTry (Family Invocation)
open PromiseMethod (Pair World)

inductive Primitive where
  | scalar (v : Values.Datum)
  | symbol
  deriving Repr, Lean.ToExpr

inductive Attempt where
  | primitive (value : Primitive)
  | indirectEval
  | throwing
  deriving Repr, Lean.ToExpr

inductive ExceptionKind where
  | typeError
  | testError
  deriving Repr, DecidableEq, Lean.ToExpr

structure Probe where
  receiver : Attempt
  expected : ExceptionKind
  deriving Repr, Lean.ToExpr

structure Capture where
  count : Nat
  kind : Values.Text
  deriving Repr, Lean.ToExpr

structure Inspect where
  constructor : Family
  target : Family
  positive : Bool
  deriving Repr, Lean.ToExpr

inductive File where
  | invalid (tests : List Probe)
  | direct (probe : Inspect)
  | counted (probe : Inspect) (capture : Capture)
  deriving Repr, Lean.ToExpr

structure Executor where
  pair : Pair
  deriving Repr

inductive Event where
  | symbol (id : Nat)
  | nonObject
  | nonConstructor
  | custom (id : Nat)
  | raised (reason : Async.Value)
  | allocated (family : Family) (id : Nat)
  | saved (executor : Executor)
  | increment (value : Nat)
  | callback
  | returned (id : Nat)
  deriving Repr

structure State where
  world : World := AsyncPromiseTry.initial
  symbols : Nat := 0
  count : Nat := 0
  saved : Option Executor := none
  trace : List Event := []
  deriving Repr

def State.log (s : State) (e : Event) := { s with trace := s.trace ++ [e] }

def State.reserve (s : State) :=
  { s with world := {s.world with nextObject := s.world.nextObject+1} }

structure Thrown where
  kind : ExceptionKind
  reason : Async.Value
  state : State
  deriving Repr

structure Built where
  actual : Invocation
  state : State
  deriving Repr

end JsProof.Test262.PromiseTry
