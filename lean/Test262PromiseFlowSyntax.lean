import Test262AsyncPromiseDispatchQueue
import Test262PromiseMethodLex
import Test262PromiseExecutorConstructor

/-!
Synchronous combinator calls with observable resolve and then methods, abrupt iterators, and a separate checkpoint for reaction jobs and unhandled rejection tracking. Every independent trial starts with freshly initialized source counters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFlow
open Values
open AsyncPromiseIter (Ledger Work)

abbrev Comb := AsyncPromiseIter.Op

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

inductive Counter where
  | next | returns | calls | gets | old | replacement | reject
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Cause where
  | saved | testError | ordinary | reference | typeError | aggregate | text (value : Text)
  deriving Repr, Lean.ToExpr, DecidableEq

def Cause.value : Cause → Async.Value
  | .saved => .testError 0
  | .testError => .testError 1
  | .ordinary => .object 3
  | .reference => .object 4
  | .typeError => .object 0
  | .aggregate => .object 1
  | .text t => .scalar (.text t)

def Cause.ofValue : Async.Value → Option Cause
  | .testError 0 => some .saved
  | .testError 1 => some .testError
  | .object 3 => some .ordinary
  | .object 4 => some .reference
  | .object 0 => some .typeError
  | .object 1 => some .aggregate
  | .scalar (.text t) => some (.text t)
  | _ => none

theorem Cause.injective {a b : Cause} (e : a.value = b.value) : a = b := by
  have left : ofValue a.value = some a := by cases a <;> rfl
  have right : ofValue b.value = some b := by cases b <;> rfl
  exact Option.some.inj (left.symm.trans ((congrArg ofValue e).trans right))

inductive Invalid where
  | number (n : Nat)
  | bigZero
  | flag (b : Bool)
  | string (s : Text)
  | object
  | symbol
  deriving Repr, Lean.ToExpr

inductive Cleanup where
  | missing | undef | null
  | invalid (value : Invalid)
  | log (counter : Counter) (object : Bool)
  | getterThrows (reason : Cause)
  | throws (counter : Counter) (reason : Cause)
  deriving Repr, Lean.ToExpr

inductive Stage where
  | done (value : AsyncPromiseIter.Guarded)
  | value
  | resolve (error : Cause)
  | thenRead
  | thenCall
  | complete
  deriving Repr, Lean.ToExpr

structure Stop where
  stage : Stage
  countNext : Bool
  cleanup : Cleanup
  deriving Repr, Lean.ToExpr

inductive Seed where
  | ready (reject : Bool) (n : Nat)
  | pending
  deriving Repr, Lean.ToExpr

inductive Probe where
  | resolve (arity : Nat)
  | thenCall (typeA : Text) (sizeA : Nat) (typeB : Text) (sizeB arity : Nat)
  deriving Repr, Lean.ToExpr

inductive Input where
  | stopped (stop : Stop)
  | getter (values : List Seed)
  | ordered (probe : Probe) (args : List Nat)
  | swap (replacement : Bool)
  | poison (calls : Bool) (raises : Bool)
  deriving Repr, Lean.ToExpr

inductive Test where
  | count (target : Counter) (n : Nat)
  | rejected (why : Text)
  | untouched
  deriving Repr, Lean.ToExpr

structure File where
  op : Comb
  inputs : List Input
  tests : List Test
  deriving Repr, Lean.ToExpr

inductive Event where
  | construct | getResolve | getSpecies | acquire | step | done | value
  | resolve (i : Nat)
  | getThen (i : Nat)
  | thenCall (i : Nat)
  | poison (reason : Cause)
  | getReturn | callReturn | cleanupFailed (reason : Cause)
  | capabilityResolve | capabilityReject (reason : Cause)
  | write (key : Counter)
  | returned
  deriving Repr

abbrev Trace := List Event

structure Report where
  trace : Trace
  native : Bool := false
  world : Ledger := {}
  jobs : List (Async.Job Work) := []
  seen : List Async.Outcome := []
  checks : List Bool := []
  deriving Repr

def writes (key : Counter) : Trace → Nat
  | [] => 0
  | .write k :: tail => if k = key then writes key tail + 1 else writes key tail
  | _ :: tail => writes key tail

def rejectedText : Trace → Option Text
  | [] => none
  | .capabilityReject (.text why) :: _ => some why
  | _ :: tail => rejectedText tail

def species : Trace → Bool
  | [] => false
  | .getSpecies :: _ => true
  | _ :: tail => species tail

def Test.holds (r : Report) : Test → Bool
  | .count key n => writes key r.trace == n
  | .rejected why => decide (rejectedText r.trace = some why)
  | .untouched => !species r.trace

def effective (enabled : Bool) (key : Counter) : Trace :=
  if enabled then [.write key] else []

end JsProof.Test262.PromiseFlow
