import Test262AsyncPromiseIter

/-!
Test262 error clients with one possible failing resolve or then access.
The custom constructor is a single fixed forwarding definition. A native
input promise used as the element can independently be pending or fulfilled.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInvoke
open AsyncPromiseIter (Trace)

inductive Receiver where
  | native
  | wrapper
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Reason where
  | typeError | saved | record | unreachable | cleanup
  deriving Repr, DecidableEq, Lean.ToExpr

inductive State where
  | pending | fulfilled
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Value where
  | null | number (n : Nat)
  | promise (status : State)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Closing where
  | absent
  | method (object : Bool)
  | throws
  | getterThrows
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Input where
  | poisoned
  | single (x : Value)
  | custom (x : Value) (countNext : Bool) (ret : Closing)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Resolve where
  | builtin
  | nonCallable
  | getThrows (reason : Reason)
  | callThrows (reason : Reason)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Then where
  | builtin
  | getThrows
  | callThrows
  deriving Repr, DecidableEq, Lean.ToExpr

structure Invocation where
  constructor : Receiver := .native
  resolve : Resolve := .builtin
  andThen : Then := .builtin
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Stage where
  | resolveGet
  | iteratorGet
  | resolveCall (receiver : Receiver)
  | thenGet (receiver : State)
  | thenCall (receiver : State) (operation : AsyncPromiseIter.Op)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Failure where
  stage : Stage
  reason : Reason
  log : Trace
  deriving Repr

inductive Assertion where
  | typeError
  | sameValue (reference : Reason)
  | strict (reference : Reason)
  | advances (n : Nat)
  | closes (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Unexpected where
  | throwError
  | reportFailure
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Route where
  | chain
  | inlineReport
  deriving Repr, DecidableEq, Lean.ToExpr

structure File where
  operation : AsyncPromiseIter.Op
  invocation : Invocation
  input : Input
  fulfilled : Unexpected
  first : Assertion
  checks : List Assertion
  route : Route
  deriving Repr, DecidableEq, Lean.ToExpr

end JsProof.Test262.AsyncPromiseInvoke
