import Test262BindingLex
import Test262AsyncGenRead

/-!
The closed script declares one async generator, a possible saved Error or subclass, and at most one external native promise. Nested success handlers submit a single subsequent request. The final client always installs both $DONE handlers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorQueue
open Values
abbrev Tokens := Destructuring.Tokens
abbrev Reader := Destructuring.Reader
abbrev lexAll := Destructuring.lexAll

inductive Declaration where
  | none | error (name : String) | subclass
  deriving Repr, DecidableEq, Lean.ToExpr

inductive PromiseSetup where
  | none | pending | resolver
  deriving Repr, DecidableEq, Lean.ToExpr

structure Scope where
  global : Declaration
  iterator : String
  promise : PromiseSetup
  deriving Repr, Lean.ToExpr

inductive Cleanup where
  | propagate
  | recover (x : Datum)
  | yielding (x : Datum)
  | returning (x : Datum)
  | throwing
  deriving Repr, Lean.ToExpr

inductive SourceBody where
  | empty
  | trap
  | one (first : Datum) (handler : Cleanup)
  deriving Repr, Lean.ToExpr

inductive Reason where
  | saved | promise | fresh (subclass : Bool)
  deriving Repr, Lean.ToExpr

inductive Request where
  | next
  | ret (v : Datum)
  | wait
  | raise (reason : Reason)
  deriving Repr, Lean.ToExpr

inductive Expectation where
  | item (v : Datum) (done : Bool)
  | rejection (promise : Bool)
  deriving Repr, Lean.ToExpr

structure Link where
  request : Request
  expected : Expectation
  resolve : Option Datum
  deriving Repr, Lean.ToExpr

structure Program where
  setup : Scope
  body : SourceBody
  links : List Link
  deriving Repr, Lean.ToExpr

end JsProof.Test262.AsyncGeneratorQueue
