import Test262AsyncGenRead
import Test262BindingLex

/-!
A fresh Script realm. An async-generator declaration serves as a factory and provides access to its shared prototype. A separate declaration introduces either a fresh symbol or a synchronous generator object. The array must contain at least one call followed by its own pair of handlers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorBrand
open Values
abbrev Tokens := Destructuring.Tokens
abbrev Reader := Destructuring.Reader
abbrev lexAll := Destructuring.lexAll

inductive Setup where
  | symbol | sync
  deriving Repr, Lean.ToExpr

inductive Method where
  | next | close | raise
  deriving Repr, Lean.ToExpr

inductive Receiver where
  | scalar (v : Datum)
  | symbol
  | plain
  | function
  | factory
  | prototype
  | syncIterator
  deriving Repr, Lean.ToExpr

inductive Target where
  | type | range | error
  deriving Repr, Lean.ToExpr, DecidableEq

structure Call where
  method : Method
  receiver : Receiver
  expected : Target
  deriving Repr, Lean.ToExpr

structure Program where
  setup : Setup
  first : Call
  rest : List Call
  deriving Repr, Lean.ToExpr

def Program.calls (p : Program) := p.first :: p.rest

def Receiver.bound (setup : Setup) : Receiver → Bool
  | .symbol => match setup with | .symbol => true | .sync => false
  | .syncIterator => match setup with | .symbol => false | .sync => true
  | _ => true

end JsProof.Test262.AsyncGeneratorBrand
