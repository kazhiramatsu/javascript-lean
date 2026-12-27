import Test262AsyncParamsCall
import ObjectArguments
import Test262PropertyHelper

/-! Calls with a simple, empty parameter list. The body can observe the
initial arguments object and increment an outer counter. Only primitive
values and dense data arrays are accepted as argument sources. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentCalls
open Objects

abbrev Tokens := Destructuring.Tokens
abbrev Reader := Destructuring.Reader
abbrev lexAll := Destructuring.lexAll
abbrev V := Objects.Value

inductive Form where
  | declaration
  | expression (named : Bool)
  | object
  | classMethod (expression isStatic hidden : Bool)
  deriving DecidableEq, Lean.ToExpr

inductive Kind where
  | function
  | generator
  | asyncGenerator
  deriving DecidableEq, Lean.ToExpr

def Kind.asynchronous (k : Kind) := k == .asyncGenerator

inductive Route where
  | direct
  | member
  | extract
  | memberThenSave
  deriving DecidableEq, Lean.ToExpr

inductive Actual where
  | single (value : V)
  | spread (items : List V)
  | binding
  deriving Lean.ToExpr

inductive Property where
  | length
  | index (n : Nat)
  deriving Lean.ToExpr

structure Check where
  key : Property
  expected : V
  deriving Lean.ToExpr

structure Method where
  form : Form
  kind : Kind
  checks : List Check
  deriving Lean.ToExpr

structure Program where
  binding : Option (List V)
  initial : Nat
  method : Method
  route : Route
  inputs : List Actual
  next : Bool
  after : Nat
  deriving Lean.ToExpr

end JsProof.Test262.ArgumentCalls
