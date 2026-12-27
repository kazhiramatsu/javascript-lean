import Test262BindingLex
import Test262AsyncGenRead

/-!
A synchronous call returns a native promise of an async closure. The two following handlers call the closure, check the result and read the counter. A private implementation is reached through an explicit wrapper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open Values
abbrev Tokens := Destructuring.Tokens
abbrev Reader := Destructuring.Reader
abbrev lexAll := Destructuring.lexAll

inductive Head where
  | declaration
  | named
  | object
  | klass (expression static hidden : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Receiver where
  | detached | ctor | instance
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Projection where
  | parameter | sameArguments | newTarget
  deriving Repr, DecidableEq, Lean.ToExpr

structure Body where
  arrow : Bool
  projection : Projection
  deriving Repr, Lean.ToExpr

structure Program where
  head : Head
  bound : Receiver
  code : Body
  argument : Option Datum
  expected : Datum
  count : Datum
  deriving Repr, Lean.ToExpr

def Head.hidden : Head → Bool
  | .klass _ _ privateMethod => privateMethod
  | _ => false

def Receiver.id : Receiver → Option Nat
  | .detached => none
  | .ctor => some 0
  | .instance => some 2

def brand (static : Bool) : Nat := if static then 0 else 2

def Head.allowed : Head → Receiver → Bool
  | .klass _ static true, receiver => receiver.id == some (brand static)
  | _,_ => true

def Program.arg (p : Program) := p.argument.getD .undef

end JsProof.Test262.AsyncReturned
