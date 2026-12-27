import Test262Class
import Test262PrivateScopeSyntax
import Test262RealmNames

/-!
Two separate grammars are required. The outer Script contains one
instance field initializer, possibly using arrows. The inner Script
comes from the decoded UTF-16 units supplied to eval. The source
literal is retained even after that second parse.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.FieldEval
open Values Objects

abbrev Tokens := Classes.Tokens
abbrev lexAll := PrivateScope.lexAll

inductive Modes where
  | both | sloppy | strict
  deriving Repr, DecidableEq, Lean.ToExpr

def Modes.includes : Modes → Bool → Bool
  | .both,_ => true
  | .sloppy,b => !b
  | .strict,b => b

structure Setup where
  argument : Option Datum := none
  flag : Option String := none
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Leaf where
  | newTarget
  | superProperty (key : Text)
  | superCall (key : Option Text)
  | arguments
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Term where
  | immediate (leaf : Leaf)
  | arrow (body : Leaf)
  deriving Repr, DecidableEq, Lean.ToExpr

def Term.leaf : Term → Leaf
  | .immediate d | .arrow d => d

structure Code where
  write : Bool
  term : Term
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Position where
  | field
  | thunk
  | bindAndCall
  | nested (returns : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def Position.depth : Position → Nat
  | .field => 0
  | .thunk | .bindAndCall => 1
  | .nested _ => 2

structure Payload where
  position : Position
  direct : Bool
  text : Text
  code : Code
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Gate where
  | none
  | constructor
  | method (invoke returns : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Class where
  name : String
  parent : Option String
  field : String
  hidden : Bool
  gate : Gate
  init : Payload
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Selection where
  | object | read | call
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Goal where
  | effect (flag : Bool)
  | syntax (flag : Option Bool)
  | observe (before : Option Bool) (v : Datum)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Driver where
  select : Selection
  goal : Goal
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  setup : Setup
  decl : Class
  driver : Driver
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.strictOK (p : Program) : Bool := p.setup.argument.isNone

theorem splitBind {A B : Type} {m : Option A} {f : A → Option B} {v : B}
    (ok : (m >>= f) = some v) : ∃ a, m = some a ∧ f a = some v := by
  cases m with
  | none => cases ok
  | some a => exact ⟨a,rfl,ok⟩
end JsProof.Test262.Classes.FieldEval
