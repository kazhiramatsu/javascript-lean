import Test262ComputedLex
import Test262ComputedObserve
import ObjectKeys

/-!
Computed property names on object literals, class prototypes and constructors. A single non-capturing identity function, two fresh symbols and closed primitive operands form the expression language.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedOrder
open Values (Text Datum Number)
open Objects
open Classes.WithComputed (Prim constantBody putMethod keyOf applyAccess)

abbrev Tokens := Classes.WithComputed.Tokens
abbrev Tag := Classes.WithComputed.Kind
def lex := Classes.WithComputed.lexAll

inductive Site where
  | literal | instance | staticClass
  deriving Repr, DecidableEq, Lean.ToExpr

structure Env where
  identity : Bool
  symbols : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Atom where
  | text (units : Text)
  | number (n : Nat)
  | symbol (second : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Expr where
  operand : Atom
  call : Bool := false
  deriving Repr, DecidableEq, Lean.ToExpr

inductive ValueDef where
  | data (value : Text)
  | method (value : Text)
  | generator (first second : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Item where
  name : Expr
  value : ValueDef
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Query where
  | keys | names | symbols
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Probe where
  | read (key : Atom) (invoke : Bool) (expected : Text)
  | length (kind : Query) (expected : Nat)
  | array (kind : Query) (expected : List Key)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  env : Env
  site : Site
  items : List Item
  probes : List Probe
  deriving Repr, DecidableEq, Lean.ToExpr

/-- Fresh identities in the fragment, independent of any spelling or description. -/
def symbolKey (second : Bool) : Key := .symbol (if second then 1 else 0)

def Atom.convert (env : Env) : Atom → Option Key
  | .text s => keyOf (.text s)
  | .number n => keyOf (.natural n)
  | .symbol second => if env.symbols then some (symbolKey second) else none

def Env.call (env : Env) (x : Atom) : Option Atom :=
  if env.identity then some x else none

def Expr.evaluate (env : Env) (e : Expr) : Option Key := do
  let x ← if e.call then env.call e.operand else some e.operand
  x.convert env

theorem identity_key (symbols : Bool) (atom : Atom) :
    Expr.evaluate ⟨true,symbols⟩ ⟨atom,true⟩ =
    Expr.evaluate ⟨true,symbols⟩ ⟨atom,false⟩ := rfl

theorem distinct_symbols (identity : Bool) :
    Atom.convert ⟨identity,true⟩ (.symbol true) ≠
    Atom.convert ⟨identity,true⟩ (.symbol false) := by
  change some (Key.symbol 1) ≠ some (Key.symbol 0)
  decide

end JsProof.Test262.ComputedOrder
