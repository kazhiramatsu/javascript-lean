import Test262ProxyCallStore
import Test262GeneratorMetaProbe
import ObjectToDescriptor

/-!
Sloppy Script only. Object environment reads, writes, compound updates,
helper probes and the strictness of a nested assertion closure are
represented independently.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
abbrev Fields := Objects.Properties.Fields

inductive Helpers where
  | plain | logging | property
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Kind where
  | reference | typeError | testError
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Atom where
  | value (v : V)
  | name (x : String)
  | empty
  | unscopables
  deriving Repr, Lean.ToExpr

inductive Getter where
  | raises
  | count (counter : String)
  | remove (counter owner field : String)
  | flip (counter field toggle : String)
  deriving Repr, Lean.ToExpr

structure Literal where
  field : Option (String × Atom) := none
  getter : Option Getter := none
  deriving Repr, Lean.ToExpr

inductive Source where
  | name (x : String)
  | literal (obj : Literal)
  deriving Repr, Lean.ToExpr

inductive Capture where
  | handler | target | prop
  deriving Repr, Lean.ToExpr

inductive Outcome where
  | returns (v : V) | raises
  deriving Repr, Lean.ToExpr

structure Has where
  captures : List (String × Capture)
  condition : Option (Bool × Text)
  outcome : Outcome
  deriving Repr, Lean.ToExpr

inductive Method where
  | has | get | set | own | define
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.name : Method → String
  | .has => "has"
  | .get => "get"
  | .set => "set"
  | .own => "getOwnPropertyDescriptor"
  | .define => "defineProperty"

structure LogMethod where
  method : Method
  log : String
  title : Text
  deriving Repr, Lean.ToExpr

inductive Handler where
  | empty | invalid
  | custom (has : Has)
  | reflect (methods : List LogMethod)
  deriving Repr, Lean.ToExpr

inductive Registration where
  | inline (h : Handler)
  | use (x : String)
  deriving Repr, Lean.ToExpr

inductive Init where
  | atom (a : Atom)
  | literal (obj : Literal)
  | array
  | arrayChild
  | handler (h : Handler)
  | proxy (revocable : Bool) (target : Source) (handler : Registration)
  deriving Repr, Lean.ToExpr

inductive Entry where
  | variableRef (x : String) (record : Bool)
  | assign (x : String) (obj : Literal)
  deriving Repr, Lean.ToExpr

inductive Op where
  | read (x : String) (invoke : Bool)
  | store (x : String) (value : Atom)
  | update (x : String) (step : V)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | effect (op : Op)
  | same (actual expected : Atom)
  | raises (k : Kind) (strict : Bool) (op : Op)
  deriving Repr, Lean.ToExpr

structure Block where
  entries : List Entry
  body : List Statement
  deriving Repr, Lean.ToExpr

inductive Inspect where
  | atom (a : Atom)
  | field (x k : String)
  | absent (x : String) (k : Key)
  deriving Repr, Lean.ToExpr

inductive Command where
  | declare (names : List String) (value : Option Init)
  | assign (x : String) (a : Atom)
  | revoke (x : String)
  | block (b : Block)
  | raises (k : Kind) (b : Block)
  | define (x : String) (k : Key) (fields : Fields)
  | install (x : String) (nested : Option Key) (g : Getter)
  | mask (x : String) (value : Init)
  | changeMask (x k : String) (a : Atom)
  | prevent (x : String)
  | same (actual : Inspect) (expected : Atom)
  | compare (x : String) (expected : List Text)
  | verify (x : String) (k : Key) (fields : Fields)
  deriving Repr, Lean.ToExpr

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr
end JsProof.Test262.ProxyWith
