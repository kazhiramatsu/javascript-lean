import Test262ProxyCallStore
import ObjectPrototype

/-!
Proxy prototype and extensibility operations, with explicit handlers,
receiver bindings and separate Object and Reflect completions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyPrototype
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens

inductive Method where
  | get | set | extensible | prevent
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.name : Method → String
  | .get => "getPrototypeOf"
  | .set => "setPrototypeOf"
  | .extensible => "isExtensible"
  | .prevent => "preventExtensions"

def Method.ofName : String → Option Method
  | "getPrototypeOf" => some .get
  | "setPrototypeOf" => some .set
  | "isExtensible" => some .extensible
  | "preventExtensions" => some .prevent
  | _ => none

inductive Leaf where
  | value (v : V)
  | varRef (x : String)
  | prototype (x : String)
  | plain
  | array
  | symbol
  | regex
  deriving Repr, Lean.ToExpr

inductive Primary where
  | atom (a : Leaf)
  | literal (field : String) (value : Leaf)
  | field (x : String) (k : Key)
  deriving Repr, Lean.ToExpr

inductive Term where
  | simple (p : Primary)
  | create (proto : Primary)
  deriving Repr, Lean.ToExpr

inductive Inner where
  | save (x : String) (t : Term)
  | add (x : String)
  | push (x : String) (text : Text)
  | set (x : String) (proto : Term)
  | prevent (x : String)
  deriving Repr, Lean.ToExpr

inductive End where
  | normal (t : Term)
  | raises
  deriving Repr, Lean.ToExpr

structure Callback where
  params : List String
  effects : List Inner
  exit : End
  deriving Repr, Lean.ToExpr

inductive Trap where
  | missing | absent (isNull : Bool)
  | getterThrows
  | method (fn : Callback)
  deriving Repr, Lean.ToExpr

abbrev Handler := List (Method × Trap)

inductive Registration where
  | fresh (methods : Handler)
  | existing (x : String)
  deriving Repr, Lean.ToExpr

structure Request where
  reflect : Bool
  op : Method
  owner : Term
  argument : Option Term
  deriving Repr, Lean.ToExpr

inductive Expr where
  | data (v : Term)
  | proxy (target : Term) (handler : Registration)
  | handler (m : Method)
  | request (op : Request)
  | instanceOf (x ctor : String)
  deriving Repr, Lean.ToExpr

inductive Kind where
  | typeError | testError
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Command where
  | reserve (names : List String)
  | function (x : String)
  | save (declare : Bool) (x : String) (expr : Expr)
  | run (expr : Expr)
  | same (expr : Expr) (expected : Term)
  | truth (negate : Bool) (expr : Expr)
  | raises (expected : Kind) (expr : Expr)
  deriving Repr, Lean.ToExpr

def Command.observes : Command → Bool
  | .same .. | .truth .. | .raises .. => true
  | _ => false

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr
end JsProof.Test262.ProxyPrototype
