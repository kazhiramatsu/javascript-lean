import Test262GeneratorMethodLex

/-!
A definition records whether lookup uses a direct binding, object
method, or class prototype. A suspended yield is distinct from the
operation that consumes its eventual replacement value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMethod
open Values Objects

inductive Operand where
  | value (v : Datum)
  | name (x : String)
  | slot (i : Nat)
  deriving Repr, Lean.ToExpr

inductive Scalar where
  | leaf (a : Operand)
  | add (a b : Operand)
  deriving Repr, Lean.ToExpr

inductive Pause where
  | single (e : Scalar)
  | nested (e : Scalar)
  | delegate (name : String)
  deriving Repr, Lean.ToExpr

inductive Expr where
  | scalar (e : Scalar)
  | pause (p : Pause)
  | group (p : Pause)
  | comma (first second : Pause)
  | add (first second : Pause)
  | branch (cond yes no : Pause)
  deriving Repr, Lean.ToExpr

inductive Inert where
  | namedFunction
  | inner (name : String)
  | property (v : Datum)
  | getter (v : Datum)
  deriving Repr, Lean.ToExpr

inductive Action where
  | eval (e : Expr)
  | returned (e : Expr)
  | store (x : String) (p : Pause)
  | write (index : Nat) (v : Datum)
  | reenter (x : String) (sent : Datum)
  | inert (form : Inert)
  | array (p : Pause)
  | block (p : Pause)
  | tryYield (name : String) (p : Pause)
  | catchYield (name : String) (v : Datum)
  | count (name : String) (bound : Nat)
  deriving Repr, Lean.ToExpr

structure Code where
  params : List String
  body : List Action
  deriving Repr, Lean.ToExpr

inductive Home where
  | binding
  | object (holder : String)
  | prototype (holder : String)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Path where
  home : Home
  name : String
  deriving Repr, Lean.ToExpr, DecidableEq

structure Definition where
  path : Path
  code : Code
  deriving Repr, Lean.ToExpr

inductive Input where
  | value (v : Datum)
  | name (x : String)
  deriving Repr, Lean.ToExpr

structure Call where
  path : Path
  args : List Input
  deriving Repr, Lean.ToExpr

inductive Origin where
  | variable (x : String)
  | direct (start : Call)
  deriving Repr, Lean.ToExpr

structure Next where
  receiver : Origin
  sent : Input
  deriving Repr, Lean.ToExpr

inductive Initial where
  | object
  | constant (v : Datum)
  | start (c : Call)
  | resume (n : Next)
  deriving Repr, Lean.ToExpr

inductive Projection where
  | value | done
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Term where
  | input (a : Input)
  | project (x : String) (key : Projection)
  | direct (n : Next) (key : Projection)
  | resultType (x : String)
  | proto (x : String)
  | root
  deriving Repr, Lean.ToExpr

inductive Command where
  | reserve (names : List String)
  | define (holder : String) (members : List Definition)
  | set (declare : Bool) (name : String) (rhs : Initial)
  | same (left right : Term)
  | own (result : String) (key : Projection)
  | throws (n : Next)
  deriving Repr, Lean.ToExpr

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr
end JsProof.Test262.GeneratorMethod
