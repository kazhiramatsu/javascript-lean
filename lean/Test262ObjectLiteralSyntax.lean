import Test262ObjectLiteralLex

/-!
Data definitions retain their original computed flag. A shorthand,
a getter or a setter named __proto__ is never a prototype setter.
The optional direct eval is a decoded string with a complete independent
Script, not a string substitution into the outer statement list.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLiteral
open Values Objects

inductive Ref where
  | value (v : Datum)
  | name (x : String)
  deriving Repr, Lean.ToExpr

structure Body where
  argument : Option String
  returns : Bool
  destination : Option String
  result : Ref
  deriving Repr, Lean.ToExpr

inductive Source where
  | ref (r : Ref)
  | object
  | symbol (description : Text)
  | anonymous
  deriving Repr, Lean.ToExpr

inductive Entry where
  | data (computed : Bool) (key : Text) (source : Source)
  | shorthand (name : String)
  | accessor (key : Text) (body : Body)
  deriving Repr, Lean.ToExpr

def Entry.prototype : Entry → Bool
  | .data false k _ => decide (k = protoKey)
  | _ => false

abbrev Literal := List Entry

def validLiteral (literal : Literal) : Bool :=
  decide ((literal.filter Entry.prototype).length ≤ 1)

inductive EvalForm where
  | assignment (name : String)
  | grouped
  deriving Repr, Lean.ToExpr

structure Inner where
  form : EvalForm
  entries : Literal
  deriving Repr, Lean.ToExpr

inductive Opaque where
  | boxed (type : String) (value : Datum)
  | array (a b : Datum)
  | global
  deriving Repr, Lean.ToExpr

inductive Expr where
  | ref (r : Ref)
  | field (id : String) (key : Text)
  | call (id : String) (key : Text) (actual : Option Datum)
  | snapshot (id : String) (key : Text)
  | prototype (id : String)
  | prototypeName (id : String)
  | root
  | toStringFunction
  | instance (id : String)
  deriving Repr, Lean.ToExpr

structure Term where
  typeOf : Bool
  expr : Expr
  deriving Repr, Lean.ToExpr

inductive Initial where
  | source (v : Source)
  | opaque (item : Opaque)
  | literal (entries : Literal)
  | evalText (text : Text)
  | snapshot (id : String) (key : Text)
  deriving Repr, Lean.ToExpr

inductive Expected where
  | accessor
  | data (v : Datum)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | declare (id : String) (initial : Option Initial)
  | assign (id : String) (entries : Literal)
  | write (id : String) (key : Text) (v : Datum)
  | evaluate (text : Text)
  | discard (entries : Literal)
  | same (a b : Term)
  | guardEq (a b : Term)
  | different (a b : Term)
  | own (direct : Bool) (id : String) (key : Text)
  | verify (id : String) (key : Text) (expected : Expected)
  deriving Repr, Lean.ToExpr

inductive Program where
  | missing (binder : Option String) (free : String)
  | statements (steps : List Statement)
  deriving Repr, Lean.ToExpr
end JsProof.Test262.ObjectLiteral
