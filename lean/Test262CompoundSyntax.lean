import Test262CompoundLex

/-!
A script of mutable data bindings, updates and observations. The
program retains the update inside an initializer or assertion when the
expression result is observed separately from the subsequent binding.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Compound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Compound (Operator Binary Actions Arithmetic)
open ObjectBox (World State Brand lookup put)

inductive Operand where
  | literal (value : V)
  | binding (x : String)
  | emptyObject
  | symbol (description : Text)
  | wrapper (brand : Brand) (value : V)
  deriving Repr, Lean.ToExpr

inductive Expr where
  | operand (input : Operand)
  | update (x : String) (op : Operator) (rhs : Operand)
  | isNaN (x : String)
  deriving Repr, Lean.ToExpr

inductive Comparison where
  | strict | same
  deriving Repr, Lean.ToExpr

inductive Command where
  | declare (x : String)
  | assign (declare : Bool) (x : String) (expr : Expr)
  | evaluate (expr : Expr)
  | sameBinding (expr : Expr) (expected : String)
  | check (kind : Comparison) (expr : Expr) (expected : V)
  deriving Repr, Lean.ToExpr

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr

def Command.observes : Command → Bool
  | .check .. | .sameBinding .. => true
  | _ => false

def Command.updates : Command → Bool
  | .assign _ _ (.update ..) | .evaluate (.update ..) | .check _ (.update ..) _
  | .sameBinding (.update ..) _ => true
  | _ => false

def Command.declares : Command → Option String
  | .declare x | .assign true x _ => some x
  | _ => none

def Comparison.test (x y : V) : Comparison → Bool
  | .strict => ObjectBox.strict x y
  | .same => decide (x = y)
end JsProof.Test262.Compound
