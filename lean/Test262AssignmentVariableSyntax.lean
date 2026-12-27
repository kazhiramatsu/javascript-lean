import ObjectAssignmentEnv
import ObjectAssignmentProperty
import Test262CompoundAccess
import Test262CompoundMissing

/-!
A small Script with var instantiation, ordinary object references and
right-associated simple assignments. Keep comparison modes separate,
including strict inequality and SameValue.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentVariable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open Objects.Compound.Env (Record Context Resolves resolve_iff)
open Objects.Compound.Property (Expression)
open CompoundAccess (constant)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Target where
  | binding (x : String)
  | member (x : String) (name : V)
  deriving Repr, Lean.ToExpr

inductive Atom where
  | literal (v : V)
  | read (p : Target)
  | construct
  | fields (pairs : List (Key × V))
  deriving Repr, Lean.ToExpr

structure Expr where
  targets : List Target
  value : Atom
  deriving Repr, Lean.ToExpr

inductive Comparison where
  | same | strict | distinct
  deriving Repr, Lean.ToExpr

inductive Command where
  | declare (x : String) (init : Option Expr)
  | effect (e : Expr)
  | compare (how : Comparison) (left right : Expr)
  deriving Repr, Lean.ToExpr

inductive Fault where
  | rhs (lhs unbound : String)
  | base (name : String) (k rhs : V)
  deriving Repr, Lean.ToExpr

inductive Program where
  | steps (commands : List Command)
  | fault (test : Fault)
  deriving Repr, Lean.ToExpr
end JsProof.Test262.AssignmentVariable
